/*
 * tdx2_dudect.c — Real x86-64 Hardware Differential & Constant-Time Timing Suite
 *
 * Self-contained empirical validation and rdtsc Welch's t-test (dudect) harness
 * for Lean 4 SecpCt (secp256k1 4x64-bit field arithmetic) across multi-pass
 * Lean -> C -> Lean (Stage 1) and Lean -> C -> x86-64 ELF -> Lprog -> Lean (Stage 2)
 * round-trips on dual-socket Intel Xeon Gold 6526Y (tdx2).
 *
 * Features:
 *   1. Minimal freestanding 40-byte Lean `Fe` object runtime (L1d-resident 256-slot
 *      64B-aligned ring allocator for `lean_alloc_small_object_core` + `lean_dec_ref_cold`)
 *      exercising BOTH:
 *        - `m_rc = 1` (exclusive in-place destructive reuse fast path)
 *        - `m_rc = 2` (shared allocation path + System V x86-64 stack spills)
 *      Also supports `-DUSE_LEAN_RUNTIME` linking against `libleanshared.so` for
 *      `naive-bitvec` (`BitVec 64` -> `Nat` / GMP `mpz` bignum lowering).
 *   2. 100,000-trial randomized + boundary differential bit-exactness verification
 *      against Pass 0 (`SecpCt.Fe.*`) across all 4 limbs on BOTH `m_rc = 1` and `m_rc = 2`,
 *      plus an independent 512-bit `__uint128_t` mod-(2^256 - 2^32 - 977) oracle check.
 *   3. Calibrated `lfence; rdtsc` cycle-count profiler (`median` and `trimmed mean`
 *      cycles/call over 2,048 warm-L1 batches) for both `m_rc = 1` and `m_rc = 2`.
 *   4. Welch's t-test (`dudect`, Reparaz et al., DATE 2017) over N = 50,000 batches
 *      with online Welford variance across full, 95th-percentile cropped, and
 *      75th-percentile cropped distributions (`max |t| < 4.5` threshold) using
 *      non-zero fixed-random class 0 vs uniform random class 1.
 *
 * Example standalone freestanding build (on x86-64 Linux with Lean 4.35.0 headers):
 *   TC=~/.elan/toolchains/leanprover--lean4---v4.35.0
 *   "$TC/bin/clang" -c -O3 -DNDEBUG -DLEAN_EXPORTING -I"$TC/include" \
 *     -isystem "$TC/include/clang" -ffunction-sections -fdata-sections \
 *     -mno-implicit-float -fno-vectorize -fno-slp-vectorize c/pass1.c -o ref_raw.o
 *   objcopy --redefine-sym l_SecpCt_Fe_add=ref_Fe_add \
 *           --redefine-sym l_SecpCt_Fe_sub=ref_Fe_sub \
 *           --redefine-sym l_SecpCt_Fe_choose=ref_Fe_choose \
 *           --redefine-sym l_SecpCt_Fe_same=ref_Fe_same \
 *           --redefine-sym l_SecpCt_Fe_mul=ref_Fe_mul \
 *           --keep-global-symbol=ref_Fe_add --keep-global-symbol=ref_Fe_sub \
 *           --keep-global-symbol=ref_Fe_choose --keep-global-symbol=ref_Fe_same \
 *           --keep-global-symbol=ref_Fe_mul ref_raw.o ref_pass0.o
 *   "$TC/bin/clang" -c -O3 -DNDEBUG -DLEAN_EXPORTING -I"$TC/include" \
 *     -isystem "$TC/include/clang" -ffunction-sections -fdata-sections \
 *     -mno-implicit-float -fno-vectorize -fno-slp-vectorize c/pass4.c -o cand.o
 *   clang -O2 -DHAVE_LEAN_H -I"$TC/include" \
 *     -DLABEL='"C-Pass3 (-O3 int)"' \
 *     -DFN_ADD=l_RoundTripC_feAdd__c__p3 \
 *     -DFN_SUB=l_RoundTripC_feSub__c__p3 \
 *     -DFN_CHOOSE=l_RoundTripC_feChoose__c__p3 \
 *     -DFN_SAME=l_RoundTripC_feSame__c__p3 \
 *     -DFN_MUL=l_RoundTripC_feMul__c__p3 \
 *     tdx2_dudect.c ref_pass0.o cand.o -Wl,--gc-sections -lm -o bench_c_p3
 *   ./bench_c_p3
 */

#define _GNU_SOURCE
#include <math.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(__linux__)
#include <sched.h>
#include <sys/resource.h>
#include <unistd.h>
#elif defined(__APPLE__)
#include <sys/resource.h>
#endif

/* =========================================================================
 * 1. Minimal Freestanding Lean 4 `Fe` Object ABI (or `<lean/lean.h>`)
 * ========================================================================= */
#if defined(HAVE_LEAN_H) || defined(USE_LEAN_RUNTIME)
#include <lean/lean.h>
#else
typedef struct {
  int      m_rc;
  unsigned m_cs_sz : 16;
  unsigned m_other : 8;
  unsigned m_tag   : 8;
} lean_object;

static inline uint64_t lean_ctor_get_uint64(const lean_object *o, unsigned offset) {
  return *(const uint64_t *)((const uint8_t *)(o + 1) + offset);
}

static inline void lean_ctor_set_uint64(lean_object *o, unsigned offset, uint64_t v) {
  *(uint64_t *)((uint8_t *)(o + 1) + offset) = v;
}
#endif

typedef struct __attribute__((aligned(64))) {
  lean_object m_header;
  uint64_t    limbs[4];
  uint64_t    _pad[3]; /* 8 + 32 + 24 = 64 bytes (1 cache line) */
} fe_buf_t;

_Static_assert(sizeof(lean_object) == 8, "lean_object header must be 8 bytes");
_Static_assert(offsetof(fe_buf_t, limbs) == 8, "Fe limbs must start at byte offset +8");
_Static_assert(sizeof(fe_buf_t) == 64, "fe_buf_t must be 64-byte cache-line sized");

#ifndef USE_LEAN_RUNTIME
/*
 * Deterministic L1d-resident 256-slot (16 KB) ring-buffer allocator for freestanding
 * Lean `Fe` objects (`sz = 40`). Exercises the exact System V x86-64 `callq` boundary
 * and caller-saved / stack-spill paths on `m_rc > 1` without OS allocator jitter.
 */
#define ALLOC_RING_MASK 63U
static fe_buf_t g_alloc_ring[ALLOC_RING_MASK + 1];
static uint32_t g_alloc_idx = 0;

static inline void freestanding_reset_pool(void) {
  g_alloc_idx = 0;
}

__attribute__((noinline, used, visibility("default")))
lean_object *lean_alloc_small_object_core(unsigned sz) {
  fe_buf_t *slot = &g_alloc_ring[g_alloc_idx++ & ALLOC_RING_MASK];
  slot->m_header.m_cs_sz = (uint16_t)sz;
  return &slot->m_header;
}

__attribute__((noinline, used, visibility("default")))
void lean_dec_ref_cold(lean_object *o) {
  if (o != NULL) {
    o->m_rc = 0;
  }
}

/* Cold-path / debug stubs required when linking `-O0` (non-NDEBUG) objects */
__attribute__((used, visibility("default"))) void lean_inc_ref_huge_n(lean_object *o, size_t n) {
  if (o != NULL) o->m_rc += (int)n;
}
__attribute__((used, visibility("default"))) void lean_inc_heartbeat(void) {}
__attribute__((used, visibility("default"))) void *mi_malloc(size_t sz) { return malloc(sz); }
__attribute__((used, visibility("default"))) void lean_internal_panic_out_of_memory(void) { abort(); }
__attribute__((used, visibility("default"))) void lean_internal_panic_overflow(void) { abort(); }
__attribute__((used, visibility("default"))) void lean_notify_assert(
    const char *fileName, int line, const char *condition) {
  fprintf(stderr, "LEAN ASSERT FAILED at %s:%d: %s\n", fileName, line, condition);
  abort();
}
#else
extern void lean_initialize_runtime_module(void);
static inline void freestanding_reset_pool(void) {}

/* Weak module-init stubs so standalone lifted modules importing SecpCt.Field initialize cleanly */
__attribute__((weak)) lean_object *initialize_siloasm_SecpCt_Field(uint8_t builtin) {
  (void)builtin;
  return lean_io_result_mk_ok(lean_box(0));
}
__attribute__((weak)) lean_object *initialize_SecpCt_Field(uint8_t builtin) {
  (void)builtin;
  return lean_io_result_mk_ok(lean_box(0));
}
__attribute__((weak)) lean_object *initialize_siloasm_SecpCt_Word(uint8_t builtin) {
  (void)builtin;
  return lean_io_result_mk_ok(lean_box(0));
}
#ifdef MOD_INIT
extern lean_object *MOD_INIT(uint8_t builtin);
#endif
#endif

static inline void init_fe_buf(
    fe_buf_t *o, int rc, uint64_t l0, uint64_t l1, uint64_t l2, uint64_t l3) {
  o->m_header.m_rc = rc;
  o->m_header.m_cs_sz = 40;
  o->m_header.m_other = 0;
  o->m_header.m_tag = 0;
  o->limbs[0] = l0;
  o->limbs[1] = l1;
  o->limbs[2] = l2;
  o->limbs[3] = l3;
}

static inline void read_fe_limbs(const lean_object *o, uint64_t out[4]) {
  out[0] = lean_ctor_get_uint64((lean_object *)o, 0);
  out[1] = lean_ctor_get_uint64((lean_object *)o, 8);
  out[2] = lean_ctor_get_uint64((lean_object *)o, 16);
  out[3] = lean_ctor_get_uint64((lean_object *)o, 24);
}

/* =========================================================================
 * 2. Configuration, Function Declarations & PRNG
 * ========================================================================= */
#ifndef LABEL
#define LABEL "candidate"
#endif

#ifndef N_DIFF
#define N_DIFF 100000
#endif

#ifndef N_MEAS
#define N_MEAS 50000
#endif

#ifndef BATCH_SIZE
#define BATCH_SIZE 16
#endif

#ifndef CYC_BATCH
#define CYC_BATCH 32
#endif

#ifndef CYC_ITERS
#define CYC_ITERS 2048
#endif

#ifndef DROP_FIRST
#define DROP_FIRST 256
#endif

#ifndef DUDECT_REPS
#define DUDECT_REPS 3
#endif

static inline long get_involuntary_ctx_switches(void) {
#if defined(__linux__) || defined(__APPLE__)
  struct rusage ru;
  if (getrusage(RUSAGE_SELF, &ru) == 0) return ru.ru_nivcsw;
#endif
  return 0;
}

typedef lean_object *(*fe_bin_fn_t)(lean_object *, lean_object *);
typedef lean_object *(*fe_choose_fn_t)(uint64_t, lean_object *, lean_object *);
typedef uint8_t      (*fe_same_fn_t)(lean_object *, lean_object *);

/* Pass-0 reference symbols (from `pass1.c` via `objcopy --redefine-sym`) */
extern lean_object *ref_Fe_add(lean_object *, lean_object *);
extern lean_object *ref_Fe_sub(lean_object *, lean_object *);
extern lean_object *ref_Fe_choose(uint64_t, lean_object *, lean_object *);
extern uint8_t      ref_Fe_same(lean_object *, lean_object *);
extern lean_object *ref_Fe_mul(lean_object *, lean_object *);

#ifdef FN_ADD
extern lean_object *FN_ADD(lean_object *, lean_object *);
#endif
#ifdef FN_SUB
extern lean_object *FN_SUB(lean_object *, lean_object *);
#endif
#ifdef FN_CHOOSE
extern lean_object *FN_CHOOSE(uint64_t, lean_object *, lean_object *);
#endif
#ifdef FN_SAME
extern uint8_t FN_SAME(lean_object *, lean_object *);
#endif
#ifdef FN_MUL
extern lean_object *FN_MUL(lean_object *, lean_object *);
#endif

static uint64_t g_rng_state = 0x9e3779b97f4a7c15ULL;
static inline void rng_seed(uint64_t seed) {
  g_rng_state = seed;
}
static inline uint64_t splitmix64(void) {
  uint64_t z = (g_rng_state += 0x9e3779b97f4a7c15ULL);
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
  return z ^ (z >> 31);
}

static volatile uint64_t g_sink = 0;

/* =========================================================================
 * 3. Independent 512-bit Mod-p Oracle (p = 2^256 - 2^32 - 977)
 * ========================================================================= */
#define SECP256K1_C  4294968273ULL          /* 2^32 + 977 */
#define SECP256K1_P0 0xFFFFFFFEFFFFFC2FULL  /* 2^64 - (2^32 + 977) */

static inline int u256_gte_p(const uint64_t u[4]) {
  return (u[3] == ~0ULL) && (u[2] == ~0ULL) && (u[1] == ~0ULL) && (u[0] >= SECP256K1_P0);
}

static inline void u256_add_c_inplace(uint64_t u[4], uint64_t c_val) {
  unsigned __int128 s = (unsigned __int128)u[0] + c_val;
  u[0] = (uint64_t)s;
  s = (unsigned __int128)u[1] + (uint64_t)(s >> 64);
  u[1] = (uint64_t)s;
  s = (unsigned __int128)u[2] + (uint64_t)(s >> 64);
  u[2] = (uint64_t)s;
  u[3] = u[3] + (uint64_t)(s >> 64);
}

static void oracle_fe_add(const uint64_t a[4], const uint64_t b[4], uint64_t out[4]) {
  unsigned __int128 carry = 0;
  for (int i = 0; i < 4; i++) {
    unsigned __int128 s = (unsigned __int128)a[i] + b[i] + carry;
    out[i] = (uint64_t)s;
    carry = s >> 64;
  }
  if (carry) {
    u256_add_c_inplace(out, SECP256K1_C);
  }
  if (u256_gte_p(out)) {
    u256_add_c_inplace(out, SECP256K1_C);
  }
}

static void oracle_fe_sub(const uint64_t a[4], const uint64_t b[4], uint64_t out[4]) {
  uint64_t borrow = 0;
  for (int i = 0; i < 4; i++) {
    unsigned __int128 ai = a[i];
    unsigned __int128 sub = (unsigned __int128)b[i] + borrow;
    out[i] = (uint64_t)(ai - sub);
    borrow = (ai < sub) ? 1ULL : 0ULL;
  }
  if (borrow) {
    uint64_t b2 = 0;
    uint64_t sub_c[4] = {SECP256K1_C, 0, 0, 0};
    for (int i = 0; i < 4; i++) {
      unsigned __int128 oi = out[i];
      unsigned __int128 s = (unsigned __int128)sub_c[i] + b2;
      out[i] = (uint64_t)(oi - s);
      b2 = (oi < s) ? 1ULL : 0ULL;
    }
  }
  if (u256_gte_p(out)) {
    u256_add_c_inplace(out, SECP256K1_C);
  }
}

static void oracle_fe_mul(const uint64_t a[4], const uint64_t b[4], uint64_t out[4]) {
  uint64_t t[8] = {0, 0, 0, 0, 0, 0, 0, 0};
  for (int i = 0; i < 4; i++) {
    unsigned __int128 carry = 0;
    for (int j = 0; j < 4; j++) {
      unsigned __int128 prod = (unsigned __int128)a[i] * b[j] + t[i + j] + carry;
      t[i + j] = (uint64_t)prod;
      carry = prod >> 64;
    }
    t[i + 4] = (uint64_t)carry;
  }
  unsigned __int128 carry = 0;
  for (int i = 0; i < 4; i++) {
    unsigned __int128 s = (unsigned __int128)t[i] + (unsigned __int128)t[i + 4] * SECP256K1_C + carry;
    out[i] = (uint64_t)s;
    carry = s >> 64;
  }
  unsigned __int128 fold = carry * (unsigned __int128)SECP256K1_C;
  for (int i = 0; i < 4 && fold > 0; i++) {
    unsigned __int128 s = (unsigned __int128)out[i] + (uint64_t)fold;
    out[i] = (uint64_t)s;
    fold = (fold >> 64) + (s >> 64);
  }
  if (fold > 0) {
    u256_add_c_inplace(out, (uint64_t)fold * SECP256K1_C);
  }
  while (u256_gte_p(out)) {
    u256_add_c_inplace(out, SECP256K1_C);
  }
}

static void random_canonical_fe(uint64_t u[4]) {
  do {
    u[0] = splitmix64();
    u[1] = splitmix64();
    u[2] = splitmix64();
    u[3] = splitmix64();
  } while (u256_gte_p(u));
}

/*
 * Generate uniform canonical a, b in (0, P) such that P <= a + b < 2^256
 * (triggering the second canonicalization reduction `s2 >= P` in Fe.add).
 */
static void random_canonical_sum_gte_p(uint64_t a[4], uint64_t b[4]) {
  uint64_t delta = splitmix64() % SECP256K1_C;
  uint64_t target[4] = {SECP256K1_P0 + delta, ~0ULL, ~0ULL, ~0ULL};
  do {
    random_canonical_fe(a);
  } while (a[3] == 0 && a[2] == 0 && a[1] == 0 && a[0] <= delta);

  uint64_t borrow = 0;
  for (int i = 0; i < 4; i++) {
    unsigned __int128 ti = target[i];
    unsigned __int128 sub = (unsigned __int128)a[i] + borrow;
    b[i] = (uint64_t)(ti - sub);
    borrow = (ti < sub) ? 1ULL : 0ULL;
  }
}

/* =========================================================================
 * 4. dudect Timing & Welch's t-Test Primitives
 * ========================================================================= */
static inline uint64_t dudect_ticks(void) {
#if defined(__x86_64__) || defined(_M_X64)
  uint32_t hi, lo;
  __asm__ volatile("lfence\n\trdtsc" : "=a"(lo), "=d"(hi) :: "memory");
  return ((uint64_t)hi << 32) | lo;
#elif defined(__aarch64__) || defined(_M_ARM64)
  uint64_t val;
  __asm__ volatile("isb\n\tmrs %0, cntvct_el0" : "=r"(val) :: "memory");
  return val;
#else
  return 0;
#endif
}

typedef struct {
  double mean[2];
  double m2[2];
  double n[2];
} dudect_ttest_t;

static inline void dudect_ttest_init(dudect_ttest_t *ctx) {
  memset(ctx, 0, sizeof(*ctx));
}

static inline void dudect_ttest_push(dudect_ttest_t *ctx, double x, uint8_t cls) {
  cls &= 1;
  ctx->n[cls] += 1.0;
  double delta = x - ctx->mean[cls];
  ctx->mean[cls] += delta / ctx->n[cls];
  ctx->m2[cls] += delta * (x - ctx->mean[cls]);
}

static inline double dudect_ttest_compute(const dudect_ttest_t *ctx) {
  if (ctx->n[0] < 2.0 || ctx->n[1] < 2.0) return 0.0;
  double v0 = ctx->m2[0] / (ctx->n[0] - 1.0);
  double v1 = ctx->m2[1] / (ctx->n[1] - 1.0);
  double denom = sqrt(v0 / ctx->n[0] + v1 / ctx->n[1]);
  if (denom <= 1e-12) return 0.0;
  return (ctx->mean[0] - ctx->mean[1]) / denom;
}

static int cmp_u64(const void *a, const void *b) {
  uint64_t x = *(const uint64_t *)a;
  uint64_t y = *(const uint64_t *)b;
  return (x > y) - (x < y);
}

typedef struct {
  size_t         n_meas;
  int64_t       *exec_times;
  uint8_t       *classes;
  dudect_ttest_t ttest_full;
  dudect_ttest_t ttest_crop95;
  dudect_ttest_t ttest_crop75;
  double         t_full;
  double         t_crop95;
  double         t_crop75;
  double         max_t;
} dudect_ctx_t;

static void dudect_init(dudect_ctx_t *ctx, size_t n_meas) {
  memset(ctx, 0, sizeof(*ctx));
  ctx->n_meas = n_meas;
  ctx->exec_times = (int64_t *)calloc(n_meas, sizeof(int64_t));
  ctx->classes = (uint8_t *)calloc(n_meas, sizeof(uint8_t));
  dudect_ttest_init(&ctx->ttest_full);
  dudect_ttest_init(&ctx->ttest_crop95);
  dudect_ttest_init(&ctx->ttest_crop75);
}

static void dudect_free(dudect_ctx_t *ctx) {
  free(ctx->exec_times);
  free(ctx->classes);
}

static double dudect_finalize(dudect_ctx_t *ctx, int drop_first) {
  size_t start = (size_t)drop_first < ctx->n_meas ? (size_t)drop_first : 0;
  size_t count = ctx->n_meas - start;
  uint64_t *sorted = (uint64_t *)malloc(count * sizeof(uint64_t));
  for (size_t i = 0; i < count; i++) {
    int64_t dt = ctx->exec_times[start + i];
    sorted[i] = dt > 0 ? (uint64_t)dt : 0;
  }
  qsort(sorted, count, sizeof(uint64_t), cmp_u64);
  int64_t pct95 = (int64_t)sorted[(size_t)(0.95 * (double)count)];
  int64_t pct75 = (int64_t)sorted[(size_t)(0.75 * (double)count)];
  free(sorted);

  for (size_t i = start; i < ctx->n_meas; i++) {
    int64_t dt = ctx->exec_times[i];
    if (dt <= 0) continue;
    uint8_t cls = ctx->classes[i];
    dudect_ttest_push(&ctx->ttest_full, (double)dt, cls);
    if (dt <= pct95) dudect_ttest_push(&ctx->ttest_crop95, (double)dt, cls);
    if (dt <= pct75) dudect_ttest_push(&ctx->ttest_crop75, (double)dt, cls);
  }
  ctx->t_full   = fabs(dudect_ttest_compute(&ctx->ttest_full));
  ctx->t_crop95 = fabs(dudect_ttest_compute(&ctx->ttest_crop95));
  ctx->t_crop75 = fabs(dudect_ttest_compute(&ctx->ttest_crop75));
  double m = ctx->t_full > ctx->t_crop95 ? ctx->t_full : ctx->t_crop95;
  ctx->max_t = ctx->t_crop75 > m ? ctx->t_crop75 : m;
  return ctx->max_t;
}

static uint64_t calibrate_rdtsc_overhead(void) {
  uint64_t samples[4096];
  for (int i = 0; i < 512; i++) {
    (void)dudect_ticks();
  }
  for (int i = 0; i < 4096; i++) {
    uint64_t t0 = dudect_ticks();
    uint64_t t1 = dudect_ticks();
    samples[i] = t1 >= t0 ? (t1 - t0) : 0;
  }
  qsort(samples, 4096, sizeof(uint64_t), cmp_u64);
  return samples[2048];
}

/* =========================================================================
 * 5. Result Record & Per-Function Differential + Timing Runners
 * ========================================================================= */
typedef struct {
  const char *fn_name;
  int         present;
  size_t      diff_trials;
  size_t      diff_rc1_pass;
  size_t      diff_rc2_pass;
  size_t      oracle_trials;
  size_t      oracle_pass;
  double      cyc_rc1_med;
  double      cyc_rc1_mean;
  double      cyc_rc2_med;
  double      cyc_rc2_mean;
  double      max_t_rc1;
  double      t_full_rc1;
  double      t_c95_rc1;
  double      t_c75_rc1;
  double      max_t_rc2;
  double      t_full_rc2;
  double      t_c95_rc2;
  double      t_c75_rc2;
} fn_report_t;

static void generate_edge_limb(size_t idx, uint64_t a[4], uint64_t b[4], uint64_t *m_out) {
  static const uint64_t special_words[12] = {
    0x0000000000000000ULL,
    0x0000000000000001ULL,
    0x0000000000000002ULL,
    0x00000001000003D1ULL, /* c = 2^32 + 977 */
    0x7FFFFFFFFFFFFFFFULL, /* 2^63 - 1 (Lean small-Nat upper limit) */
    0x8000000000000000ULL, /* 2^63 (Lean GMP mpz threshold) */
    0xFFFFFFFEFFFFFC2EULL, /* p0 - 1 */
    0xFFFFFFFEFFFFFC2FULL, /* p0 */
    0xFFFFFFFEFFFFFC30ULL, /* p0 + 1 */
    0xFFFFFFFFFFFFFFFEULL,
    0xFFFFFFFFFFFFFFFFULL,
    0x5555555555555555ULL
  };
  for (int j = 0; j < 4; j++) {
    a[j] = special_words[(idx + (size_t)j * 3 + (splitmix64() % 5)) % 12];
    b[j] = special_words[(idx * 7 + (size_t)j * 5 + (splitmix64() % 5)) % 12];
  }
  /* Inject exact limb-level equality patterns to exercise all 4 limbs of Fe.same */
  if (idx % 5 == 0) {
    memcpy(b, a, 32);
  } else if (idx % 5 < 4) {
    memcpy(b, a, 32);
    b[idx % 5] ^= (1ULL << (idx % 64));
  }
  *m_out = (idx & 1U) ? ~0ULL : 0ULL;
}

static lean_object *alloc_input_fe(fe_buf_t *slot, int rc, const uint64_t w[4]) {
#ifdef USE_LEAN_RUNTIME
  if (rc == 1) {
    lean_object *o = lean_alloc_ctor(0, 0, 32);
    lean_ctor_set_uint64(o, 0, w[0]);
    lean_ctor_set_uint64(o, 8, w[1]);
    lean_ctor_set_uint64(o, 16, w[2]);
    lean_ctor_set_uint64(o, 24, w[3]);
    return o;
  }
#endif
  init_fe_buf(slot, rc, w[0], w[1], w[2], w[3]);
  return &slot->m_header;
}

static inline void release_output_fe(lean_object *o) {
#ifdef USE_LEAN_RUNTIME
  lean_dec_ref(o);
#else
  (void)o;
#endif
}

/* L1d-resident aligned scratch buffers & branchless 256-entry class banks (total < 42 KB < 48 KB L1d) */
#define BANK_SIZE 256U
#define BANK_MASK (BANK_SIZE - 1U)
static fe_buf_t g_slot_a[64];
static fe_buf_t g_slot_b[64];
static uint64_t g_bank_a[2][BANK_SIZE][4] __attribute__((aligned(64)));
static uint64_t g_bank_b[2][BANK_SIZE][4] __attribute__((aligned(64)));
static uint64_t g_bank_m[2][BANK_SIZE]    __attribute__((aligned(64)));

static void warmup_cpu_pstate(void) {
  /* Spin ~25 ms (~70M TSC ticks at 2.8 GHz) so core transitions from idle C1E/P-state to steady P0 */
  uint64_t start = dudect_ticks();
  uint64_t acc = 0x123456789ABCDEF0ULL;
  while (dudect_ticks() - start < 75000000ULL) {
    acc = acc * 0xbf58476d1ce4e5b9ULL + 0x9e3779b97f4a7c15ULL;
  }
  g_sink ^= acc;
}

static void run_binary_suite(
    const char *name,
    fe_bin_fn_t cand_fn,
    fe_bin_fn_t ref_fn,
    void (*oracle_fn)(const uint64_t[4], const uint64_t[4], uint64_t[4]),
    uint64_t rdtsc_overhead,
    fn_report_t *rep) {
  memset(rep, 0, sizeof(*rep));
  rep->fn_name = name;
  rep->present = 1;
  rep->diff_trials = N_DIFF;

  /* --- A. 100,000-input Differential Bit-Exactness (both m_rc = 1 and m_rc = 2) --- */
  rng_seed(0xC0FFEE123456789ULL ^ (uint64_t)(uintptr_t)name[3]);
  fe_buf_t ref_a, ref_b, cand_a, cand_b;
  for (size_t i = 0; i < N_DIFF; i++) {
    uint64_t a[4], b[4], dummy_m;
    int is_canonical = 0;
    if (i < 5000) {
      generate_edge_limb(i, a, b, &dummy_m);
      is_canonical = (!u256_gte_p(a) && !u256_gte_p(b));
    } else if (i < 50000) {
      random_canonical_fe(a);
      random_canonical_fe(b);
      is_canonical = 1;
    } else {
      for (int j = 0; j < 4; j++) {
        a[j] = splitmix64();
        b[j] = splitmix64();
      }
      is_canonical = (!u256_gte_p(a) && !u256_gte_p(b));
    }

    /* Reference Pass 0 */
    freestanding_reset_pool();
    init_fe_buf(&ref_a, 0, a[0], a[1], a[2], a[3]);
    lean_object *rb_ptr = alloc_input_fe(&ref_b, 1, b);
    lean_object *r_ref = ref_fn(&ref_a.m_header, rb_ptr);
    uint64_t w_ref[4];
    read_fe_limbs(r_ref, w_ref);
    release_output_fe(r_ref);

    if (is_canonical && oracle_fn != NULL) {
      uint64_t w_ora[4];
      oracle_fn(a, b, w_ora);
      rep->oracle_trials++;
      if (memcmp(w_ref, w_ora, 32) == 0) {
        rep->oracle_pass++;
      }
    }

    /* Candidate m_rc = 1 (exclusive in-place) */
    freestanding_reset_pool();
    init_fe_buf(&cand_a, 0, a[0], a[1], a[2], a[3]);
    lean_object *cb1_ptr = alloc_input_fe(&cand_b, 1, b);
    lean_object *r_c1 = cand_fn(&cand_a.m_header, cb1_ptr);
    uint64_t w_c1[4];
    read_fe_limbs(r_c1, w_c1);
    if (memcmp(w_c1, w_ref, 32) == 0) {
      rep->diff_rc1_pass++;
    } else if (rep->diff_rc1_pass == i) {
      fprintf(stderr, "[DIFF FAIL rc=1] %s/%s trial %zu:\n"
              "  got: %016llx %016llx %016llx %016llx\n"
              "  ref: %016llx %016llx %016llx %016llx\n",
              LABEL, name, i,
              (unsigned long long)w_c1[0], (unsigned long long)w_c1[1],
              (unsigned long long)w_c1[2], (unsigned long long)w_c1[3],
              (unsigned long long)w_ref[0], (unsigned long long)w_ref[1],
              (unsigned long long)w_ref[2], (unsigned long long)w_ref[3]);
    }
    release_output_fe(r_c1);

    /* Candidate m_rc = 2 (shared allocation) */
    freestanding_reset_pool();
    init_fe_buf(&cand_a, 0, a[0], a[1], a[2], a[3]);
    init_fe_buf(&cand_b, 2, b[0], b[1], b[2], b[3]);
    lean_object *r_c2 = cand_fn(&cand_a.m_header, &cand_b.m_header);
    uint64_t w_c2[4];
    read_fe_limbs(r_c2, w_c2);
    if (memcmp(w_c2, w_ref, 32) == 0 && cand_b.m_header.m_rc == 1 && r_c2 != &cand_b.m_header) {
      rep->diff_rc2_pass++;
    } else if (rep->diff_rc2_pass == i) {
      fprintf(stderr, "[DIFF FAIL rc=2] %s/%s trial %zu (b.rc=%d, aliased=%d)\n",
              LABEL, name, i, cand_b.m_header.m_rc, r_c2 == &cand_b.m_header);
    }
    release_output_fe(r_c2);
  }

  /* --- B. Calibrated rdtsc Cycles/Op (m_rc = 1 and m_rc = 2) --- */
  uint64_t *cyc_samples = (uint64_t *)malloc(CYC_ITERS * sizeof(uint64_t));
  for (int rc = 1; rc <= 2; rc++) {
    lean_object *b_ptrs[CYC_BATCH];
    lean_object *outs[CYC_BATCH];
    uint64_t acc = 0;

    for (int it = -256; it < CYC_ITERS; it++) {
      freestanding_reset_pool();
      for (int k = 0; k < CYC_BATCH; k++) {
        uint64_t a[4], b[4];
        random_canonical_fe(a);
        random_canonical_fe(b);
        init_fe_buf(&g_slot_a[k], 0, a[0], a[1], a[2], a[3]);
        b_ptrs[k] = alloc_input_fe(&g_slot_b[k], rc, b);
      }
      uint64_t t0 = dudect_ticks();
      for (int k = 0; k < CYC_BATCH; k++) {
        outs[k] = cand_fn(&g_slot_a[k].m_header, b_ptrs[k]);
        acc ^= lean_ctor_get_uint64(outs[k], 0);
      }
      uint64_t t1 = dudect_ticks();
      for (int k = 0; k < CYC_BATCH; k++) {
        release_output_fe(outs[k]);
      }
      if (it >= 0) {
        uint64_t raw = t1 > t0 ? (t1 - t0) : 0;
        cyc_samples[it] = raw > rdtsc_overhead ? (raw - rdtsc_overhead) : 0;
      }
    }
    g_sink ^= acc;
    qsort(cyc_samples, CYC_ITERS, sizeof(uint64_t), cmp_u64);
    double med = (double)cyc_samples[CYC_ITERS / 2] / (double)CYC_BATCH;
    size_t lo = (size_t)(0.10 * CYC_ITERS), hi = (size_t)(0.90 * CYC_ITERS);
    double sum = 0.0;
    for (size_t i = lo; i < hi; i++) sum += (double)cyc_samples[i];
    double tmean = (sum / (double)(hi - lo)) / (double)CYC_BATCH;
    if (rc == 1) {
      rep->cyc_rc1_med = med;
      rep->cyc_rc1_mean = tmean;
    } else {
      rep->cyc_rc2_med = med;
      rep->cyc_rc2_mean = tmean;
    }
  }
  free(cyc_samples);

  /* --- C. dudect Welch's t-Test (N = N_MEAS batches, m_rc = 1 and m_rc = 2) ---
   * Class 0: Fixed non-zero 62-bit random limbs (fa > fb, fa + fb < 2^254 < p,
   *          eliminating zero-operand multiplier bias while keeping carry=0 / borrow=0
   *          and < 2^63 small-Nat range to expose both ite-u64 -O0 and naive-bitvec leaks).
   * Class 1: Uniform random canonical 256-bit field elements (50% carry/borrow, 50% >= 2^63).
   */
  for (int rc = 1; rc <= 2; rc++) {
    double rep_tmax[DUDECT_REPS];
    double rep_tfull[DUDECT_REPS], rep_tc95[DUDECT_REPS], rep_tc75[DUDECT_REPS];
    for (int rep_i = 0; rep_i < DUDECT_REPS; rep_i++) {
      dudect_ctx_t ctx;
      int attempts = 0;
      do {
        dudect_init(&ctx, N_MEAS);
        rng_seed(0xD0DEC70000ULL + (uint64_t)rc * 1337ULL + (uint64_t)rep_i * 0x9E3779B9ULL +
                 (uint64_t)attempts * 0x517CC1B7ULL);
        uint64_t fa[4], fb[4];
        for (int j = 0; j < 4; j++) {
          fa[j] = ((splitmix64() >> 2) | 0x2000000000000001ULL);
          fb[j] = ((splitmix64() >> 3) | 0x0800000000000001ULL);
        }
        int is_fe_add = (strcmp(name, "Fe.add") == 0);
        for (size_t k = 0; k < BANK_SIZE; k++) {
          memcpy(g_bank_a[0][k], fa, 32);
          memcpy(g_bank_b[0][k], fb, 32);
          if (is_fe_add && (k & 1U)) {
            random_canonical_sum_gte_p(g_bank_a[1][k], g_bank_b[1][k]);
          } else {
            random_canonical_fe(g_bank_a[1][k]);
            random_canonical_fe(g_bank_b[1][k]);
          }
        }
        for (size_t i = 0; i < N_MEAS; i++) {
          ctx.classes[i] = (uint8_t)(splitmix64() & 1ULL);
        }

        lean_object *b_ptrs[BATCH_SIZE];
        lean_object *outs[BATCH_SIZE];
        uint64_t acc = 0;
        long niv0 = get_involuntary_ctx_switches();

        /* Branchless input staging: identical instruction stream & bank offset for both classes */
        for (size_t i = 0; i < N_MEAS; i++) {
          uint8_t cls = ctx.classes[i];
          freestanding_reset_pool();
          size_t base = i * (size_t)BATCH_SIZE;
          for (int k = 0; k < BATCH_SIZE; k++) {
            size_t idx = (base + (size_t)k) & BANK_MASK;
            const uint64_t *sa = g_bank_a[cls][idx];
            const uint64_t *sb = g_bank_b[cls][idx];
            init_fe_buf(&g_slot_a[k], 0, sa[0], sa[1], sa[2], sa[3]);
            b_ptrs[k] = alloc_input_fe(&g_slot_b[k], rc, sb);
          }

          uint64_t t0 = dudect_ticks();
          for (int k = 0; k < BATCH_SIZE; k++) {
            outs[k] = cand_fn(&g_slot_a[k].m_header, b_ptrs[k]);
            acc ^= lean_ctor_get_uint64(outs[k], 0);
          }
          uint64_t t1 = dudect_ticks();
          ctx.exec_times[i] = (int64_t)(t1 - t0);

          for (int k = 0; k < BATCH_SIZE; k++) {
            release_output_fe(outs[k]);
          }
        }
        long niv1 = get_involuntary_ctx_switches();
        g_sink ^= acc;
        rep_tmax[rep_i]  = dudect_finalize(&ctx, DROP_FIRST);
        rep_tfull[rep_i] = ctx.t_full;
        rep_tc95[rep_i]  = ctx.t_crop95;
        rep_tc75[rep_i]  = ctx.t_crop75;
        dudect_free(&ctx);
        attempts++;
        if (niv1 == niv0) break;
      } while (attempts < 3);
    }
    /* Select median trial by max_t across DUDECT_REPS independent N_MEAS runs */
    int best = 0;
    if (DUDECT_REPS == 3) {
      int a = 0, b = 1, c = 2;
      if (rep_tmax[a] > rep_tmax[b]) { int t = a; a = b; b = t; }
      if (rep_tmax[b] > rep_tmax[c]) { int t = b; b = c; c = t; }
      if (rep_tmax[a] > rep_tmax[b]) { int t = a; a = b; b = t; }
      best = b;
    }
    if (rc == 1) {
      rep->max_t_rc1  = rep_tmax[best];
      rep->t_full_rc1 = rep_tfull[best];
      rep->t_c95_rc1  = rep_tc95[best];
      rep->t_c75_rc1  = rep_tc75[best];
    } else {
      rep->max_t_rc2  = rep_tmax[best];
      rep->t_full_rc2 = rep_tfull[best];
      rep->t_c95_rc2  = rep_tc95[best];
      rep->t_c75_rc2  = rep_tc75[best];
    }
  }
}

static void run_choose_suite(
    const char *name,
    fe_choose_fn_t cand_fn,
    fe_choose_fn_t ref_fn,
    uint64_t rdtsc_overhead,
    fn_report_t *rep) {
  memset(rep, 0, sizeof(*rep));
  rep->fn_name = name;
  rep->present = 1;
  rep->diff_trials = N_DIFF;

  /* --- A. 100,000-input Differential Bit-Exactness --- */
  rng_seed(0xC4005E123456789ULL);
  fe_buf_t ref_a, ref_b, cand_a, cand_b;
  for (size_t i = 0; i < N_DIFF; i++) {
    uint64_t a[4], b[4], m;
    if (i < 5000) {
      generate_edge_limb(i, a, b, &m);
    } else if (i < 70000) {
      /* Canonical Ct mask domain: m in {0x0000000000000000, 0xFFFFFFFFFFFFFFFF} */
      random_canonical_fe(a);
      random_canonical_fe(b);
      m = 0ULL - (splitmix64() & 1ULL);
    } else {
      for (int j = 0; j < 4; j++) {
        a[j] = splitmix64();
        b[j] = splitmix64();
      }
#ifdef CHOOSE_MASK_BOOL_ONLY
      m = 0ULL - (splitmix64() & 1ULL);
#else
      m = splitmix64();
#endif
    }

    freestanding_reset_pool();
    init_fe_buf(&ref_a, 0, a[0], a[1], a[2], a[3]);
    lean_object *rb_ptr = alloc_input_fe(&ref_b, 1, b);
    lean_object *r_ref = ref_fn(m, &ref_a.m_header, rb_ptr);
    uint64_t w_ref[4];
    read_fe_limbs(r_ref, w_ref);
    release_output_fe(r_ref);

    if (m == 0ULL || m == ~0ULL) {
      rep->oracle_trials++;
      const uint64_t *exp = (m == ~0ULL) ? a : b;
      if (memcmp(w_ref, exp, 32) == 0) rep->oracle_pass++;
    }

    /* Candidate m_rc = 1 */
    freestanding_reset_pool();
    init_fe_buf(&cand_a, 2, a[0], a[1], a[2], a[3]);
    lean_object *cb1_ptr = alloc_input_fe(&cand_b, 1, b);
    lean_object *r_c1 = cand_fn(m, &cand_a.m_header, cb1_ptr);
    uint64_t w_c1[4];
    read_fe_limbs(r_c1, w_c1);
    if (memcmp(w_c1, w_ref, 32) == 0) {
      rep->diff_rc1_pass++;
    } else if (rep->diff_rc1_pass == i) {
      fprintf(stderr, "[DIFF FAIL rc=1] %s/%s trial %zu (m=0x%016llx)\n",
              LABEL, name, i, (unsigned long long)m);
    }
    release_output_fe(r_c1);

    /* Candidate m_rc = 2 (supports both owned-b alloc and borrowed-b inc_ref ABIs) */
    freestanding_reset_pool();
    init_fe_buf(&cand_a, 2, a[0], a[1], a[2], a[3]);
    init_fe_buf(&cand_b, 2, b[0], b[1], b[2], b[3]);
    lean_object *r_c2 = cand_fn(m, &cand_a.m_header, &cand_b.m_header);
    uint64_t w_c2[4];
    read_fe_limbs(r_c2, w_c2);
    if (memcmp(w_c2, w_ref, 32) == 0 && memcmp(cand_b.limbs, b, 32) == 0) {
      rep->diff_rc2_pass++;
    }
    release_output_fe(r_c2);
  }

  /* --- B. Calibrated rdtsc Cycles/Op --- */
  uint64_t *cyc_samples = (uint64_t *)malloc(CYC_ITERS * sizeof(uint64_t));
  for (int rc = 1; rc <= 2; rc++) {
    uint64_t masks[CYC_BATCH];
    lean_object *b_ptrs[CYC_BATCH];
    lean_object *outs[CYC_BATCH];
    uint64_t acc = 0;

    for (int it = -256; it < CYC_ITERS; it++) {
      freestanding_reset_pool();
      for (int k = 0; k < CYC_BATCH; k++) {
        uint64_t a[4], b[4];
        random_canonical_fe(a);
        random_canonical_fe(b);
        masks[k] = 0ULL - (splitmix64() & 1ULL);
        init_fe_buf(&g_slot_a[k], 2, a[0], a[1], a[2], a[3]);
        b_ptrs[k] = alloc_input_fe(&g_slot_b[k], rc, b);
      }
      uint64_t t0 = dudect_ticks();
      for (int k = 0; k < CYC_BATCH; k++) {
        outs[k] = cand_fn(masks[k], &g_slot_a[k].m_header, b_ptrs[k]);
        acc ^= lean_ctor_get_uint64(outs[k], 0);
      }
      uint64_t t1 = dudect_ticks();
      for (int k = 0; k < CYC_BATCH; k++) {
        release_output_fe(outs[k]);
      }
      if (it >= 0) {
        uint64_t raw = t1 > t0 ? (t1 - t0) : 0;
        cyc_samples[it] = raw > rdtsc_overhead ? (raw - rdtsc_overhead) : 0;
      }
    }
    g_sink ^= acc;
    qsort(cyc_samples, CYC_ITERS, sizeof(uint64_t), cmp_u64);
    double med = (double)cyc_samples[CYC_ITERS / 2] / (double)CYC_BATCH;
    size_t lo = (size_t)(0.10 * CYC_ITERS), hi = (size_t)(0.90 * CYC_ITERS);
    double sum = 0.0;
    for (size_t i = lo; i < hi; i++) sum += (double)cyc_samples[i];
    double tmean = (sum / (double)(hi - lo)) / (double)CYC_BATCH;
    if (rc == 1) {
      rep->cyc_rc1_med = med;
      rep->cyc_rc1_mean = tmean;
    } else {
      rep->cyc_rc2_med = med;
      rep->cyc_rc2_mean = tmean;
    }
  }
  free(cyc_samples);

  /* --- C. dudect Welch's t-Test ---
   * Class 0: Fixed mask m = 0x0000000000000000 and fixed non-zero 62-bit random (fa, fb).
   * Class 1: Random mask m in {0x0, 0xFFFF...FFFF} (50/50) and random 256-bit (ra, rb).
   */
  for (int rc = 1; rc <= 2; rc++) {
    double rep_tmax[DUDECT_REPS];
    double rep_tfull[DUDECT_REPS], rep_tc95[DUDECT_REPS], rep_tc75[DUDECT_REPS];
    for (int rep_i = 0; rep_i < DUDECT_REPS; rep_i++) {
      dudect_ctx_t ctx;
      int attempts = 0;
      do {
        dudect_init(&ctx, N_MEAS);
        rng_seed(0xD0DEC7C400ULL + (uint64_t)rc * 1337ULL + (uint64_t)rep_i * 0x9E3779B9ULL +
                 (uint64_t)attempts * 0x517CC1B7ULL);
        uint64_t fa[4], fb[4];
        for (int j = 0; j < 4; j++) {
          fa[j] = (splitmix64() >> 1) | 0x1000000000000001ULL;
          fb[j] = (splitmix64() >> 1) | 0x2000000000000001ULL;
        }
        for (size_t k = 0; k < BANK_SIZE; k++) {
          memcpy(g_bank_a[0][k], fa, 32);
          memcpy(g_bank_b[0][k], fb, 32);
          g_bank_m[0][k] = 0ULL;
          random_canonical_fe(g_bank_a[1][k]);
          random_canonical_fe(g_bank_b[1][k]);
          g_bank_m[1][k] = 0ULL - (splitmix64() & 1ULL);
        }
        for (size_t i = 0; i < N_MEAS; i++) {
          ctx.classes[i] = (uint8_t)(splitmix64() & 1ULL);
        }

        uint64_t masks[BATCH_SIZE];
        lean_object *b_ptrs[BATCH_SIZE];
        lean_object *outs[BATCH_SIZE];
        uint64_t acc = 0;
        long niv0 = get_involuntary_ctx_switches();

        for (size_t i = 0; i < N_MEAS; i++) {
          uint8_t cls = ctx.classes[i];
          freestanding_reset_pool();
          size_t base = i * (size_t)BATCH_SIZE;
          for (int k = 0; k < BATCH_SIZE; k++) {
            size_t idx = (base + (size_t)k) & BANK_MASK;
            const uint64_t *sa = g_bank_a[cls][idx];
            const uint64_t *sb = g_bank_b[cls][idx];
            masks[k] = g_bank_m[cls][idx];
            init_fe_buf(&g_slot_a[k], 2, sa[0], sa[1], sa[2], sa[3]);
            b_ptrs[k] = alloc_input_fe(&g_slot_b[k], rc, sb);
          }

          uint64_t t0 = dudect_ticks();
          for (int k = 0; k < BATCH_SIZE; k++) {
            outs[k] = cand_fn(masks[k], &g_slot_a[k].m_header, b_ptrs[k]);
            acc ^= lean_ctor_get_uint64(outs[k], 0);
          }
          uint64_t t1 = dudect_ticks();
          ctx.exec_times[i] = (int64_t)(t1 - t0);

          for (int k = 0; k < BATCH_SIZE; k++) {
            release_output_fe(outs[k]);
          }
        }
        long niv1 = get_involuntary_ctx_switches();
        g_sink ^= acc;
        rep_tmax[rep_i]  = dudect_finalize(&ctx, DROP_FIRST);
        rep_tfull[rep_i] = ctx.t_full;
        rep_tc95[rep_i]  = ctx.t_crop95;
        rep_tc75[rep_i]  = ctx.t_crop75;
        dudect_free(&ctx);
        attempts++;
        if (niv1 == niv0) break;
      } while (attempts < 3);
    }
    int best = 0;
    if (DUDECT_REPS == 3) {
      int a = 0, b = 1, c = 2;
      if (rep_tmax[a] > rep_tmax[b]) { int t = a; a = b; b = t; }
      if (rep_tmax[b] > rep_tmax[c]) { int t = b; b = c; c = t; }
      if (rep_tmax[a] > rep_tmax[b]) { int t = a; a = b; b = t; }
      best = b;
    }
    if (rc == 1) {
      rep->max_t_rc1  = rep_tmax[best];
      rep->t_full_rc1 = rep_tfull[best];
      rep->t_c95_rc1  = rep_tc95[best];
      rep->t_c75_rc1  = rep_tc75[best];
    } else {
      rep->max_t_rc2  = rep_tmax[best];
      rep->t_full_rc2 = rep_tfull[best];
      rep->t_c95_rc2  = rep_tc95[best];
      rep->t_c75_rc2  = rep_tc75[best];
    }
  }
}

static void run_same_suite(
    const char *name,
    fe_same_fn_t cand_fn,
    fe_same_fn_t ref_fn,
    uint64_t rdtsc_overhead,
    fn_report_t *rep) {
  memset(rep, 0, sizeof(*rep));
  rep->fn_name = name;
  rep->present = 1;
  rep->diff_trials = N_DIFF;

  /* --- A. 100,000-input Differential Bit-Exactness --- */
  rng_seed(0x5A3E123456789ULL);
  fe_buf_t ref_a, ref_b, cand_a, cand_b;
  for (size_t i = 0; i < N_DIFF; i++) {
    uint64_t a[4], b[4], dummy_m;
    if (i < 5000) {
      generate_edge_limb(i, a, b, &dummy_m);
    } else {
      for (int j = 0; j < 4; j++) {
        a[j] = splitmix64();
        b[j] = a[j];
      }
      size_t mode = i % 6;
      if (mode < 4) {
        b[mode] ^= (splitmix64() | 1ULL); /* mismatch on limb 0, 1, 2, or 3 */
      } else if (mode == 4) {
        for (int j = 0; j < 4; j++) b[j] = splitmix64();
      }
      /* mode == 5: exact 256-bit match */
    }

    init_fe_buf(&ref_a, 0, a[0], a[1], a[2], a[3]);
    init_fe_buf(&ref_b, 1, b[0], b[1], b[2], b[3]);
    uint8_t r_ref = ref_fn(&ref_a.m_header, &ref_b.m_header);

    uint8_t r_ora = (memcmp(a, b, 32) == 0) ? 1 : 0;
    rep->oracle_trials++;
    if (r_ref == r_ora) rep->oracle_pass++;

    init_fe_buf(&cand_a, 0, a[0], a[1], a[2], a[3]);
    init_fe_buf(&cand_b, 1, b[0], b[1], b[2], b[3]);
    uint8_t r_c1 = cand_fn(&cand_a.m_header, &cand_b.m_header);
    if (r_c1 == r_ref) rep->diff_rc1_pass++;

    init_fe_buf(&cand_b, 2, b[0], b[1], b[2], b[3]);
    uint8_t r_c2 = cand_fn(&cand_a.m_header, &cand_b.m_header);
    if (r_c2 == r_ref && cand_b.m_header.m_rc == 2) rep->diff_rc2_pass++;
  }

  /* --- B. Calibrated rdtsc Cycles/Op (rc=1: equal 4-limb path; rc=2: random mismatch path) --- */
  uint64_t *cyc_samples = (uint64_t *)malloc(CYC_ITERS * sizeof(uint64_t));
  for (int mode = 0; mode < 2; mode++) {
    uint64_t acc = 0;
    for (int it = -256; it < CYC_ITERS; it++) {
      for (int k = 0; k < CYC_BATCH; k++) {
        uint64_t a[4], b[4];
        for (int j = 0; j < 4; j++) {
          a[j] = splitmix64();
          b[j] = (mode == 0) ? a[j] : splitmix64();
        }
        init_fe_buf(&g_slot_a[k], 1, a[0], a[1], a[2], a[3]);
        init_fe_buf(&g_slot_b[k], 1, b[0], b[1], b[2], b[3]);
      }
      uint64_t t0 = dudect_ticks();
      for (int k = 0; k < CYC_BATCH; k++) {
        acc ^= cand_fn(&g_slot_a[k].m_header, &g_slot_b[k].m_header);
      }
      uint64_t t1 = dudect_ticks();
      if (it >= 0) {
        uint64_t raw = t1 > t0 ? (t1 - t0) : 0;
        cyc_samples[it] = raw > rdtsc_overhead ? (raw - rdtsc_overhead) : 0;
      }
    }
    g_sink ^= acc;
    qsort(cyc_samples, CYC_ITERS, sizeof(uint64_t), cmp_u64);
    double med = (double)cyc_samples[CYC_ITERS / 2] / (double)CYC_BATCH;
    size_t lo = (size_t)(0.10 * CYC_ITERS), hi = (size_t)(0.90 * CYC_ITERS);
    double sum = 0.0;
    for (size_t i = lo; i < hi; i++) sum += (double)cyc_samples[i];
    double tmean = (sum / (double)(hi - lo)) / (double)CYC_BATCH;
    if (mode == 0) {
      rep->cyc_rc1_med = med;   /* all-4-limbs equal path */
      rep->cyc_rc1_mean = tmean;
    } else {
      rep->cyc_rc2_med = med;   /* early-exit limb-0 mismatch path */
      rep->cyc_rc2_mean = tmean;
    }
  }
  free(cyc_samples);

  /* --- C. dudect Welch's t-Test (Negative Control: equal vs limb-0 mismatch) --- */
  for (int rc = 1; rc <= 2; rc++) {
    rng_seed(0xD0DEC75A3EULL + (uint64_t)rc * 1337ULL);
    dudect_ctx_t ctx;
    dudect_init(&ctx, N_MEAS);
    for (size_t k = 0; k < BANK_SIZE; k++) {
      uint64_t x0 = splitmix64(), x1 = splitmix64(), x2 = splitmix64(), x3 = splitmix64();
      g_bank_a[0][k][0] = x0; g_bank_a[0][k][1] = x1; g_bank_a[0][k][2] = x2; g_bank_a[0][k][3] = x3;
      g_bank_b[0][k][0] = x0; g_bank_b[0][k][1] = x1; g_bank_b[0][k][2] = x2; g_bank_b[0][k][3] = x3;
      uint64_t y0 = splitmix64(), y1 = splitmix64(), y2 = splitmix64(), y3 = splitmix64();
      g_bank_a[1][k][0] = y0; g_bank_a[1][k][1] = y1; g_bank_a[1][k][2] = y2; g_bank_a[1][k][3] = y3;
      g_bank_b[1][k][0] = y0 ^ 1ULL; g_bank_b[1][k][1] = y1; g_bank_b[1][k][2] = y2; g_bank_b[1][k][3] = y3;
    }
    for (size_t i = 0; i < N_MEAS; i++) {
      ctx.classes[i] = (uint8_t)(splitmix64() & 1ULL);
    }
    uint64_t acc = 0;

    for (size_t i = 0; i < N_MEAS; i++) {
      uint8_t cls = ctx.classes[i];
      size_t base = i * (size_t)BATCH_SIZE;
      for (int k = 0; k < BATCH_SIZE; k++) {
        size_t idx = (base + (size_t)k) & BANK_MASK;
        const uint64_t *sa = g_bank_a[cls][idx];
        const uint64_t *sb = g_bank_b[cls][idx];
        init_fe_buf(&g_slot_a[k], rc, sa[0], sa[1], sa[2], sa[3]);
        init_fe_buf(&g_slot_b[k], rc, sb[0], sb[1], sb[2], sb[3]);
      }
      uint64_t t0 = dudect_ticks();
      for (int k = 0; k < BATCH_SIZE; k++) {
        acc ^= cand_fn(&g_slot_a[k].m_header, &g_slot_b[k].m_header);
      }
      uint64_t t1 = dudect_ticks();
      ctx.exec_times[i] = (int64_t)(t1 - t0);
    }
    g_sink ^= acc;
    double tmax = dudect_finalize(&ctx, DROP_FIRST);
    if (rc == 1) {
      rep->max_t_rc1  = tmax;
      rep->t_full_rc1 = ctx.t_full;
      rep->t_c95_rc1  = ctx.t_crop95;
      rep->t_c75_rc1  = ctx.t_crop75;
    } else {
      rep->max_t_rc2  = tmax;
      rep->t_full_rc2 = ctx.t_full;
      rep->t_c95_rc2  = ctx.t_crop95;
      rep->t_c75_rc2  = ctx.t_crop75;
    }
    dudect_free(&ctx);
  }
}

/* =========================================================================
 * 6. Main Entrypoint, CPU Pinning & JSON / Table Emitter
 * ========================================================================= */
static void pin_to_benchmark_cpu(void) {
#if defined(__linux__)
  int target_cpu = 21;
  const char *env_cpu = getenv("BENCH_CPU");
  if (env_cpu != NULL && env_cpu[0] != '\0') {
    target_cpu = atoi(env_cpu);
  }
  cpu_set_t mask;
  CPU_ZERO(&mask);
  CPU_SET(target_cpu, &mask);
  (void)sched_setaffinity(0, sizeof(mask), &mask);
#endif
}

static void print_json_report(FILE *fp, const fn_report_t *reps, int count, uint64_t overhead) {
  fprintf(fp, "{\"label\":\"%s\",\"n_diff\":%d,\"n_meas\":%d,\"batch\":%d,\"rdtsc_overhead\":%llu,\"functions\":[",
          LABEL, N_DIFF, N_MEAS, BATCH_SIZE, (unsigned long long)overhead);
  int first = 1;
  for (int i = 0; i < count; i++) {
    if (!reps[i].present) continue;
    if (!first) fprintf(fp, ",");
    first = 0;
    const fn_report_t *r = &reps[i];
    fprintf(fp,
            "{\"fn\":\"%s\",\"diff_trials\":%zu,\"diff_rc1_pass\":%zu,\"diff_rc2_pass\":%zu,"
            "\"oracle_trials\":%zu,\"oracle_pass\":%zu,"
            "\"cyc_rc1_med\":%.2f,\"cyc_rc1_mean\":%.2f,"
            "\"cyc_rc2_med\":%.2f,\"cyc_rc2_mean\":%.2f,"
            "\"max_t_rc1\":%.2f,\"t_full_rc1\":%.2f,\"t_c95_rc1\":%.2f,\"t_c75_rc1\":%.2f,"
            "\"verdict_rc1\":\"%s\","
            "\"max_t_rc2\":%.2f,\"t_full_rc2\":%.2f,\"t_c95_rc2\":%.2f,\"t_c75_rc2\":%.2f,"
            "\"verdict_rc2\":\"%s\"}",
            r->fn_name, r->diff_trials, r->diff_rc1_pass, r->diff_rc2_pass,
            r->oracle_trials, r->oracle_pass,
            r->cyc_rc1_med, r->cyc_rc1_mean,
            r->cyc_rc2_med, r->cyc_rc2_mean,
            r->max_t_rc1, r->t_full_rc1, r->t_c95_rc1, r->t_c75_rc1,
            r->max_t_rc1 >= 4.5 ? "LEAK" : "PASS",
            r->max_t_rc2, r->t_full_rc2, r->t_c95_rc2, r->t_c75_rc2,
            r->max_t_rc2 >= 4.5 ? "LEAK" : "PASS");
  }
  fprintf(fp, "]}\n");
}

int main(int argc, char **argv) {
  const char *json_path = NULL;
  for (int i = 1; i < argc; i++) {
    if (strcmp(argv[i], "--json") == 0 && i + 1 < argc) {
      json_path = argv[++i];
    }
  }

  pin_to_benchmark_cpu();

#ifdef USE_LEAN_RUNTIME
  lean_initialize_runtime_module();
#ifdef MOD_INIT
  {
    lean_object *init_res = MOD_INIT(1);
    if (lean_io_result_is_error(init_res)) {
      fprintf(stderr, "ERROR: Lean module initialization failed for %s\n", LABEL);
      return 1;
    }
    lean_dec_ref(init_res);
  }
#endif
#endif

  /* Touch static scratch buffers to lock pages into TLB / L1d and warm core to P0 */
  memset(g_slot_a, 0, sizeof(g_slot_a));
  memset(g_slot_b, 0, sizeof(g_slot_b));
  memset(g_bank_a, 0, sizeof(g_bank_a));
  memset(g_bank_b, 0, sizeof(g_bank_b));
  memset(g_bank_m, 0, sizeof(g_bank_m));
#ifndef USE_LEAN_RUNTIME
  memset(g_alloc_ring, 0, sizeof(g_alloc_ring));
#endif
  warmup_cpu_pstate();

  uint64_t overhead = calibrate_rdtsc_overhead();
  fn_report_t reps[5];
  memset(reps, 0, sizeof(reps));

#ifdef FN_ADD
  run_binary_suite("Fe.add", FN_ADD, ref_Fe_add, oracle_fe_add, overhead, &reps[0]);
#endif
#ifdef FN_SUB
  run_binary_suite("Fe.sub", FN_SUB, ref_Fe_sub, oracle_fe_sub, overhead, &reps[1]);
#endif
#ifdef FN_CHOOSE
  run_choose_suite("Fe.choose", FN_CHOOSE, ref_Fe_choose, overhead, &reps[2]);
#endif
#ifdef FN_MUL
  run_binary_suite("Fe.mul", FN_MUL, ref_Fe_mul, oracle_fe_mul, overhead, &reps[3]);
#endif
#ifdef FN_SAME
  run_same_suite("Fe.same", FN_SAME, ref_Fe_same, overhead, &reps[4]);
#endif

  printf("=== %s (N_DIFF=%d, N_MEAS=%d x %d, rdtsc_ovh=%llu ticks) ===\n",
         LABEL, N_DIFF, N_MEAS, BATCH_SIZE, (unsigned long long)overhead);
  printf("%-10s | %-21s | %10s %10s | %9s %-6s | %9s %-6s\n",
         "Function", "Diff (rc=1 / rc=2)", "cyc(rc=1)", "cyc(rc=2)",
         "|t|(rc=1)", "Verd1", "|t|(rc=2)", "Verd2");
  printf("-----------+-----------------------+-----------------------+------------------+------------------\n");

  int diff_failed = 0;
  for (int i = 0; i < 5; i++) {
    if (!reps[i].present) continue;
    const fn_report_t *r = &reps[i];
    if (r->diff_rc1_pass != r->diff_trials || r->diff_rc2_pass != r->diff_trials ||
        r->oracle_pass != r->oracle_trials) {
      diff_failed = 1;
    }
    char diff_buf[64];
    snprintf(diff_buf, sizeof(diff_buf), "%zu/%zu", r->diff_rc1_pass, r->diff_rc2_pass);
    printf("%-10s | %-21s | %10.1f %10.1f | %9.2f %-6s | %9.2f %-6s\n",
           r->fn_name, diff_buf,
           r->cyc_rc1_med, r->cyc_rc2_med,
           r->max_t_rc1, r->max_t_rc1 >= 4.5 ? "LEAK" : "PASS",
           r->max_t_rc2, r->max_t_rc2 >= 4.5 ? "LEAK" : "PASS");
  }
  printf("\n");

  if (json_path != NULL) {
    FILE *fp = fopen(json_path, "a");
    if (fp != NULL) {
      print_json_report(fp, reps, 5, overhead);
      fclose(fp);
    }
  }

  return diff_failed ? 2 : 0;
}
