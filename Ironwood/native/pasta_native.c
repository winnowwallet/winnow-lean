/* Pasta field and Vesta arithmetic in C, for the benchmark only (zcash-bench-native): what PastaBench's
   routines cost outside Lean, on flat memory, with the compiler's 128-bit integers. Each is the same algorithm
   as its Lean counterpart, formula for formula, and PastaBench/Native.lean checks it against that counterpart
   before timing it. Nothing here ships, and nothing in the app's build knows this file.

   Field elements cross the boundary as 32 bytes: four words, least significant first, each word least
   significant byte first (the machine's own order on arm64 and x86-64), in Montgomery form unless said. */
#include <lean/lean.h>

void free(void *);

typedef unsigned __int128 u128;
typedef unsigned long long u64;
typedef struct { uint64_t v[4]; } fe;
typedef struct { uint64_t p[4]; uint64_t inv; } field; /* the modulus, and −1/p mod 2⁶⁴ */

static const field FP = {{0x992d30ed00000001ULL, 0x224698fc094cf91bULL, 0, 0x4000000000000000ULL}, 0x992d30ecffffffffULL};
static const field FQ = {{0x8c46eb2100000001ULL, 0x224698fc0994a8ddULL, 0, 0x4000000000000000ULL}, 0x8c46eb20ffffffffULL};
static const fe FP_ONE = {{0x34786d38fffffffdULL, 0x992c350be41914adULL, 0xffffffffffffffffULL, 0x3fffffffffffffffULL}};
static const fe FQ_ONE = {{0x5b2b3e9cfffffffdULL, 0x992c350be3420567ULL, 0xffffffffffffffffULL, 0x3fffffffffffffffULL}};
static const fe FE_ZERO = {{0, 0, 0, 0}};

#define INLINE static inline __attribute__((always_inline))

INLINE fe load(const uint8_t *at) { fe x; __builtin_memcpy(x.v, at, 32); return x; }
INLINE void store(uint8_t *at, fe x) { __builtin_memcpy(at, x.v, 32); }
INLINE int fe_is_zero(fe a) { return (a.v[0] | a.v[1] | a.v[2] | a.v[3]) == 0; }

/* x − p when x ≥ p, else x, for x < 2p. */
INLINE fe fe_canon(const field *f, u64 u0, u64 u1, u64 u2, u64 u3) {
  u64 k = 0;
  u64 v0 = __builtin_subcll(u0, f->p[0], k, &k);
  u64 v1 = __builtin_subcll(u1, f->p[1], k, &k);
  u64 v2 = __builtin_subcll(u2, f->p[2], k, &k);
  u64 v3 = __builtin_subcll(u3, f->p[3], k, &k);
  u64 m = 0 - k; /* all ones when it borrowed: keep u */
  return (fe){{(u0 & m) | (v0 & ~m), (u1 & m) | (v1 & ~m), (u2 & m) | (v2 & ~m), (u3 & m) | (v3 & ~m)}};
}

INLINE fe fe_add(const field *f, fe a, fe b) {
  u64 k = 0;
  u64 s0 = __builtin_addcll(a.v[0], b.v[0], k, &k);
  u64 s1 = __builtin_addcll(a.v[1], b.v[1], k, &k);
  u64 s2 = __builtin_addcll(a.v[2], b.v[2], k, &k);
  u64 s3 = __builtin_addcll(a.v[3], b.v[3], k, &k);
  return fe_canon(f, s0, s1, s2, s3);
}

INLINE fe fe_sub(const field *f, fe a, fe b) {
  u64 k = 0;
  u64 d0 = __builtin_subcll(a.v[0], b.v[0], k, &k);
  u64 d1 = __builtin_subcll(a.v[1], b.v[1], k, &k);
  u64 d2 = __builtin_subcll(a.v[2], b.v[2], k, &k);
  u64 d3 = __builtin_subcll(a.v[3], b.v[3], k, &k);
  u64 m = 0 - k;
  k = 0;
  d0 = __builtin_addcll(d0, f->p[0] & m, k, &k);
  d1 = __builtin_addcll(d1, f->p[1] & m, k, &k);
  d2 = __builtin_addcll(d2, f->p[2] & m, k, &k);
  d3 = __builtin_addcll(d3, f->p[3] & m, k, &k);
  return (fe){{d0, d1, d2, d3}};
}

/* Montgomery multiplication, a row and a reduction at a time: PastaBench.Mont64.mul's rounds. */
INLINE fe fe_mul(const field *f, fe a, fe b) {
  uint64_t t0 = 0, t1 = 0, t2 = 0, t3 = 0;
  for (int i = 0; i < 4; i++) {
    uint64_t ai = a.v[i];
    u128 c = (u128)ai * b.v[0] + t0;
    uint64_t s0 = (uint64_t)c;
    c = (u128)ai * b.v[1] + t1 + (uint64_t)(c >> 64);
    uint64_t s1 = (uint64_t)c;
    c = (u128)ai * b.v[2] + t2 + (uint64_t)(c >> 64);
    uint64_t s2 = (uint64_t)c;
    c = (u128)ai * b.v[3] + t3 + (uint64_t)(c >> 64);
    uint64_t s3 = (uint64_t)c, s4 = (uint64_t)(c >> 64);
    uint64_t m = s0 * f->inv;
    c = (u128)m * f->p[0] + s0;
    c = (u128)m * f->p[1] + s1 + (uint64_t)(c >> 64);
    t0 = (uint64_t)c;
    c = (u128)m * f->p[2] + s2 + (uint64_t)(c >> 64);
    t1 = (uint64_t)c;
    c = (u128)m * f->p[3] + s3 + (uint64_t)(c >> 64);
    t2 = (uint64_t)c;
    t3 = s4 + (uint64_t)(c >> 64);
  }
  return fe_canon(f, t0, t1, t2, t3);
}

/* ---- one multiplication, called from Lean on Lean's own field elements ---- */

INLINE fe fe_of(b_lean_obj_arg o) {
  return (fe){{lean_ctor_get_uint64(o, 0), lean_ctor_get_uint64(o, 8), lean_ctor_get_uint64(o, 16), lean_ctor_get_uint64(o, 24)}};
}

INLINE lean_obj_res fe_to(fe x) {
  lean_object *o = lean_alloc_ctor(0, 0, 32);
  lean_ctor_set_uint64(o, 0, x.v[0]);
  lean_ctor_set_uint64(o, 8, x.v[1]);
  lean_ctor_set_uint64(o, 16, x.v[2]);
  lean_ctor_set_uint64(o, 24, x.v[3]);
  return o;
}

LEAN_EXPORT lean_obj_res pasta_fp_mul_c(b_lean_obj_arg a, b_lean_obj_arg b) { return fe_to(fe_mul(&FP, fe_of(a), fe_of(b))); }
LEAN_EXPORT lean_obj_res pasta_fq_mul_c(b_lean_obj_arg a, b_lean_obj_arg b) { return fe_to(fe_mul(&FQ, fe_of(a), fe_of(b))); }

/* ---- n multiplications in a row with nothing between them: x·yⁿ, its low word ---- */

LEAN_EXPORT uint64_t pasta_fp_mul_loop(b_lean_obj_arg x, b_lean_obj_arg y, uint64_t n) {
  if (lean_sarray_size(x) < 32 || lean_sarray_size(y) < 32) return 0;
  fe a = load(lean_sarray_cptr(x)), b = load(lean_sarray_cptr(y));
  for (uint64_t i = 0; i < n; i++) a = fe_mul(&FP, a, b);
  return a.v[0];
}

LEAN_EXPORT uint64_t pasta_fp_add_loop(b_lean_obj_arg x, b_lean_obj_arg y, uint64_t n) {
  if (lean_sarray_size(x) < 32 || lean_sarray_size(y) < 32) return 0;
  fe a = load(lean_sarray_cptr(x)), b = load(lean_sarray_cptr(y));
  for (uint64_t i = 0; i < n; i++) a = fe_add(&FP, a, b);
  return a.v[0];
}

/* ---- the FFT over Fp: PastaBench.fft ---- */

static size_t bitrev(size_t i, uint32_t bits) {
  size_t r = 0;
  for (uint32_t b = 0; b < bits; b++)
    if ((i >> b) & 1) r |= (size_t)1 << (bits - 1 - b);
  return r;
}

LEAN_EXPORT lean_obj_res pasta_fp_fft(b_lean_obj_arg a, b_lean_obj_arg w, uint32_t logN) {
  size_t n = (size_t)1 << logN;
  if (logN > 24 || lean_sarray_size(a) != n * 32 || lean_sarray_size(w) != 32) return lean_alloc_sarray(1, 0, 0);
  const uint8_t *in = lean_sarray_cptr(a);
  lean_object *res = lean_alloc_sarray(1, n * 32, n * 32);
  uint8_t *out = lean_sarray_cptr(res);
  fe *val = malloc(n * sizeof(fe));
  fe *tw = malloc((n / 2 + 1) * sizeof(fe));
  for (size_t i = 0; i < n; i++) val[bitrev(i, logN)] = load(in + 32 * i);
  fe t = FP_ONE, root = load(lean_sarray_cptr(w));
  for (size_t i = 0; i < n / 2; i++) { tw[i] = t; t = fe_mul(&FP, t, root); }
  for (uint32_t s = 0; s < logN; s++) {
    size_t m = (size_t)1 << s, stride = n >> (s + 1);
    for (size_t k = 0; k < n; k += 2 * m)
      for (size_t j = 0; j < m; j++) {
        fe u = val[k + j];
        fe v = fe_mul(&FP, val[k + j + m], tw[j * stride]);
        val[k + j] = fe_add(&FP, u, v);
        val[k + j + m] = fe_sub(&FP, u, v);
      }
  }
  for (size_t i = 0; i < n; i++) store(out + 32 * i, val[i]);
  free(tw);
  free(val);
  return res;
}

/* ---- Vesta: y² = x³ + 5 over Fq ---- */

typedef struct { fe x, y; } aff;
typedef struct { fe x, y, z; } jac;

#define M(a, b) fe_mul(&FQ, a, b)
#define A(a, b) fe_add(&FQ, a, b)
#define S(a, b) fe_sub(&FQ, a, b)

static jac jac_identity(void) { return (jac){FQ_ONE, FQ_ONE, FE_ZERO}; }

/* dbl-2009-l for a = 0: Jac.double. */
static jac jac_double(jac p) {
  fe a = M(p.x, p.x), b = M(p.y, p.y), c = M(b, b);
  fe xb = A(p.x, b);
  fe d = S(S(M(xb, xb), a), c);
  d = A(d, d);
  fe e = A(A(a, a), a);
  fe f = M(e, e);
  fe x3 = S(f, A(d, d));
  fe c8 = A(c, c);
  c8 = A(c8, c8);
  c8 = A(c8, c8);
  fe y3 = S(M(e, S(d, x3)), c8);
  fe yz = M(p.y, p.z);
  return (jac){x3, y3, A(yz, yz)};
}

/* madd-2007-bl: Jac.addMixed. */
static jac jac_add_mixed(jac p, aff q) {
  if (fe_is_zero(p.z)) return (jac){q.x, q.y, FQ_ONE};
  fe z1z1 = M(p.z, p.z);
  fe u2 = M(q.x, z1z1);
  fe s2 = M(M(q.y, p.z), z1z1);
  fe h = S(u2, p.x);
  fe rr = S(s2, p.y);
  if (fe_is_zero(h)) return fe_is_zero(rr) ? jac_double(p) : jac_identity();
  fe hh = M(h, h);
  fe i = A(hh, hh);
  i = A(i, i);
  fe j = M(h, i);
  fe r = A(rr, rr);
  fe v = M(p.x, i);
  fe x3 = S(S(M(r, r), j), A(v, v));
  fe yj = M(p.y, j);
  fe y3 = S(M(r, S(v, x3)), A(yj, yj));
  fe zh = A(p.z, h);
  fe z3 = S(S(M(zh, zh), z1z1), hh);
  return (jac){x3, y3, z3};
}

/* add-2007-bl: Jac.add'. */
static jac jac_add(jac p, jac q) {
  if (fe_is_zero(p.z)) return q;
  if (fe_is_zero(q.z)) return p;
  fe z1z1 = M(p.z, p.z), z2z2 = M(q.z, q.z);
  fe u1 = M(p.x, z2z2), u2 = M(q.x, z1z1);
  fe s1 = M(M(p.y, q.z), z2z2), s2 = M(M(q.y, p.z), z1z1);
  fe h = S(u2, u1), rr = S(s2, s1);
  if (fe_is_zero(h)) return fe_is_zero(rr) ? jac_double(p) : jac_identity();
  fe h2 = A(h, h);
  fe i = M(h2, h2);
  fe j = M(h, i);
  fe r = A(rr, rr);
  fe v = M(u1, i);
  fe x3 = S(S(M(r, r), j), A(v, v));
  fe sj = M(s1, j);
  fe y3 = S(M(r, S(v, x3)), A(sj, sj));
  fe zz = A(p.z, q.z);
  fe z3 = M(S(S(M(zz, zz), z1z1), z2z2), h);
  return (jac){x3, y3, z3};
}

static lean_obj_res jac_out(jac p) {
  lean_object *res = lean_alloc_sarray(1, 96, 96);
  uint8_t *out = lean_sarray_cptr(res);
  store(out, p.x);
  store(out + 32, p.y);
  store(out + 64, p.z);
  return res;
}

INLINE int bit_of(fe k, int i) { return (int)((k.v[i / 64] >> (i % 64)) & 1); }

/* Double and add from the top bit that is set: Jac.mulNat. `k` is a plain number, not in Montgomery form. */
LEAN_EXPORT lean_obj_res pasta_vesta_mul_var(b_lean_obj_arg k, b_lean_obj_arg p) {
  if (lean_sarray_size(k) != 32 || lean_sarray_size(p) != 64) return lean_alloc_sarray(1, 0, 0);
  fe kk = load(lean_sarray_cptr(k));
  aff q = {load(lean_sarray_cptr(p)), load(lean_sarray_cptr(p) + 32)};
  int top = 0;
  for (int i = 255; i > 0; i--)
    if (bit_of(kk, i)) { top = i; break; }
  jac r = jac_identity();
  for (int i = top; i >= 0; i--) {
    r = jac_double(r);
    if (bit_of(kk, i)) r = jac_add_mixed(r, q);
  }
  return jac_out(r);
}

/* The complete formulas of Renes, Costello and Batina for a = 0: Proj.add' and Proj.double. */
static jac proj_add(jac p, jac q, fe b3) {
  fe xx = M(p.x, q.x), yy = M(p.y, q.y), zz = M(p.z, q.z);
  fe xy = S(M(A(p.x, p.y), A(q.x, q.y)), A(xx, yy));
  fe yz = S(M(A(p.y, p.z), A(q.y, q.z)), A(yy, zz));
  fe xz = S(M(A(p.x, p.z), A(q.x, q.z)), A(xx, zz));
  fe xx3 = A(A(xx, xx), xx);
  fe bzz = M(b3, zz);
  fe plus = A(yy, bzz), minus = S(yy, bzz);
  fe bxz = M(b3, xz);
  return (jac){S(M(xy, minus), M(yz, bxz)), A(M(plus, minus), M(bxz, xx3)), A(M(yz, plus), M(xx3, xy))};
}

static jac proj_double(jac p, fe b3) {
  fe yy = M(p.y, p.y);
  fe bzz = M(b3, M(p.z, p.z));
  fe bzz3 = A(A(bzz, bzz), bzz);
  fe minus = S(yy, bzz3), plus = A(yy, bzz);
  fe xy = M(p.x, p.y);
  fe t = M(yy, bzz);
  fe t8 = A(t, t);
  t8 = A(t8, t8);
  t8 = A(t8, t8);
  fe yz = M(p.y, p.z);
  fe yyyz = M(yy, yz);
  fe z8 = A(yyyz, yyyz);
  z8 = A(z8, z8);
  z8 = A(z8, z8);
  fe x3 = M(xy, minus);
  return (jac){A(x3, x3), A(M(minus, plus), t8), z8};
}

INLINE fe fe_choose(uint64_t m, fe a, fe b) {
  return (fe){{(a.v[0] & m) | (b.v[0] & ~m), (a.v[1] & m) | (b.v[1] & ~m), (a.v[2] & m) | (b.v[2] & ~m), (a.v[3] & m) | (b.v[3] & ~m)}};
}

/* A doubling and an addition for every one of 256 bits, one of the two results kept by a mask: Proj.mulCt.
   Whether the compiler keeps it free of branches on `k` has not been looked at: this is timed, not shipped. */
LEAN_EXPORT lean_obj_res pasta_vesta_ladder(b_lean_obj_arg k, b_lean_obj_arg p, b_lean_obj_arg b3) {
  if (lean_sarray_size(k) != 32 || lean_sarray_size(p) != 64 || lean_sarray_size(b3) != 32) return lean_alloc_sarray(1, 0, 0);
  fe kk = load(lean_sarray_cptr(k)), b = load(lean_sarray_cptr(b3));
  jac q = {load(lean_sarray_cptr(p)), load(lean_sarray_cptr(p) + 32), FQ_ONE};
  jac r = {FE_ZERO, FQ_ONE, FE_ZERO};
  for (int w = 3; w >= 0; w--)
    for (int i = 0; i < 64; i++) {
      r = proj_double(r, b);
      uint64_t m = 0 - ((kk.v[w] >> (63 - i)) & 1);
      jac s = proj_add(r, q, b);
      r = (jac){fe_choose(m, s.x, r.x), fe_choose(m, s.y, r.y), fe_choose(m, s.z, r.z)};
    }
  return jac_out(r);
}

/* The `c` bits of a scalar starting at bit `pos`: PastaBench.digit. */
INLINE unsigned digit(fe s, unsigned pos, unsigned c) {
  unsigned w = pos / 64, off = pos % 64;
  uint64_t lo = w < 4 ? s.v[w] >> off : 0;
  uint64_t hi = (off == 0 || w + 1 >= 4) ? 0 : s.v[w + 1] << (64 - off);
  return (unsigned)((lo | hi) & (((uint64_t)1 << c) - 1));
}

/* Pippenger's bucket method, `c` bits at a time: PastaBench.msm. Scalars are plain numbers. */
LEAN_EXPORT lean_obj_res pasta_vesta_msm(b_lean_obj_arg bases, b_lean_obj_arg scalars, uint32_t c) {
  size_t n = lean_sarray_size(scalars) / 32;
  if (c == 0 || c > 16 || lean_sarray_size(scalars) != n * 32 || lean_sarray_size(bases) != n * 64) return lean_alloc_sarray(1, 0, 0);
  const uint8_t *bp = lean_sarray_cptr(bases), *sp = lean_sarray_cptr(scalars);
  unsigned windows = (255 + c - 1) / c;
  size_t nb = ((size_t)1 << c) - 1;
  jac *buckets = malloc(nb * sizeof(jac));
  jac acc = jac_identity();
  for (unsigned wi = 0; wi < windows; wi++) {
    unsigned w = windows - 1 - wi;
    for (unsigned i = 0; i < c; i++) acc = jac_double(acc);
    for (size_t j = 0; j < nb; j++) buckets[j] = jac_identity();
    for (size_t i = 0; i < n; i++) {
      unsigned d = digit(load(sp + 32 * i), w * c, c);
      if (d != 0) {
        aff q = {load(bp + 64 * i), load(bp + 64 * i + 32)};
        buckets[d - 1] = jac_add_mixed(buckets[d - 1], q);
      }
    }
    jac running = jac_identity(), sum = jac_identity();
    for (size_t j = 0; j < nb; j++) {
      running = jac_add(running, buckets[nb - 1 - j]);
      sum = jac_add(sum, running);
    }
    acc = jac_add(acc, sum);
  }
  free(buckets);
  return jac_out(acc);
}
