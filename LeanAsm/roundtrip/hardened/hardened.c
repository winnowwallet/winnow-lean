// Lean compiler output
// Module: Hardened
// Imports: public import Init public meta import Init public import SecpCt.Field
#include <lean/lean.h>

static inline uint64_t lean_secpct_barrier_u64(uint64_t x) {
    __asm__ __volatile__("" : "+r"(x));
    return x;
}

__attribute__((noinline))
static void lean_secpct_dec_shared(lean_object* o) {
    lean_dec_ref(o);
}

/* libsecp256k1-style explicit zeroize + free for a unique (@* Fe, m_rc == 1) 40B Fe object.
   Uses ISO C `free` (matching Lean's non-mimalloc / libc deallocation path & LTO-visible allocators)
   to test resistance against Clang -O3 Dead Store Elimination. */
void free(void *);

LEAN_EXPORT lean_object* lean_secpct_wipe_fe(lean_object* o) {
    void* payload = (void*)((char*)o + sizeof(lean_object));
    __builtin_memset(payload, 0, 32);
    __asm__ __volatile__("" : : "r"(payload) : "memory");
    free((void*)o);
    return lean_box(0);
}

/* Negative control: plain memset before ISO C free (subject to Clang -O3 Dead Store Elimination) */
LEAN_EXPORT lean_object* lean_secpct_wipe_fe_naive_dse(lean_object* o) {
    void* payload = (void*)((char*)o + sizeof(lean_object));
    __builtin_memset(payload, 0, 32);
    free((void*)o);
    return lean_box(0);
}


#if defined(__clang__)
#pragma clang diagnostic ignored "-Wunused-parameter"
#pragma clang diagnostic ignored "-Wunused-label"
#elif defined(__GNUC__) && !defined(__CLANG__)
#pragma GCC diagnostic ignored "-Wunused-parameter"
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-but-set-variable"
#endif
#ifdef __cplusplus
extern "C" {
#endif
uint64_t lean_uint64_sub(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
uint64_t lean_uint64_lor(uint64_t, uint64_t);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_add(uint64_t, uint64_t);
uint64_t lean_uint64_land(uint64_t, uint64_t);
uint64_t lean_uint64_complement(uint64_t);
uint64_t lean_secpct_barrier_u64(uint64_t);
LEAN_EXPORT lean_object* l_Hardened_ctBarrier___boxed(lean_object*);
LEAN_EXPORT uint64_t l_Hardened_ctMask(uint64_t);
LEAN_EXPORT lean_object* l_Hardened_ctMask___boxed(lean_object*);
LEAN_EXPORT uint64_t l_Hardened_feCtEq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Hardened_feCtEq___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Hardened_feAddHardened(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Hardened_feAddHardened___boxed(lean_object*, lean_object*);
lean_object* lean_secpct_wipe_fe(lean_object*);
LEAN_EXPORT lean_object* l_Hardened_feWipe___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Hardened_ctBarrier___boxed(lean_object* v_x_2_){
_start:
{
uint64_t v_x_boxed_3_; uint64_t v_res_4_; lean_object* v_r_5_; 
v_x_boxed_3_ = lean_unbox_uint64(v_x_2_);
lean_dec_ref(v_x_2_);
v_res_4_ = lean_secpct_barrier_u64(v_x_boxed_3_);
v_r_5_ = lean_box_uint64(v_res_4_);
return v_r_5_;
}
}
LEAN_EXPORT uint64_t l_Hardened_ctMask(uint64_t v_bit_6_){
_start:
{
uint64_t v___x_7_; uint64_t v___x_8_; uint64_t v___x_9_; 
v___x_7_ = 0ULL;
v___x_8_ = lean_secpct_barrier_u64(v_bit_6_);
v___x_9_ = lean_uint64_sub(v___x_7_, v___x_8_);
return v___x_9_;
}
}
LEAN_EXPORT lean_object* l_Hardened_ctMask___boxed(lean_object* v_bit_10_){
_start:
{
uint64_t v_bit_boxed_11_; uint64_t v_res_12_; lean_object* v_r_13_; 
v_bit_boxed_11_ = lean_unbox_uint64(v_bit_10_);
lean_dec_ref(v_bit_10_);
v_res_12_ = l_Hardened_ctMask(v_bit_boxed_11_);
v_r_13_ = lean_box_uint64(v_res_12_);
return v_r_13_;
}
}
__attribute__((zero_call_used_regs("used"))) LEAN_EXPORT uint64_t l_Hardened_feCtEq(lean_object* v_a_14_, lean_object* v_b_15_){
_start:
{
uint64_t v_a0_16_; uint64_t v_a1_17_; uint64_t v_a2_18_; uint64_t v_a3_19_; uint64_t v_a0_20_; uint64_t v_a1_21_; uint64_t v_a2_22_; uint64_t v_a3_23_; uint64_t v___x_24_; uint64_t v___x_25_; uint64_t v___x_26_; uint64_t v___x_27_; uint64_t v___x_28_; uint64_t v___x_29_; uint64_t v_d_30_; uint64_t v___x_31_; uint64_t v___x_32_; uint64_t v___x_33_; uint64_t v___x_34_; uint64_t v___x_35_; uint64_t v___x_36_; uint64_t v___x_37_; uint64_t v___x_38_; 
v_a0_16_ = lean_ctor_get_uint64(v_a_14_, 0);
v_a1_17_ = lean_ctor_get_uint64(v_a_14_, 8);
v_a2_18_ = lean_ctor_get_uint64(v_a_14_, 16);
v_a3_19_ = lean_ctor_get_uint64(v_a_14_, 24);
v_a0_20_ = lean_ctor_get_uint64(v_b_15_, 0);
v_a1_21_ = lean_ctor_get_uint64(v_b_15_, 8);
v_a2_22_ = lean_ctor_get_uint64(v_b_15_, 16);
v_a3_23_ = lean_ctor_get_uint64(v_b_15_, 24);
v___x_24_ = lean_uint64_xor(v_a0_16_, v_a0_20_);
v___x_25_ = lean_uint64_xor(v_a1_17_, v_a1_21_);
v___x_26_ = lean_uint64_lor(v___x_24_, v___x_25_);
v___x_27_ = lean_uint64_xor(v_a2_18_, v_a2_22_);
v___x_28_ = lean_uint64_lor(v___x_26_, v___x_27_);
v___x_29_ = lean_uint64_xor(v_a3_19_, v_a3_23_);
v_d_30_ = lean_uint64_lor(v___x_28_, v___x_29_);
v___x_31_ = lean_secpct_barrier_u64(v_d_30_);
v___x_32_ = 0ULL;
v___x_33_ = lean_uint64_sub(v___x_32_, v___x_31_);
v___x_34_ = lean_uint64_lor(v___x_31_, v___x_33_);
v___x_35_ = 63ULL;
v___x_36_ = lean_uint64_shift_right(v___x_34_, v___x_35_);
v___x_37_ = 1ULL;
v___x_38_ = lean_uint64_xor(v___x_36_, v___x_37_);
return v___x_38_;
}
}
LEAN_EXPORT lean_object* l_Hardened_feCtEq___boxed(lean_object* v_a_39_, lean_object* v_b_40_){
_start:
{
uint64_t v_res_41_; lean_object* v_r_42_; 
v_res_41_ = l_Hardened_feCtEq(v_a_39_, v_b_40_);
lean_dec_ref(v_b_40_);
lean_dec_ref(v_a_39_);
v_r_42_ = lean_box_uint64(v_res_41_);
return v_r_42_;
}
}
__attribute__((zero_call_used_regs("used")))
LEAN_EXPORT lean_object* l_Hardened_feAddHardened(lean_object* v_a_43_, lean_object* v_b_44_){
_start:
{
lean_object* v_out;
uint8_t v_excl = lean_is_exclusive(v_b_44_);
if (v_excl) {
  v_out = v_b_44_;
} else {
  v_out = lean_alloc_ctor(0, 0, 32);
}
uint64_t v_a0_45_; uint64_t v_a1_46_; uint64_t v_a2_47_; uint64_t v_a3_48_; uint64_t v_a0_49_; uint64_t v_a1_50_; uint64_t v_a2_51_; uint64_t v_a3_52_;
v_a0_45_ = lean_ctor_get_uint64(v_a_43_, 0);
v_a1_46_ = lean_ctor_get_uint64(v_a_43_, 8);
v_a2_47_ = lean_ctor_get_uint64(v_a_43_, 16);
v_a3_48_ = lean_ctor_get_uint64(v_a_43_, 24);
v_a0_49_ = lean_ctor_get_uint64(v_b_44_, 0);
v_a1_50_ = lean_ctor_get_uint64(v_b_44_, 8);
v_a2_51_ = lean_ctor_get_uint64(v_b_44_, 16);
v_a3_52_ = lean_ctor_get_uint64(v_b_44_, 24);
uint64_t v_s_56_; uint64_t v___x_57_; uint64_t v___x_58_; uint64_t v___x_59_; uint64_t v___x_60_; uint64_t v___x_61_; uint64_t v___x_62_; uint64_t v___x_63_; uint64_t v___x_64_; uint64_t v_s_65_; uint64_t v___x_66_; uint64_t v___x_67_; uint64_t v___x_68_; uint64_t v___x_69_; uint64_t v___x_70_; uint64_t v___x_71_; uint64_t v___x_72_; uint64_t v_s_73_; uint64_t v___x_74_; uint64_t v___x_75_; uint64_t v___x_76_; uint64_t v___x_77_; uint64_t v___x_78_; uint64_t v___x_79_; uint64_t v___x_80_; uint64_t v_s_81_; uint64_t v___x_82_; uint64_t v___x_83_; uint64_t v___x_84_; uint64_t v___x_85_; uint64_t v___x_86_; uint64_t v___x_87_; uint64_t v___x_88_; uint64_t v___x_89_; uint64_t v___x_90_; uint64_t v___x_91_; uint64_t v___x_92_; uint64_t v_s_93_; uint64_t v___x_94_; uint64_t v___x_95_; uint64_t v___x_96_; uint64_t v___x_97_; uint64_t v___x_98_; uint64_t v___x_99_; uint64_t v_s_100_; uint64_t v___x_101_; uint64_t v___x_102_; uint64_t v___x_103_; uint64_t v_s_104_; uint64_t v___x_105_; uint64_t v___x_106_; uint64_t v___x_107_; uint64_t v_s_108_; uint64_t v_s_109_; uint64_t v___x_110_; uint64_t v___x_111_; uint64_t v___x_112_; uint64_t v___x_113_; uint64_t v___x_114_; uint64_t v___x_115_; uint64_t v_s_116_; uint64_t v___x_117_; uint64_t v___x_118_; uint64_t v___x_119_; uint64_t v_s_120_; uint64_t v___x_121_; uint64_t v___x_122_; uint64_t v___x_123_; uint64_t v_s_124_; uint64_t v___x_125_; uint64_t v___x_126_; uint64_t v___x_127_; uint64_t v___x_128_; uint64_t v_m_129_; uint64_t v___x_130_; uint64_t v___x_131_; uint64_t v___x_132_; uint64_t v___x_133_; uint64_t v___x_134_; uint64_t v___x_135_; uint64_t v___x_136_; uint64_t v___x_137_; uint64_t v___x_138_; uint64_t v___x_139_; uint64_t v___x_140_; uint64_t v___x_141_; uint64_t v___x_142_; v_s_56_ = lean_uint64_add(v_a0_45_, v_a0_49_);
v___x_57_ = lean_uint64_land(v_a0_45_, v_a0_49_);
v___x_58_ = lean_uint64_lor(v_a0_45_, v_a0_49_);
v___x_59_ = lean_uint64_complement(v_s_56_);
v___x_60_ = lean_uint64_land(v___x_58_, v___x_59_);
v___x_61_ = lean_uint64_lor(v___x_57_, v___x_60_);
v___x_62_ = 63ULL;
v___x_63_ = lean_uint64_shift_right(v___x_61_, v___x_62_);
v___x_64_ = lean_uint64_add(v_a1_46_, v_a1_50_);
v_s_65_ = lean_uint64_add(v___x_64_, v___x_63_);
v___x_66_ = lean_uint64_land(v_a1_46_, v_a1_50_);
v___x_67_ = lean_uint64_lor(v_a1_46_, v_a1_50_);
v___x_68_ = lean_uint64_complement(v_s_65_);
v___x_69_ = lean_uint64_land(v___x_67_, v___x_68_);
v___x_70_ = lean_uint64_lor(v___x_66_, v___x_69_);
v___x_71_ = lean_uint64_shift_right(v___x_70_, v___x_62_);
v___x_72_ = lean_uint64_add(v_a2_47_, v_a2_51_);
v_s_73_ = lean_uint64_add(v___x_72_, v___x_71_);
v___x_74_ = lean_uint64_land(v_a2_47_, v_a2_51_);
v___x_75_ = lean_uint64_lor(v_a2_47_, v_a2_51_);
v___x_76_ = lean_uint64_complement(v_s_73_);
v___x_77_ = lean_uint64_land(v___x_75_, v___x_76_);
v___x_78_ = lean_uint64_lor(v___x_74_, v___x_77_);
v___x_79_ = lean_uint64_shift_right(v___x_78_, v___x_62_);
v___x_80_ = lean_uint64_add(v_a3_48_, v_a3_52_);
v_s_81_ = lean_uint64_add(v___x_80_, v___x_79_);
v___x_82_ = lean_uint64_land(v_a3_48_, v_a3_52_);
v___x_83_ = lean_uint64_lor(v_a3_48_, v_a3_52_);
v___x_84_ = lean_uint64_complement(v_s_81_);
v___x_85_ = lean_uint64_land(v___x_83_, v___x_84_);
v___x_86_ = lean_uint64_lor(v___x_82_, v___x_85_);
v___x_87_ = lean_uint64_shift_right(v___x_86_, v___x_62_);
v___x_88_ = 4294968273ULL;
v___x_89_ = 0ULL;
v___x_90_ = lean_secpct_barrier_u64(v___x_87_);
v___x_91_ = lean_uint64_sub(v___x_89_, v___x_90_);
v___x_92_ = lean_uint64_land(v___x_88_, v___x_91_);
v_s_93_ = lean_uint64_add(v_s_56_, v___x_92_);
v___x_94_ = lean_uint64_land(v_s_56_, v___x_92_);
v___x_95_ = lean_uint64_lor(v_s_56_, v___x_92_);
v___x_96_ = lean_uint64_complement(v_s_93_);
v___x_97_ = lean_uint64_land(v___x_95_, v___x_96_);
v___x_98_ = lean_uint64_lor(v___x_94_, v___x_97_);
v___x_99_ = lean_uint64_shift_right(v___x_98_, v___x_62_);
v_s_100_ = lean_uint64_add(v_s_65_, v___x_99_);
v___x_101_ = lean_uint64_complement(v_s_100_);
v___x_102_ = lean_uint64_land(v_s_65_, v___x_101_);
v___x_103_ = lean_uint64_shift_right(v___x_102_, v___x_62_);
v_s_104_ = lean_uint64_add(v_s_73_, v___x_103_);
v___x_105_ = lean_uint64_complement(v_s_104_);
v___x_106_ = lean_uint64_land(v_s_73_, v___x_105_);
v___x_107_ = lean_uint64_shift_right(v___x_106_, v___x_62_);
v_s_108_ = lean_uint64_add(v_s_81_, v___x_107_);
v_s_109_ = lean_uint64_add(v_s_93_, v___x_88_);
v___x_110_ = lean_uint64_land(v_s_93_, v___x_88_);
v___x_111_ = lean_uint64_lor(v_s_93_, v___x_88_);
v___x_112_ = lean_uint64_complement(v_s_109_);
v___x_113_ = lean_uint64_land(v___x_111_, v___x_112_);
v___x_114_ = lean_uint64_lor(v___x_110_, v___x_113_);
v___x_115_ = lean_uint64_shift_right(v___x_114_, v___x_62_);
v_s_116_ = lean_uint64_add(v_s_100_, v___x_115_);
v___x_117_ = lean_uint64_complement(v_s_116_);
v___x_118_ = lean_uint64_land(v_s_100_, v___x_117_);
v___x_119_ = lean_uint64_shift_right(v___x_118_, v___x_62_);
v_s_120_ = lean_uint64_add(v_s_104_, v___x_119_);
v___x_121_ = lean_uint64_complement(v_s_120_);
v___x_122_ = lean_uint64_land(v_s_104_, v___x_121_);
v___x_123_ = lean_uint64_shift_right(v___x_122_, v___x_62_);
v_s_124_ = lean_uint64_add(v_s_108_, v___x_123_);
v___x_125_ = lean_uint64_complement(v_s_124_);
v___x_126_ = lean_uint64_land(v_s_108_, v___x_125_);
v___x_127_ = lean_uint64_shift_right(v___x_126_, v___x_62_);
v___x_128_ = lean_secpct_barrier_u64(v___x_127_);
v_m_129_ = lean_uint64_sub(v___x_89_, v___x_128_);
v___x_130_ = lean_uint64_land(v_s_109_, v_m_129_);
v___x_131_ = lean_uint64_complement(v_m_129_);
v___x_132_ = lean_uint64_land(v_s_93_, v___x_131_);
v___x_133_ = lean_uint64_lor(v___x_130_, v___x_132_);
v___x_134_ = lean_uint64_land(v_s_116_, v_m_129_);
v___x_135_ = lean_uint64_land(v_s_100_, v___x_131_);
v___x_136_ = lean_uint64_lor(v___x_134_, v___x_135_);
v___x_137_ = lean_uint64_land(v_s_120_, v_m_129_);
v___x_138_ = lean_uint64_land(v_s_104_, v___x_131_);
v___x_139_ = lean_uint64_lor(v___x_137_, v___x_138_);
v___x_140_ = lean_uint64_land(v_s_124_, v_m_129_);
v___x_141_ = lean_uint64_land(v_s_108_, v___x_131_);
v___x_142_ = lean_uint64_lor(v___x_140_, v___x_141_);

lean_ctor_set_uint64(v_out, 0, v___x_133_);
lean_ctor_set_uint64(v_out, 8, v___x_136_);
lean_ctor_set_uint64(v_out, 16, v___x_139_);
lean_ctor_set_uint64(v_out, 24, v___x_142_);
if (!v_excl) {
  lean_secpct_dec_shared(v_b_44_);
}
return v_out;
}
}
LEAN_EXPORT lean_object* l_Hardened_feAddHardened___boxed(lean_object* v_a_147_, lean_object* v_b_148_){
_start:
{
lean_object* v_res_149_; 
v_res_149_ = l_Hardened_feAddHardened(v_a_147_, v_b_148_);
lean_dec_ref(v_a_147_);
return v_res_149_;
}
}
LEAN_EXPORT lean_object* l_Hardened_feWipe___boxed(lean_object* v___x_151_){
_start:
{
lean_object* v_res_152_; 
v_res_152_ = lean_secpct_wipe_fe(v___x_151_);
return v_res_152_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_siloasm_SecpCt_Field(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Hardened(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
lean_initialize_runtime_module();
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_siloasm_SecpCt_Field(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
