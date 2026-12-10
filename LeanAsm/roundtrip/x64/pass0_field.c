// Lean compiler output
// Module: SecpCt.Field
// Imports: public import Init public meta import Init public import SecpCt.Word
#include <lean/lean.h>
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
uint64_t lean_uint64_complement(uint64_t);
uint64_t lean_uint64_land(uint64_t, uint64_t);
uint64_t lean_uint64_lor(uint64_t, uint64_t);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint64_t lean_uint64_mul(uint64_t, uint64_t);
uint64_t lean_uint64_add(uint64_t, uint64_t);
uint64_t lean_uint64_shift_left(uint64_t, uint64_t);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint64_t lean_uint64_of_nat(lean_object*);
uint8_t lean_uint64_dec_eq(uint64_t, uint64_t);
lean_object* lean_mk_empty_byte_array(lean_object*);
uint8_t lean_uint64_to_uint8(uint64_t);
lean_object* lean_byte_array_push(lean_object*, uint8_t);
lean_object* lean_byte_array_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint64_t lean_uint8_to_uint64(uint8_t);
lean_object* l_outOfBounds___redArg(lean_object*);
uint8_t lean_byte_array_fget(lean_object*, lean_object*);
static const lean_ctor_object l_SecpCt_instInhabitedFe_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 32, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_SecpCt_instInhabitedFe_default___closed__0 = (const lean_object*)&l_SecpCt_instInhabitedFe_default___closed__0_value;
LEAN_EXPORT const lean_object* l_SecpCt_instInhabitedFe_default = (const lean_object*)&l_SecpCt_instInhabitedFe_default___closed__0_value;
LEAN_EXPORT const lean_object* l_SecpCt_instInhabitedFe = (const lean_object*)&l_SecpCt_instInhabitedFe_default___closed__0_value;
LEAN_EXPORT uint64_t l_SecpCt_Fe_c;
LEAN_EXPORT const lean_object* l_SecpCt_Fe_zero = (const lean_object*)&l_SecpCt_instInhabitedFe_default___closed__0_value;
static const lean_ctor_object l_SecpCt_Fe_one___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 32, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_SecpCt_Fe_one___closed__0 = (const lean_object*)&l_SecpCt_Fe_one___closed__0_value;
LEAN_EXPORT const lean_object* l_SecpCt_Fe_one = (const lean_object*)&l_SecpCt_Fe_one___closed__0_value;
LEAN_EXPORT lean_object* l_SecpCt_Fe_ofWord(uint64_t);
LEAN_EXPORT lean_object* l_SecpCt_Fe_ofWord___boxed(lean_object*);
LEAN_EXPORT lean_object* l_SecpCt_Fe_canon(uint64_t, uint64_t, uint64_t, uint64_t);
LEAN_EXPORT lean_object* l_SecpCt_Fe_canon___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_SecpCt_Fe_reduce(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
LEAN_EXPORT lean_object* l_SecpCt_Fe_reduce___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_SecpCt_Fe_mul(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_SecpCt_Fe_mul___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_SecpCt_Fe_sqr(lean_object*);
LEAN_EXPORT lean_object* l_SecpCt_Fe_add(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_SecpCt_Fe_add___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_SecpCt_Fe_sub(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_SecpCt_Fe_sub___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_SecpCt_Fe_neg(lean_object*);
LEAN_EXPORT uint64_t l_SecpCt_Fe_isZero(lean_object*);
LEAN_EXPORT lean_object* l_SecpCt_Fe_isZero___boxed(lean_object*);
LEAN_EXPORT uint64_t l_SecpCt_Fe_isOdd(lean_object*);
LEAN_EXPORT lean_object* l_SecpCt_Fe_isOdd___boxed(lean_object*);
LEAN_EXPORT lean_object* l_SecpCt_Fe_choose(uint64_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_SecpCt_Fe_choose___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00SecpCt_Fe_power_spec__0___redArg(uint64_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00SecpCt_Fe_power_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_List_forIn_x27_loop___at___00SecpCt_Fe_power_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(64) << 1) | 1)),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_List_forIn_x27_loop___at___00SecpCt_Fe_power_spec__1___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00SecpCt_Fe_power_spec__1___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00SecpCt_Fe_power_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00SecpCt_Fe_power_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_SecpCt_Fe_power(lean_object*, uint64_t, uint64_t, uint64_t, uint64_t);
LEAN_EXPORT lean_object* l_SecpCt_Fe_power___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00SecpCt_Fe_power_spec__0(uint64_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00SecpCt_Fe_power_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00SecpCt_Fe_power_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00SecpCt_Fe_power_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_SecpCt_Fe_inv(lean_object*);
LEAN_EXPORT uint8_t l_SecpCt_Fe_ofBytes___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_SecpCt_Fe_ofBytes___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_SecpCt_Fe_ofBytes(lean_object*);
LEAN_EXPORT lean_object* l_SecpCt_Fe_ofBytes___boxed(lean_object*);
LEAN_EXPORT uint8_t l_SecpCt_Fe_same(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_SecpCt_Fe_same___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_SecpCt_Fe_ofBytes_x3f(lean_object*);
LEAN_EXPORT lean_object* l_SecpCt_Fe_ofBytes_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l_SecpCt_Fe_sqrt_x3f(lean_object*);
static lean_once_cell_t l_SecpCt_Fe_bytes___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_SecpCt_Fe_bytes___closed__0;
LEAN_EXPORT lean_object* l_SecpCt_Fe_bytes(lean_object*);
LEAN_EXPORT lean_object* l_SecpCt_Fe_bytes___boxed(lean_object*);
static uint64_t _init_l_SecpCt_Fe_c(void){
_start:
{
uint64_t v___x_5_; 
v___x_5_ = 4294968273ULL;
return v___x_5_;
}
}
LEAN_EXPORT lean_object* l_SecpCt_Fe_ofWord(uint64_t v_w_11_){
_start:
{
uint64_t v___x_12_; lean_object* v___x_13_; 
v___x_12_ = 0ULL;
v___x_13_ = lean_alloc_ctor(0, 0, 32);
lean_ctor_set_uint64(v___x_13_, 0, v_w_11_);
lean_ctor_set_uint64(v___x_13_, 8, v___x_12_);
lean_ctor_set_uint64(v___x_13_, 16, v___x_12_);
lean_ctor_set_uint64(v___x_13_, 24, v___x_12_);
return v___x_13_;
}
}
LEAN_EXPORT lean_object* l_SecpCt_Fe_ofWord___boxed(lean_object* v_w_14_){
_start:
{
uint64_t v_w_boxed_15_; lean_object* v_res_16_; 
v_w_boxed_15_ = lean_unbox_uint64(v_w_14_);
lean_dec_ref(v_w_14_);
v_res_16_ = l_SecpCt_Fe_ofWord(v_w_boxed_15_);
return v_res_16_;
}
}
LEAN_EXPORT lean_object* l_SecpCt_Fe_canon(uint64_t v_u0_17_, uint64_t v_u1_18_, uint64_t v_u2_19_, uint64_t v_u3_20_){
_start:
{
uint64_t v___x_21_; uint64_t v_s_22_; uint64_t v___x_23_; uint64_t v___x_24_; uint64_t v___x_25_; uint64_t v___x_26_; uint64_t v___x_27_; uint64_t v___x_28_; uint64_t v___x_29_; uint64_t v_s_30_; uint64_t v___x_31_; uint64_t v___x_32_; uint64_t v___x_33_; uint64_t v_s_34_; uint64_t v___x_35_; uint64_t v___x_36_; uint64_t v___x_37_; uint64_t v_s_38_; uint64_t v___x_39_; uint64_t v___x_40_; uint64_t v___x_41_; uint64_t v___x_42_; uint64_t v_m_43_; uint64_t v___x_44_; uint64_t v___x_45_; uint64_t v___x_46_; uint64_t v___x_47_; uint64_t v___x_48_; uint64_t v___x_49_; uint64_t v___x_50_; uint64_t v___x_51_; uint64_t v___x_52_; uint64_t v___x_53_; uint64_t v___x_54_; uint64_t v___x_55_; uint64_t v___x_56_; lean_object* v___x_57_; 
v___x_21_ = 4294968273ULL;
v_s_22_ = lean_uint64_add(v_u0_17_, v___x_21_);
v___x_23_ = lean_uint64_land(v_u0_17_, v___x_21_);
v___x_24_ = lean_uint64_lor(v_u0_17_, v___x_21_);
v___x_25_ = lean_uint64_complement(v_s_22_);
v___x_26_ = lean_uint64_land(v___x_24_, v___x_25_);
v___x_27_ = lean_uint64_lor(v___x_23_, v___x_26_);
v___x_28_ = 63ULL;
v___x_29_ = lean_uint64_shift_right(v___x_27_, v___x_28_);
v_s_30_ = lean_uint64_add(v_u1_18_, v___x_29_);
v___x_31_ = lean_uint64_complement(v_s_30_);
v___x_32_ = lean_uint64_land(v_u1_18_, v___x_31_);
v___x_33_ = lean_uint64_shift_right(v___x_32_, v___x_28_);
v_s_34_ = lean_uint64_add(v_u2_19_, v___x_33_);
v___x_35_ = lean_uint64_complement(v_s_34_);
v___x_36_ = lean_uint64_land(v_u2_19_, v___x_35_);
v___x_37_ = lean_uint64_shift_right(v___x_36_, v___x_28_);
v_s_38_ = lean_uint64_add(v_u3_20_, v___x_37_);
v___x_39_ = lean_uint64_complement(v_s_38_);
v___x_40_ = lean_uint64_land(v_u3_20_, v___x_39_);
v___x_41_ = lean_uint64_shift_right(v___x_40_, v___x_28_);
v___x_42_ = 0ULL;
v_m_43_ = lean_uint64_sub(v___x_42_, v___x_41_);
v___x_44_ = lean_uint64_land(v_s_22_, v_m_43_);
v___x_45_ = lean_uint64_complement(v_m_43_);
v___x_46_ = lean_uint64_land(v_u0_17_, v___x_45_);
v___x_47_ = lean_uint64_lor(v___x_44_, v___x_46_);
v___x_48_ = lean_uint64_land(v_s_30_, v_m_43_);
v___x_49_ = lean_uint64_land(v_u1_18_, v___x_45_);
v___x_50_ = lean_uint64_lor(v___x_48_, v___x_49_);
v___x_51_ = lean_uint64_land(v_s_34_, v_m_43_);
v___x_52_ = lean_uint64_land(v_u2_19_, v___x_45_);
v___x_53_ = lean_uint64_lor(v___x_51_, v___x_52_);
v___x_54_ = lean_uint64_land(v_s_38_, v_m_43_);
v___x_55_ = lean_uint64_land(v_u3_20_, v___x_45_);
v___x_56_ = lean_uint64_lor(v___x_54_, v___x_55_);
v___x_57_ = lean_alloc_ctor(0, 0, 32);
lean_ctor_set_uint64(v___x_57_, 0, v___x_47_);
lean_ctor_set_uint64(v___x_57_, 8, v___x_50_);
lean_ctor_set_uint64(v___x_57_, 16, v___x_53_);
lean_ctor_set_uint64(v___x_57_, 24, v___x_56_);
return v___x_57_;
}
}
LEAN_EXPORT lean_object* l_SecpCt_Fe_canon___boxed(lean_object* v_u0_58_, lean_object* v_u1_59_, lean_object* v_u2_60_, lean_object* v_u3_61_){
_start:
{
uint64_t v_u0_boxed_62_; uint64_t v_u1_boxed_63_; uint64_t v_u2_boxed_64_; uint64_t v_u3_boxed_65_; lean_object* v_res_66_; 
v_u0_boxed_62_ = lean_unbox_uint64(v_u0_58_);
lean_dec_ref(v_u0_58_);
v_u1_boxed_63_ = lean_unbox_uint64(v_u1_59_);
lean_dec_ref(v_u1_59_);
v_u2_boxed_64_ = lean_unbox_uint64(v_u2_60_);
lean_dec_ref(v_u2_60_);
v_u3_boxed_65_ = lean_unbox_uint64(v_u3_61_);
lean_dec_ref(v_u3_61_);
v_res_66_ = l_SecpCt_Fe_canon(v_u0_boxed_62_, v_u1_boxed_63_, v_u2_boxed_64_, v_u3_boxed_65_);
return v_res_66_;
}
}
LEAN_EXPORT lean_object* l_SecpCt_Fe_reduce(uint64_t v_t0_67_, uint64_t v_t1_68_, uint64_t v_t2_69_, uint64_t v_t3_70_, uint64_t v_t4_71_, uint64_t v_t5_72_, uint64_t v_t6_73_, uint64_t v_t7_74_){
_start:
{
uint64_t v___x_75_; uint64_t v_a0_76_; uint64_t v___x_77_; uint64_t v_a1_78_; uint64_t v_b0_79_; uint64_t v_p00_80_; uint64_t v_p10_81_; uint64_t v___x_82_; uint64_t v___x_83_; uint64_t v___x_84_; uint64_t v___x_85_; uint64_t v_mid_86_; uint64_t v___x_87_; uint64_t v___x_88_; uint64_t v___x_89_; uint64_t v___x_90_; uint64_t v___x_91_; uint64_t v___x_92_; uint64_t v___x_93_; uint64_t v___x_94_; uint64_t v___x_95_; uint64_t v_s_96_; uint64_t v___x_97_; uint64_t v___x_98_; uint64_t v___x_99_; uint64_t v___x_100_; uint64_t v___x_101_; uint64_t v___x_102_; uint64_t v___x_103_; uint64_t v___x_104_; uint64_t v___x_105_; uint64_t v___x_106_; uint64_t v___x_107_; uint64_t v_a0_108_; uint64_t v_a1_109_; uint64_t v_p00_110_; uint64_t v_p10_111_; uint64_t v___x_112_; uint64_t v___x_113_; uint64_t v___x_114_; uint64_t v___x_115_; uint64_t v_mid_116_; uint64_t v___x_117_; uint64_t v___x_118_; uint64_t v___x_119_; uint64_t v___x_120_; uint64_t v___x_121_; uint64_t v___x_122_; uint64_t v___x_123_; uint64_t v___x_124_; uint64_t v___x_125_; uint64_t v_s_126_; uint64_t v___x_127_; uint64_t v___x_128_; uint64_t v___x_129_; uint64_t v___x_130_; uint64_t v___x_131_; uint64_t v___x_132_; uint64_t v_s_133_; uint64_t v___x_134_; uint64_t v___x_135_; uint64_t v___x_136_; uint64_t v___x_137_; uint64_t v___x_138_; uint64_t v___x_139_; uint64_t v___x_140_; uint64_t v___x_141_; uint64_t v_a0_142_; uint64_t v_a1_143_; uint64_t v_p00_144_; uint64_t v_p10_145_; uint64_t v___x_146_; uint64_t v___x_147_; uint64_t v___x_148_; uint64_t v___x_149_; uint64_t v_mid_150_; uint64_t v___x_151_; uint64_t v___x_152_; uint64_t v___x_153_; uint64_t v___x_154_; uint64_t v___x_155_; uint64_t v___x_156_; uint64_t v___x_157_; uint64_t v___x_158_; uint64_t v___x_159_; uint64_t v_s_160_; uint64_t v___x_161_; uint64_t v___x_162_; uint64_t v___x_163_; uint64_t v___x_164_; uint64_t v___x_165_; uint64_t v___x_166_; uint64_t v_s_167_; uint64_t v___x_168_; uint64_t v___x_169_; uint64_t v___x_170_; uint64_t v___x_171_; uint64_t v___x_172_; uint64_t v___x_173_; uint64_t v___x_174_; uint64_t v___x_175_; uint64_t v_a0_176_; uint64_t v_a1_177_; uint64_t v_p00_178_; uint64_t v_p10_179_; uint64_t v___x_180_; uint64_t v___x_181_; uint64_t v___x_182_; uint64_t v___x_183_; uint64_t v_mid_184_; uint64_t v___x_185_; uint64_t v___x_186_; uint64_t v___x_187_; uint64_t v___x_188_; uint64_t v___x_189_; uint64_t v___x_190_; uint64_t v___x_191_; uint64_t v___x_192_; uint64_t v___x_193_; uint64_t v_s_194_; uint64_t v___x_195_; uint64_t v___x_196_; uint64_t v___x_197_; uint64_t v___x_198_; uint64_t v___x_199_; uint64_t v___x_200_; uint64_t v_s_201_; uint64_t v___x_202_; uint64_t v___x_203_; uint64_t v___x_204_; uint64_t v___x_205_; uint64_t v___x_206_; uint64_t v___x_207_; uint64_t v___x_208_; uint64_t v___x_209_; uint64_t v_a0_210_; uint64_t v_a1_211_; uint64_t v_p00_212_; uint64_t v_p10_213_; uint64_t v___x_214_; uint64_t v___x_215_; uint64_t v___x_216_; uint64_t v___x_217_; uint64_t v_mid_218_; uint64_t v___x_219_; uint64_t v___x_220_; uint64_t v___x_221_; uint64_t v___x_222_; uint64_t v___x_223_; uint64_t v___x_224_; uint64_t v___x_225_; uint64_t v___x_226_; uint64_t v___x_227_; uint64_t v_s_228_; uint64_t v___x_229_; uint64_t v___x_230_; uint64_t v___x_231_; uint64_t v___x_232_; uint64_t v___x_233_; uint64_t v___x_234_; uint64_t v___x_235_; uint64_t v_s_236_; uint64_t v___x_237_; uint64_t v___x_238_; uint64_t v___x_239_; uint64_t v___x_240_; uint64_t v___x_241_; uint64_t v___x_242_; uint64_t v_s_243_; uint64_t v___x_244_; uint64_t v___x_245_; uint64_t v___x_246_; uint64_t v_s_247_; uint64_t v___x_248_; uint64_t v___x_249_; uint64_t v___x_250_; uint64_t v___x_251_; uint64_t v___x_252_; uint64_t v___x_253_; uint64_t v___x_254_; uint64_t v_s_255_; uint64_t v___x_256_; uint64_t v___x_257_; uint64_t v___x_258_; uint64_t v___x_259_; uint64_t v___x_260_; uint64_t v___x_261_; uint64_t v_s_262_; uint64_t v___x_263_; uint64_t v___x_264_; uint64_t v___x_265_; uint64_t v_s_266_; uint64_t v___x_267_; uint64_t v___x_268_; uint64_t v___x_269_; uint64_t v_s_270_; uint64_t v_s_271_; uint64_t v___x_272_; uint64_t v___x_273_; uint64_t v___x_274_; uint64_t v___x_275_; uint64_t v___x_276_; uint64_t v___x_277_; uint64_t v_s_278_; uint64_t v___x_279_; uint64_t v___x_280_; uint64_t v___x_281_; uint64_t v_s_282_; uint64_t v___x_283_; uint64_t v___x_284_; uint64_t v___x_285_; uint64_t v_s_286_; uint64_t v___x_287_; uint64_t v___x_288_; uint64_t v___x_289_; uint64_t v_m_290_; uint64_t v___x_291_; uint64_t v___x_292_; uint64_t v___x_293_; uint64_t v___x_294_; uint64_t v___x_295_; uint64_t v___x_296_; uint64_t v___x_297_; uint64_t v___x_298_; uint64_t v___x_299_; uint64_t v___x_300_; uint64_t v___x_301_; uint64_t v___x_302_; uint64_t v___x_303_; lean_object* v___x_304_; 
v___x_75_ = 4294967295ULL;
v_a0_76_ = lean_uint64_land(v_t4_71_, v___x_75_);
v___x_77_ = 32ULL;
v_a1_78_ = lean_uint64_shift_right(v_t4_71_, v___x_77_);
v_b0_79_ = 977ULL;
v_p00_80_ = lean_uint64_mul(v_a0_76_, v_b0_79_);
v_p10_81_ = lean_uint64_mul(v_a1_78_, v_b0_79_);
v___x_82_ = lean_uint64_shift_right(v_p00_80_, v___x_77_);
v___x_83_ = lean_uint64_land(v_a0_76_, v___x_75_);
v___x_84_ = lean_uint64_add(v___x_82_, v___x_83_);
v___x_85_ = lean_uint64_land(v_p10_81_, v___x_75_);
v_mid_86_ = lean_uint64_add(v___x_84_, v___x_85_);
v___x_87_ = lean_uint64_shift_right(v_a0_76_, v___x_77_);
v___x_88_ = lean_uint64_add(v_a1_78_, v___x_87_);
v___x_89_ = lean_uint64_shift_right(v_p10_81_, v___x_77_);
v___x_90_ = lean_uint64_add(v___x_88_, v___x_89_);
v___x_91_ = lean_uint64_shift_right(v_mid_86_, v___x_77_);
v___x_92_ = lean_uint64_add(v___x_90_, v___x_91_);
v___x_93_ = lean_uint64_land(v_p00_80_, v___x_75_);
v___x_94_ = lean_uint64_shift_left(v_mid_86_, v___x_77_);
v___x_95_ = lean_uint64_add(v___x_93_, v___x_94_);
v_s_96_ = lean_uint64_add(v___x_95_, v_t0_67_);
v___x_97_ = lean_uint64_land(v___x_95_, v_t0_67_);
v___x_98_ = lean_uint64_lor(v___x_95_, v_t0_67_);
v___x_99_ = lean_uint64_complement(v_s_96_);
v___x_100_ = lean_uint64_land(v___x_98_, v___x_99_);
v___x_101_ = lean_uint64_lor(v___x_97_, v___x_100_);
v___x_102_ = 63ULL;
v___x_103_ = lean_uint64_shift_right(v___x_101_, v___x_102_);
v___x_104_ = lean_uint64_land(v_s_96_, v___x_99_);
v___x_105_ = lean_uint64_shift_right(v___x_104_, v___x_102_);
v___x_106_ = lean_uint64_add(v___x_92_, v___x_103_);
v___x_107_ = lean_uint64_add(v___x_106_, v___x_105_);
v_a0_108_ = lean_uint64_land(v_t5_72_, v___x_75_);
v_a1_109_ = lean_uint64_shift_right(v_t5_72_, v___x_77_);
v_p00_110_ = lean_uint64_mul(v_a0_108_, v_b0_79_);
v_p10_111_ = lean_uint64_mul(v_a1_109_, v_b0_79_);
v___x_112_ = lean_uint64_shift_right(v_p00_110_, v___x_77_);
v___x_113_ = lean_uint64_land(v_a0_108_, v___x_75_);
v___x_114_ = lean_uint64_add(v___x_112_, v___x_113_);
v___x_115_ = lean_uint64_land(v_p10_111_, v___x_75_);
v_mid_116_ = lean_uint64_add(v___x_114_, v___x_115_);
v___x_117_ = lean_uint64_shift_right(v_a0_108_, v___x_77_);
v___x_118_ = lean_uint64_add(v_a1_109_, v___x_117_);
v___x_119_ = lean_uint64_shift_right(v_p10_111_, v___x_77_);
v___x_120_ = lean_uint64_add(v___x_118_, v___x_119_);
v___x_121_ = lean_uint64_shift_right(v_mid_116_, v___x_77_);
v___x_122_ = lean_uint64_add(v___x_120_, v___x_121_);
v___x_123_ = lean_uint64_land(v_p00_110_, v___x_75_);
v___x_124_ = lean_uint64_shift_left(v_mid_116_, v___x_77_);
v___x_125_ = lean_uint64_add(v___x_123_, v___x_124_);
v_s_126_ = lean_uint64_add(v___x_125_, v_t1_68_);
v___x_127_ = lean_uint64_land(v___x_125_, v_t1_68_);
v___x_128_ = lean_uint64_lor(v___x_125_, v_t1_68_);
v___x_129_ = lean_uint64_complement(v_s_126_);
v___x_130_ = lean_uint64_land(v___x_128_, v___x_129_);
v___x_131_ = lean_uint64_lor(v___x_127_, v___x_130_);
v___x_132_ = lean_uint64_shift_right(v___x_131_, v___x_102_);
v_s_133_ = lean_uint64_add(v_s_126_, v___x_107_);
v___x_134_ = lean_uint64_land(v_s_126_, v___x_107_);
v___x_135_ = lean_uint64_lor(v_s_126_, v___x_107_);
v___x_136_ = lean_uint64_complement(v_s_133_);
v___x_137_ = lean_uint64_land(v___x_135_, v___x_136_);
v___x_138_ = lean_uint64_lor(v___x_134_, v___x_137_);
v___x_139_ = lean_uint64_shift_right(v___x_138_, v___x_102_);
v___x_140_ = lean_uint64_add(v___x_122_, v___x_132_);
v___x_141_ = lean_uint64_add(v___x_140_, v___x_139_);
v_a0_142_ = lean_uint64_land(v_t6_73_, v___x_75_);
v_a1_143_ = lean_uint64_shift_right(v_t6_73_, v___x_77_);
v_p00_144_ = lean_uint64_mul(v_a0_142_, v_b0_79_);
v_p10_145_ = lean_uint64_mul(v_a1_143_, v_b0_79_);
v___x_146_ = lean_uint64_shift_right(v_p00_144_, v___x_77_);
v___x_147_ = lean_uint64_land(v_a0_142_, v___x_75_);
v___x_148_ = lean_uint64_add(v___x_146_, v___x_147_);
v___x_149_ = lean_uint64_land(v_p10_145_, v___x_75_);
v_mid_150_ = lean_uint64_add(v___x_148_, v___x_149_);
v___x_151_ = lean_uint64_shift_right(v_a0_142_, v___x_77_);
v___x_152_ = lean_uint64_add(v_a1_143_, v___x_151_);
v___x_153_ = lean_uint64_shift_right(v_p10_145_, v___x_77_);
v___x_154_ = lean_uint64_add(v___x_152_, v___x_153_);
v___x_155_ = lean_uint64_shift_right(v_mid_150_, v___x_77_);
v___x_156_ = lean_uint64_add(v___x_154_, v___x_155_);
v___x_157_ = lean_uint64_land(v_p00_144_, v___x_75_);
v___x_158_ = lean_uint64_shift_left(v_mid_150_, v___x_77_);
v___x_159_ = lean_uint64_add(v___x_157_, v___x_158_);
v_s_160_ = lean_uint64_add(v___x_159_, v_t2_69_);
v___x_161_ = lean_uint64_land(v___x_159_, v_t2_69_);
v___x_162_ = lean_uint64_lor(v___x_159_, v_t2_69_);
v___x_163_ = lean_uint64_complement(v_s_160_);
v___x_164_ = lean_uint64_land(v___x_162_, v___x_163_);
v___x_165_ = lean_uint64_lor(v___x_161_, v___x_164_);
v___x_166_ = lean_uint64_shift_right(v___x_165_, v___x_102_);
v_s_167_ = lean_uint64_add(v_s_160_, v___x_141_);
v___x_168_ = lean_uint64_land(v_s_160_, v___x_141_);
v___x_169_ = lean_uint64_lor(v_s_160_, v___x_141_);
v___x_170_ = lean_uint64_complement(v_s_167_);
v___x_171_ = lean_uint64_land(v___x_169_, v___x_170_);
v___x_172_ = lean_uint64_lor(v___x_168_, v___x_171_);
v___x_173_ = lean_uint64_shift_right(v___x_172_, v___x_102_);
v___x_174_ = lean_uint64_add(v___x_156_, v___x_166_);
v___x_175_ = lean_uint64_add(v___x_174_, v___x_173_);
v_a0_176_ = lean_uint64_land(v_t7_74_, v___x_75_);
v_a1_177_ = lean_uint64_shift_right(v_t7_74_, v___x_77_);
v_p00_178_ = lean_uint64_mul(v_a0_176_, v_b0_79_);
v_p10_179_ = lean_uint64_mul(v_a1_177_, v_b0_79_);
v___x_180_ = lean_uint64_shift_right(v_p00_178_, v___x_77_);
v___x_181_ = lean_uint64_land(v_a0_176_, v___x_75_);
v___x_182_ = lean_uint64_add(v___x_180_, v___x_181_);
v___x_183_ = lean_uint64_land(v_p10_179_, v___x_75_);
v_mid_184_ = lean_uint64_add(v___x_182_, v___x_183_);
v___x_185_ = lean_uint64_shift_right(v_a0_176_, v___x_77_);
v___x_186_ = lean_uint64_add(v_a1_177_, v___x_185_);
v___x_187_ = lean_uint64_shift_right(v_p10_179_, v___x_77_);
v___x_188_ = lean_uint64_add(v___x_186_, v___x_187_);
v___x_189_ = lean_uint64_shift_right(v_mid_184_, v___x_77_);
v___x_190_ = lean_uint64_add(v___x_188_, v___x_189_);
v___x_191_ = lean_uint64_land(v_p00_178_, v___x_75_);
v___x_192_ = lean_uint64_shift_left(v_mid_184_, v___x_77_);
v___x_193_ = lean_uint64_add(v___x_191_, v___x_192_);
v_s_194_ = lean_uint64_add(v___x_193_, v_t3_70_);
v___x_195_ = lean_uint64_land(v___x_193_, v_t3_70_);
v___x_196_ = lean_uint64_lor(v___x_193_, v_t3_70_);
v___x_197_ = lean_uint64_complement(v_s_194_);
v___x_198_ = lean_uint64_land(v___x_196_, v___x_197_);
v___x_199_ = lean_uint64_lor(v___x_195_, v___x_198_);
v___x_200_ = lean_uint64_shift_right(v___x_199_, v___x_102_);
v_s_201_ = lean_uint64_add(v_s_194_, v___x_175_);
v___x_202_ = lean_uint64_land(v_s_194_, v___x_175_);
v___x_203_ = lean_uint64_lor(v_s_194_, v___x_175_);
v___x_204_ = lean_uint64_complement(v_s_201_);
v___x_205_ = lean_uint64_land(v___x_203_, v___x_204_);
v___x_206_ = lean_uint64_lor(v___x_202_, v___x_205_);
v___x_207_ = lean_uint64_shift_right(v___x_206_, v___x_102_);
v___x_208_ = lean_uint64_add(v___x_190_, v___x_200_);
v___x_209_ = lean_uint64_add(v___x_208_, v___x_207_);
v_a0_210_ = lean_uint64_land(v___x_209_, v___x_75_);
v_a1_211_ = lean_uint64_shift_right(v___x_209_, v___x_77_);
v_p00_212_ = lean_uint64_mul(v_a0_210_, v_b0_79_);
v_p10_213_ = lean_uint64_mul(v_a1_211_, v_b0_79_);
v___x_214_ = lean_uint64_shift_right(v_p00_212_, v___x_77_);
v___x_215_ = lean_uint64_land(v_a0_210_, v___x_75_);
v___x_216_ = lean_uint64_add(v___x_214_, v___x_215_);
v___x_217_ = lean_uint64_land(v_p10_213_, v___x_75_);
v_mid_218_ = lean_uint64_add(v___x_216_, v___x_217_);
v___x_219_ = lean_uint64_shift_right(v_a0_210_, v___x_77_);
v___x_220_ = lean_uint64_add(v_a1_211_, v___x_219_);
v___x_221_ = lean_uint64_shift_right(v_p10_213_, v___x_77_);
v___x_222_ = lean_uint64_add(v___x_220_, v___x_221_);
v___x_223_ = lean_uint64_shift_right(v_mid_218_, v___x_77_);
v___x_224_ = lean_uint64_add(v___x_222_, v___x_223_);
v___x_225_ = lean_uint64_land(v_p00_212_, v___x_75_);
v___x_226_ = lean_uint64_shift_left(v_mid_218_, v___x_77_);
v___x_227_ = lean_uint64_add(v___x_225_, v___x_226_);
v_s_228_ = lean_uint64_add(v_s_96_, v___x_227_);
v___x_229_ = lean_uint64_land(v_s_96_, v___x_227_);
v___x_230_ = lean_uint64_lor(v_s_96_, v___x_227_);
v___x_231_ = lean_uint64_complement(v_s_228_);
v___x_232_ = lean_uint64_land(v___x_230_, v___x_231_);
v___x_233_ = lean_uint64_lor(v___x_229_, v___x_232_);
v___x_234_ = lean_uint64_shift_right(v___x_233_, v___x_102_);
v___x_235_ = lean_uint64_add(v_s_133_, v___x_224_);
v_s_236_ = lean_uint64_add(v___x_235_, v___x_234_);
v___x_237_ = lean_uint64_land(v_s_133_, v___x_224_);
v___x_238_ = lean_uint64_lor(v_s_133_, v___x_224_);
v___x_239_ = lean_uint64_complement(v_s_236_);
v___x_240_ = lean_uint64_land(v___x_238_, v___x_239_);
v___x_241_ = lean_uint64_lor(v___x_237_, v___x_240_);
v___x_242_ = lean_uint64_shift_right(v___x_241_, v___x_102_);
v_s_243_ = lean_uint64_add(v_s_167_, v___x_242_);
v___x_244_ = lean_uint64_complement(v_s_243_);
v___x_245_ = lean_uint64_land(v_s_167_, v___x_244_);
v___x_246_ = lean_uint64_shift_right(v___x_245_, v___x_102_);
v_s_247_ = lean_uint64_add(v_s_201_, v___x_246_);
v___x_248_ = lean_uint64_complement(v_s_247_);
v___x_249_ = lean_uint64_land(v_s_201_, v___x_248_);
v___x_250_ = lean_uint64_shift_right(v___x_249_, v___x_102_);
v___x_251_ = 4294968273ULL;
v___x_252_ = 0ULL;
v___x_253_ = lean_uint64_sub(v___x_252_, v___x_250_);
v___x_254_ = lean_uint64_land(v___x_251_, v___x_253_);
v_s_255_ = lean_uint64_add(v_s_228_, v___x_254_);
v___x_256_ = lean_uint64_land(v_s_228_, v___x_254_);
v___x_257_ = lean_uint64_lor(v_s_228_, v___x_254_);
v___x_258_ = lean_uint64_complement(v_s_255_);
v___x_259_ = lean_uint64_land(v___x_257_, v___x_258_);
v___x_260_ = lean_uint64_lor(v___x_256_, v___x_259_);
v___x_261_ = lean_uint64_shift_right(v___x_260_, v___x_102_);
v_s_262_ = lean_uint64_add(v_s_236_, v___x_261_);
v___x_263_ = lean_uint64_complement(v_s_262_);
v___x_264_ = lean_uint64_land(v_s_236_, v___x_263_);
v___x_265_ = lean_uint64_shift_right(v___x_264_, v___x_102_);
v_s_266_ = lean_uint64_add(v_s_243_, v___x_265_);
v___x_267_ = lean_uint64_complement(v_s_266_);
v___x_268_ = lean_uint64_land(v_s_243_, v___x_267_);
v___x_269_ = lean_uint64_shift_right(v___x_268_, v___x_102_);
v_s_270_ = lean_uint64_add(v_s_247_, v___x_269_);
v_s_271_ = lean_uint64_add(v_s_255_, v___x_251_);
v___x_272_ = lean_uint64_land(v_s_255_, v___x_251_);
v___x_273_ = lean_uint64_lor(v_s_255_, v___x_251_);
v___x_274_ = lean_uint64_complement(v_s_271_);
v___x_275_ = lean_uint64_land(v___x_273_, v___x_274_);
v___x_276_ = lean_uint64_lor(v___x_272_, v___x_275_);
v___x_277_ = lean_uint64_shift_right(v___x_276_, v___x_102_);
v_s_278_ = lean_uint64_add(v_s_262_, v___x_277_);
v___x_279_ = lean_uint64_complement(v_s_278_);
v___x_280_ = lean_uint64_land(v_s_262_, v___x_279_);
v___x_281_ = lean_uint64_shift_right(v___x_280_, v___x_102_);
v_s_282_ = lean_uint64_add(v_s_266_, v___x_281_);
v___x_283_ = lean_uint64_complement(v_s_282_);
v___x_284_ = lean_uint64_land(v_s_266_, v___x_283_);
v___x_285_ = lean_uint64_shift_right(v___x_284_, v___x_102_);
v_s_286_ = lean_uint64_add(v_s_270_, v___x_285_);
v___x_287_ = lean_uint64_complement(v_s_286_);
v___x_288_ = lean_uint64_land(v_s_270_, v___x_287_);
v___x_289_ = lean_uint64_shift_right(v___x_288_, v___x_102_);
v_m_290_ = lean_uint64_sub(v___x_252_, v___x_289_);
v___x_291_ = lean_uint64_land(v_s_271_, v_m_290_);
v___x_292_ = lean_uint64_complement(v_m_290_);
v___x_293_ = lean_uint64_land(v_s_255_, v___x_292_);
v___x_294_ = lean_uint64_lor(v___x_291_, v___x_293_);
v___x_295_ = lean_uint64_land(v_s_278_, v_m_290_);
v___x_296_ = lean_uint64_land(v_s_262_, v___x_292_);
v___x_297_ = lean_uint64_lor(v___x_295_, v___x_296_);
v___x_298_ = lean_uint64_land(v_s_282_, v_m_290_);
v___x_299_ = lean_uint64_land(v_s_266_, v___x_292_);
v___x_300_ = lean_uint64_lor(v___x_298_, v___x_299_);
v___x_301_ = lean_uint64_land(v_s_286_, v_m_290_);
v___x_302_ = lean_uint64_land(v_s_270_, v___x_292_);
v___x_303_ = lean_uint64_lor(v___x_301_, v___x_302_);
v___x_304_ = lean_alloc_ctor(0, 0, 32);
lean_ctor_set_uint64(v___x_304_, 0, v___x_294_);
lean_ctor_set_uint64(v___x_304_, 8, v___x_297_);
lean_ctor_set_uint64(v___x_304_, 16, v___x_300_);
lean_ctor_set_uint64(v___x_304_, 24, v___x_303_);
return v___x_304_;
}
}
LEAN_EXPORT lean_object* l_SecpCt_Fe_reduce___boxed(lean_object* v_t0_305_, lean_object* v_t1_306_, lean_object* v_t2_307_, lean_object* v_t3_308_, lean_object* v_t4_309_, lean_object* v_t5_310_, lean_object* v_t6_311_, lean_object* v_t7_312_){
_start:
{
uint64_t v_t0_boxed_313_; uint64_t v_t1_boxed_314_; uint64_t v_t2_boxed_315_; uint64_t v_t3_boxed_316_; uint64_t v_t4_boxed_317_; uint64_t v_t5_boxed_318_; uint64_t v_t6_boxed_319_; uint64_t v_t7_boxed_320_; lean_object* v_res_321_; 
v_t0_boxed_313_ = lean_unbox_uint64(v_t0_305_);
lean_dec_ref(v_t0_305_);
v_t1_boxed_314_ = lean_unbox_uint64(v_t1_306_);
lean_dec_ref(v_t1_306_);
v_t2_boxed_315_ = lean_unbox_uint64(v_t2_307_);
lean_dec_ref(v_t2_307_);
v_t3_boxed_316_ = lean_unbox_uint64(v_t3_308_);
lean_dec_ref(v_t3_308_);
v_t4_boxed_317_ = lean_unbox_uint64(v_t4_309_);
lean_dec_ref(v_t4_309_);
v_t5_boxed_318_ = lean_unbox_uint64(v_t5_310_);
lean_dec_ref(v_t5_310_);
v_t6_boxed_319_ = lean_unbox_uint64(v_t6_311_);
lean_dec_ref(v_t6_311_);
v_t7_boxed_320_ = lean_unbox_uint64(v_t7_312_);
lean_dec_ref(v_t7_312_);
v_res_321_ = l_SecpCt_Fe_reduce(v_t0_boxed_313_, v_t1_boxed_314_, v_t2_boxed_315_, v_t3_boxed_316_, v_t4_boxed_317_, v_t5_boxed_318_, v_t6_boxed_319_, v_t7_boxed_320_);
return v_res_321_;
}
}
LEAN_EXPORT lean_object* l_SecpCt_Fe_mul(lean_object* v_a_322_, lean_object* v_b_323_){
_start:
{
uint64_t v_a0_324_; uint64_t v_a1_325_; uint64_t v_a2_326_; uint64_t v_a3_327_; uint64_t v_a0_328_; uint64_t v_a1_329_; uint64_t v_a2_330_; uint64_t v_a3_331_; lean_object* v___x_333_; uint8_t v_isShared_334_; uint8_t v_isSharedCheck_1086_; 
v_a0_324_ = lean_ctor_get_uint64(v_a_322_, 0);
v_a1_325_ = lean_ctor_get_uint64(v_a_322_, 8);
v_a2_326_ = lean_ctor_get_uint64(v_a_322_, 16);
v_a3_327_ = lean_ctor_get_uint64(v_a_322_, 24);
v_a0_328_ = lean_ctor_get_uint64(v_b_323_, 0);
v_a1_329_ = lean_ctor_get_uint64(v_b_323_, 8);
v_a2_330_ = lean_ctor_get_uint64(v_b_323_, 16);
v_a3_331_ = lean_ctor_get_uint64(v_b_323_, 24);
v_isSharedCheck_1086_ = !lean_is_exclusive(v_b_323_);
if (v_isSharedCheck_1086_ == 0)
{
v___x_333_ = v_b_323_;
v_isShared_334_ = v_isSharedCheck_1086_;
goto v_resetjp_332_;
}
else
{
lean_dec(v_b_323_);
v___x_333_ = lean_box(0);
v_isShared_334_ = v_isSharedCheck_1086_;
goto v_resetjp_332_;
}
v_resetjp_332_:
{
uint64_t v___x_335_; uint64_t v_a0_336_; uint64_t v___x_337_; uint64_t v_a1_338_; uint64_t v_b0_339_; uint64_t v_b1_340_; uint64_t v_p00_341_; uint64_t v_p01_342_; uint64_t v_p10_343_; uint64_t v_p11_344_; uint64_t v___x_345_; uint64_t v___x_346_; uint64_t v___x_347_; uint64_t v___x_348_; uint64_t v_mid_349_; uint64_t v___x_350_; uint64_t v___x_351_; uint64_t v___x_352_; uint64_t v___x_353_; uint64_t v___x_354_; uint64_t v___x_355_; uint64_t v___x_356_; uint64_t v___x_357_; uint64_t v_s_358_; uint64_t v___x_359_; uint64_t v___x_360_; uint64_t v___x_361_; uint64_t v___x_362_; uint64_t v___x_363_; uint64_t v___x_364_; uint64_t v_b0_365_; uint64_t v_b1_366_; uint64_t v_p00_367_; uint64_t v_p01_368_; uint64_t v_p10_369_; uint64_t v_p11_370_; uint64_t v___x_371_; uint64_t v___x_372_; uint64_t v___x_373_; uint64_t v___x_374_; uint64_t v_mid_375_; uint64_t v___x_376_; uint64_t v___x_377_; uint64_t v___x_378_; uint64_t v___x_379_; uint64_t v___x_380_; uint64_t v___x_381_; uint64_t v___x_382_; uint64_t v___x_383_; uint64_t v___x_384_; uint64_t v_s_385_; uint64_t v___x_386_; uint64_t v___x_387_; uint64_t v___x_388_; uint64_t v___x_389_; uint64_t v___x_390_; uint64_t v___x_391_; uint64_t v___x_392_; uint64_t v___x_393_; uint64_t v___x_394_; uint64_t v___x_395_; uint64_t v_b0_396_; uint64_t v_b1_397_; uint64_t v_p00_398_; uint64_t v_p01_399_; uint64_t v_p10_400_; uint64_t v_p11_401_; uint64_t v___x_402_; uint64_t v___x_403_; uint64_t v___x_404_; uint64_t v___x_405_; uint64_t v_mid_406_; uint64_t v___x_407_; uint64_t v___x_408_; uint64_t v___x_409_; uint64_t v___x_410_; uint64_t v___x_411_; uint64_t v___x_412_; uint64_t v___x_413_; uint64_t v___x_414_; uint64_t v___x_415_; uint64_t v_s_416_; uint64_t v___x_417_; uint64_t v___x_418_; uint64_t v___x_419_; uint64_t v___x_420_; uint64_t v___x_421_; uint64_t v___x_422_; uint64_t v___x_423_; uint64_t v___x_424_; uint64_t v___x_425_; uint64_t v___x_426_; uint64_t v_b0_427_; uint64_t v_b1_428_; uint64_t v_p00_429_; uint64_t v_p01_430_; uint64_t v_p10_431_; uint64_t v_p11_432_; uint64_t v___x_433_; uint64_t v___x_434_; uint64_t v___x_435_; uint64_t v___x_436_; uint64_t v_mid_437_; uint64_t v___x_438_; uint64_t v___x_439_; uint64_t v___x_440_; uint64_t v___x_441_; uint64_t v___x_442_; uint64_t v___x_443_; uint64_t v___x_444_; uint64_t v___x_445_; uint64_t v___x_446_; uint64_t v_s_447_; uint64_t v___x_448_; uint64_t v___x_449_; uint64_t v___x_450_; uint64_t v___x_451_; uint64_t v___x_452_; uint64_t v___x_453_; uint64_t v___x_454_; uint64_t v___x_455_; uint64_t v___x_456_; uint64_t v___x_457_; uint64_t v_a0_458_; uint64_t v_a1_459_; uint64_t v_p00_460_; uint64_t v_p01_461_; uint64_t v_p10_462_; uint64_t v_p11_463_; uint64_t v___x_464_; uint64_t v___x_465_; uint64_t v___x_466_; uint64_t v___x_467_; uint64_t v_mid_468_; uint64_t v___x_469_; uint64_t v___x_470_; uint64_t v___x_471_; uint64_t v___x_472_; uint64_t v___x_473_; uint64_t v___x_474_; uint64_t v___x_475_; uint64_t v___x_476_; uint64_t v___x_477_; uint64_t v_s_478_; uint64_t v___x_479_; uint64_t v___x_480_; uint64_t v___x_481_; uint64_t v___x_482_; uint64_t v___x_483_; uint64_t v___x_484_; uint64_t v___x_485_; uint64_t v___x_486_; uint64_t v___x_487_; uint64_t v___x_488_; uint64_t v_p00_489_; uint64_t v_p01_490_; uint64_t v_p10_491_; uint64_t v_p11_492_; uint64_t v___x_493_; uint64_t v___x_494_; uint64_t v___x_495_; uint64_t v___x_496_; uint64_t v_mid_497_; uint64_t v___x_498_; uint64_t v___x_499_; uint64_t v___x_500_; uint64_t v___x_501_; uint64_t v___x_502_; uint64_t v___x_503_; uint64_t v___x_504_; uint64_t v___x_505_; uint64_t v___x_506_; uint64_t v_s_507_; uint64_t v___x_508_; uint64_t v___x_509_; uint64_t v___x_510_; uint64_t v___x_511_; uint64_t v___x_512_; uint64_t v___x_513_; uint64_t v_s_514_; uint64_t v___x_515_; uint64_t v___x_516_; uint64_t v___x_517_; uint64_t v___x_518_; uint64_t v___x_519_; uint64_t v___x_520_; uint64_t v___x_521_; uint64_t v___x_522_; uint64_t v_p00_523_; uint64_t v_p01_524_; uint64_t v_p10_525_; uint64_t v_p11_526_; uint64_t v___x_527_; uint64_t v___x_528_; uint64_t v___x_529_; uint64_t v___x_530_; uint64_t v_mid_531_; uint64_t v___x_532_; uint64_t v___x_533_; uint64_t v___x_534_; uint64_t v___x_535_; uint64_t v___x_536_; uint64_t v___x_537_; uint64_t v___x_538_; uint64_t v___x_539_; uint64_t v___x_540_; uint64_t v_s_541_; uint64_t v___x_542_; uint64_t v___x_543_; uint64_t v___x_544_; uint64_t v___x_545_; uint64_t v___x_546_; uint64_t v___x_547_; uint64_t v_s_548_; uint64_t v___x_549_; uint64_t v___x_550_; uint64_t v___x_551_; uint64_t v___x_552_; uint64_t v___x_553_; uint64_t v___x_554_; uint64_t v___x_555_; uint64_t v___x_556_; uint64_t v_p00_557_; uint64_t v_p01_558_; uint64_t v_p10_559_; uint64_t v_p11_560_; uint64_t v___x_561_; uint64_t v___x_562_; uint64_t v___x_563_; uint64_t v___x_564_; uint64_t v_mid_565_; uint64_t v___x_566_; uint64_t v___x_567_; uint64_t v___x_568_; uint64_t v___x_569_; uint64_t v___x_570_; uint64_t v___x_571_; uint64_t v___x_572_; uint64_t v___x_573_; uint64_t v___x_574_; uint64_t v_s_575_; uint64_t v___x_576_; uint64_t v___x_577_; uint64_t v___x_578_; uint64_t v___x_579_; uint64_t v___x_580_; uint64_t v___x_581_; uint64_t v_s_582_; uint64_t v___x_583_; uint64_t v___x_584_; uint64_t v___x_585_; uint64_t v___x_586_; uint64_t v___x_587_; uint64_t v___x_588_; uint64_t v___x_589_; uint64_t v___x_590_; uint64_t v_a0_591_; uint64_t v_a1_592_; uint64_t v_p00_593_; uint64_t v_p01_594_; uint64_t v_p10_595_; uint64_t v_p11_596_; uint64_t v___x_597_; uint64_t v___x_598_; uint64_t v___x_599_; uint64_t v___x_600_; uint64_t v_mid_601_; uint64_t v___x_602_; uint64_t v___x_603_; uint64_t v___x_604_; uint64_t v___x_605_; uint64_t v___x_606_; uint64_t v___x_607_; uint64_t v___x_608_; uint64_t v___x_609_; uint64_t v___x_610_; uint64_t v_s_611_; uint64_t v___x_612_; uint64_t v___x_613_; uint64_t v___x_614_; uint64_t v___x_615_; uint64_t v___x_616_; uint64_t v___x_617_; uint64_t v___x_618_; uint64_t v___x_619_; uint64_t v___x_620_; uint64_t v___x_621_; uint64_t v_p00_622_; uint64_t v_p01_623_; uint64_t v_p10_624_; uint64_t v_p11_625_; uint64_t v___x_626_; uint64_t v___x_627_; uint64_t v___x_628_; uint64_t v___x_629_; uint64_t v_mid_630_; uint64_t v___x_631_; uint64_t v___x_632_; uint64_t v___x_633_; uint64_t v___x_634_; uint64_t v___x_635_; uint64_t v___x_636_; uint64_t v___x_637_; uint64_t v___x_638_; uint64_t v___x_639_; uint64_t v_s_640_; uint64_t v___x_641_; uint64_t v___x_642_; uint64_t v___x_643_; uint64_t v___x_644_; uint64_t v___x_645_; uint64_t v___x_646_; uint64_t v_s_647_; uint64_t v___x_648_; uint64_t v___x_649_; uint64_t v___x_650_; uint64_t v___x_651_; uint64_t v___x_652_; uint64_t v___x_653_; uint64_t v___x_654_; uint64_t v___x_655_; uint64_t v_p00_656_; uint64_t v_p01_657_; uint64_t v_p10_658_; uint64_t v_p11_659_; uint64_t v___x_660_; uint64_t v___x_661_; uint64_t v___x_662_; uint64_t v___x_663_; uint64_t v_mid_664_; uint64_t v___x_665_; uint64_t v___x_666_; uint64_t v___x_667_; uint64_t v___x_668_; uint64_t v___x_669_; uint64_t v___x_670_; uint64_t v___x_671_; uint64_t v___x_672_; uint64_t v___x_673_; uint64_t v_s_674_; uint64_t v___x_675_; uint64_t v___x_676_; uint64_t v___x_677_; uint64_t v___x_678_; uint64_t v___x_679_; uint64_t v___x_680_; uint64_t v_s_681_; uint64_t v___x_682_; uint64_t v___x_683_; uint64_t v___x_684_; uint64_t v___x_685_; uint64_t v___x_686_; uint64_t v___x_687_; uint64_t v___x_688_; uint64_t v___x_689_; uint64_t v_p00_690_; uint64_t v_p01_691_; uint64_t v_p10_692_; uint64_t v_p11_693_; uint64_t v___x_694_; uint64_t v___x_695_; uint64_t v___x_696_; uint64_t v___x_697_; uint64_t v_mid_698_; uint64_t v___x_699_; uint64_t v___x_700_; uint64_t v___x_701_; uint64_t v___x_702_; uint64_t v___x_703_; uint64_t v___x_704_; uint64_t v___x_705_; uint64_t v___x_706_; uint64_t v___x_707_; uint64_t v_s_708_; uint64_t v___x_709_; uint64_t v___x_710_; uint64_t v___x_711_; uint64_t v___x_712_; uint64_t v___x_713_; uint64_t v___x_714_; uint64_t v_s_715_; uint64_t v___x_716_; uint64_t v___x_717_; uint64_t v___x_718_; uint64_t v___x_719_; uint64_t v___x_720_; uint64_t v___x_721_; uint64_t v___x_722_; uint64_t v___x_723_; uint64_t v_a0_724_; uint64_t v_a1_725_; uint64_t v_p00_726_; uint64_t v_p01_727_; uint64_t v_p10_728_; uint64_t v_p11_729_; uint64_t v___x_730_; uint64_t v___x_731_; uint64_t v___x_732_; uint64_t v___x_733_; uint64_t v_mid_734_; uint64_t v___x_735_; uint64_t v___x_736_; uint64_t v___x_737_; uint64_t v___x_738_; uint64_t v___x_739_; uint64_t v___x_740_; uint64_t v___x_741_; uint64_t v___x_742_; uint64_t v___x_743_; uint64_t v_s_744_; uint64_t v___x_745_; uint64_t v___x_746_; uint64_t v___x_747_; uint64_t v___x_748_; uint64_t v___x_749_; uint64_t v___x_750_; uint64_t v___x_751_; uint64_t v___x_752_; uint64_t v___x_753_; uint64_t v___x_754_; uint64_t v_p00_755_; uint64_t v_p01_756_; uint64_t v_p10_757_; uint64_t v_p11_758_; uint64_t v___x_759_; uint64_t v___x_760_; uint64_t v___x_761_; uint64_t v___x_762_; uint64_t v_mid_763_; uint64_t v___x_764_; uint64_t v___x_765_; uint64_t v___x_766_; uint64_t v___x_767_; uint64_t v___x_768_; uint64_t v___x_769_; uint64_t v___x_770_; uint64_t v___x_771_; uint64_t v___x_772_; uint64_t v_s_773_; uint64_t v___x_774_; uint64_t v___x_775_; uint64_t v___x_776_; uint64_t v___x_777_; uint64_t v___x_778_; uint64_t v___x_779_; uint64_t v_s_780_; uint64_t v___x_781_; uint64_t v___x_782_; uint64_t v___x_783_; uint64_t v___x_784_; uint64_t v___x_785_; uint64_t v___x_786_; uint64_t v___x_787_; uint64_t v___x_788_; uint64_t v_p00_789_; uint64_t v_p01_790_; uint64_t v_p10_791_; uint64_t v_p11_792_; uint64_t v___x_793_; uint64_t v___x_794_; uint64_t v___x_795_; uint64_t v___x_796_; uint64_t v_mid_797_; uint64_t v___x_798_; uint64_t v___x_799_; uint64_t v___x_800_; uint64_t v___x_801_; uint64_t v___x_802_; uint64_t v___x_803_; uint64_t v___x_804_; uint64_t v___x_805_; uint64_t v___x_806_; uint64_t v_s_807_; uint64_t v___x_808_; uint64_t v___x_809_; uint64_t v___x_810_; uint64_t v___x_811_; uint64_t v___x_812_; uint64_t v___x_813_; uint64_t v_s_814_; uint64_t v___x_815_; uint64_t v___x_816_; uint64_t v___x_817_; uint64_t v___x_818_; uint64_t v___x_819_; uint64_t v___x_820_; uint64_t v___x_821_; uint64_t v___x_822_; uint64_t v_p00_823_; uint64_t v_p01_824_; uint64_t v_p10_825_; uint64_t v_p11_826_; uint64_t v___x_827_; uint64_t v___x_828_; uint64_t v___x_829_; uint64_t v___x_830_; uint64_t v_mid_831_; uint64_t v___x_832_; uint64_t v___x_833_; uint64_t v___x_834_; uint64_t v___x_835_; uint64_t v___x_836_; uint64_t v___x_837_; uint64_t v___x_838_; uint64_t v___x_839_; uint64_t v___x_840_; uint64_t v_s_841_; uint64_t v___x_842_; uint64_t v___x_843_; uint64_t v___x_844_; uint64_t v___x_845_; uint64_t v___x_846_; uint64_t v___x_847_; uint64_t v_s_848_; uint64_t v___x_849_; uint64_t v___x_850_; uint64_t v___x_851_; uint64_t v___x_852_; uint64_t v___x_853_; uint64_t v___x_854_; uint64_t v___x_855_; uint64_t v___x_856_; uint64_t v_a0_857_; uint64_t v_a1_858_; uint64_t v_b0_859_; uint64_t v_p00_860_; uint64_t v_p10_861_; uint64_t v___x_862_; uint64_t v___x_863_; uint64_t v___x_864_; uint64_t v___x_865_; uint64_t v_mid_866_; uint64_t v___x_867_; uint64_t v___x_868_; uint64_t v___x_869_; uint64_t v___x_870_; uint64_t v___x_871_; uint64_t v___x_872_; uint64_t v___x_873_; uint64_t v___x_874_; uint64_t v___x_875_; uint64_t v_s_876_; uint64_t v___x_877_; uint64_t v___x_878_; uint64_t v___x_879_; uint64_t v___x_880_; uint64_t v___x_881_; uint64_t v___x_882_; uint64_t v___x_883_; uint64_t v___x_884_; uint64_t v___x_885_; uint64_t v___x_886_; uint64_t v_a0_887_; uint64_t v_a1_888_; uint64_t v_p00_889_; uint64_t v_p10_890_; uint64_t v___x_891_; uint64_t v___x_892_; uint64_t v___x_893_; uint64_t v___x_894_; uint64_t v_mid_895_; uint64_t v___x_896_; uint64_t v___x_897_; uint64_t v___x_898_; uint64_t v___x_899_; uint64_t v___x_900_; uint64_t v___x_901_; uint64_t v___x_902_; uint64_t v___x_903_; uint64_t v___x_904_; uint64_t v_s_905_; uint64_t v___x_906_; uint64_t v___x_907_; uint64_t v___x_908_; uint64_t v___x_909_; uint64_t v___x_910_; uint64_t v___x_911_; uint64_t v_s_912_; uint64_t v___x_913_; uint64_t v___x_914_; uint64_t v___x_915_; uint64_t v___x_916_; uint64_t v___x_917_; uint64_t v___x_918_; uint64_t v___x_919_; uint64_t v___x_920_; uint64_t v_a0_921_; uint64_t v_a1_922_; uint64_t v_p00_923_; uint64_t v_p10_924_; uint64_t v___x_925_; uint64_t v___x_926_; uint64_t v___x_927_; uint64_t v___x_928_; uint64_t v_mid_929_; uint64_t v___x_930_; uint64_t v___x_931_; uint64_t v___x_932_; uint64_t v___x_933_; uint64_t v___x_934_; uint64_t v___x_935_; uint64_t v___x_936_; uint64_t v___x_937_; uint64_t v___x_938_; uint64_t v_s_939_; uint64_t v___x_940_; uint64_t v___x_941_; uint64_t v___x_942_; uint64_t v___x_943_; uint64_t v___x_944_; uint64_t v___x_945_; uint64_t v_s_946_; uint64_t v___x_947_; uint64_t v___x_948_; uint64_t v___x_949_; uint64_t v___x_950_; uint64_t v___x_951_; uint64_t v___x_952_; uint64_t v___x_953_; uint64_t v___x_954_; uint64_t v_a0_955_; uint64_t v_a1_956_; uint64_t v_p00_957_; uint64_t v_p10_958_; uint64_t v___x_959_; uint64_t v___x_960_; uint64_t v___x_961_; uint64_t v___x_962_; uint64_t v_mid_963_; uint64_t v___x_964_; uint64_t v___x_965_; uint64_t v___x_966_; uint64_t v___x_967_; uint64_t v___x_968_; uint64_t v___x_969_; uint64_t v___x_970_; uint64_t v___x_971_; uint64_t v___x_972_; uint64_t v_s_973_; uint64_t v___x_974_; uint64_t v___x_975_; uint64_t v___x_976_; uint64_t v___x_977_; uint64_t v___x_978_; uint64_t v___x_979_; uint64_t v_s_980_; uint64_t v___x_981_; uint64_t v___x_982_; uint64_t v___x_983_; uint64_t v___x_984_; uint64_t v___x_985_; uint64_t v___x_986_; uint64_t v___x_987_; uint64_t v___x_988_; uint64_t v_a0_989_; uint64_t v_a1_990_; uint64_t v_p00_991_; uint64_t v_p10_992_; uint64_t v___x_993_; uint64_t v___x_994_; uint64_t v___x_995_; uint64_t v___x_996_; uint64_t v_mid_997_; uint64_t v___x_998_; uint64_t v___x_999_; uint64_t v___x_1000_; uint64_t v___x_1001_; uint64_t v___x_1002_; uint64_t v___x_1003_; uint64_t v___x_1004_; uint64_t v___x_1005_; uint64_t v___x_1006_; uint64_t v_s_1007_; uint64_t v___x_1008_; uint64_t v___x_1009_; uint64_t v___x_1010_; uint64_t v___x_1011_; uint64_t v___x_1012_; uint64_t v___x_1013_; uint64_t v___x_1014_; uint64_t v_s_1015_; uint64_t v___x_1016_; uint64_t v___x_1017_; uint64_t v___x_1018_; uint64_t v___x_1019_; uint64_t v___x_1020_; uint64_t v___x_1021_; uint64_t v_s_1022_; uint64_t v___x_1023_; uint64_t v___x_1024_; uint64_t v___x_1025_; uint64_t v_s_1026_; uint64_t v___x_1027_; uint64_t v___x_1028_; uint64_t v___x_1029_; uint64_t v___x_1030_; uint64_t v___x_1031_; uint64_t v___x_1032_; uint64_t v___x_1033_; uint64_t v_s_1034_; uint64_t v___x_1035_; uint64_t v___x_1036_; uint64_t v___x_1037_; uint64_t v___x_1038_; uint64_t v___x_1039_; uint64_t v___x_1040_; uint64_t v_s_1041_; uint64_t v___x_1042_; uint64_t v___x_1043_; uint64_t v___x_1044_; uint64_t v_s_1045_; uint64_t v___x_1046_; uint64_t v___x_1047_; uint64_t v___x_1048_; uint64_t v_s_1049_; uint64_t v_s_1050_; uint64_t v___x_1051_; uint64_t v___x_1052_; uint64_t v___x_1053_; uint64_t v___x_1054_; uint64_t v___x_1055_; uint64_t v___x_1056_; uint64_t v_s_1057_; uint64_t v___x_1058_; uint64_t v___x_1059_; uint64_t v___x_1060_; uint64_t v_s_1061_; uint64_t v___x_1062_; uint64_t v___x_1063_; uint64_t v___x_1064_; uint64_t v_s_1065_; uint64_t v___x_1066_; uint64_t v___x_1067_; uint64_t v___x_1068_; uint64_t v_m_1069_; uint64_t v___x_1070_; uint64_t v___x_1071_; uint64_t v___x_1072_; uint64_t v___x_1073_; uint64_t v___x_1074_; uint64_t v___x_1075_; uint64_t v___x_1076_; uint64_t v___x_1077_; uint64_t v___x_1078_; uint64_t v___x_1079_; uint64_t v___x_1080_; uint64_t v___x_1081_; uint64_t v___x_1082_; lean_object* v___x_1084_; 
v___x_335_ = 4294967295ULL;
v_a0_336_ = lean_uint64_land(v_a0_324_, v___x_335_);
v___x_337_ = 32ULL;
v_a1_338_ = lean_uint64_shift_right(v_a0_324_, v___x_337_);
v_b0_339_ = lean_uint64_land(v_a0_328_, v___x_335_);
v_b1_340_ = lean_uint64_shift_right(v_a0_328_, v___x_337_);
v_p00_341_ = lean_uint64_mul(v_a0_336_, v_b0_339_);
v_p01_342_ = lean_uint64_mul(v_a0_336_, v_b1_340_);
v_p10_343_ = lean_uint64_mul(v_a1_338_, v_b0_339_);
v_p11_344_ = lean_uint64_mul(v_a1_338_, v_b1_340_);
v___x_345_ = lean_uint64_shift_right(v_p00_341_, v___x_337_);
v___x_346_ = lean_uint64_land(v_p01_342_, v___x_335_);
v___x_347_ = lean_uint64_add(v___x_345_, v___x_346_);
v___x_348_ = lean_uint64_land(v_p10_343_, v___x_335_);
v_mid_349_ = lean_uint64_add(v___x_347_, v___x_348_);
v___x_350_ = lean_uint64_shift_right(v_p01_342_, v___x_337_);
v___x_351_ = lean_uint64_add(v_p11_344_, v___x_350_);
v___x_352_ = lean_uint64_shift_right(v_p10_343_, v___x_337_);
v___x_353_ = lean_uint64_add(v___x_351_, v___x_352_);
v___x_354_ = lean_uint64_shift_right(v_mid_349_, v___x_337_);
v___x_355_ = lean_uint64_add(v___x_353_, v___x_354_);
v___x_356_ = lean_uint64_land(v_p00_341_, v___x_335_);
v___x_357_ = lean_uint64_shift_left(v_mid_349_, v___x_337_);
v_s_358_ = lean_uint64_add(v___x_356_, v___x_357_);
v___x_359_ = lean_uint64_complement(v_s_358_);
v___x_360_ = lean_uint64_land(v_s_358_, v___x_359_);
v___x_361_ = 63ULL;
v___x_362_ = lean_uint64_shift_right(v___x_360_, v___x_361_);
v___x_363_ = lean_uint64_add(v___x_355_, v___x_362_);
v___x_364_ = lean_uint64_add(v___x_363_, v___x_362_);
v_b0_365_ = lean_uint64_land(v_a1_329_, v___x_335_);
v_b1_366_ = lean_uint64_shift_right(v_a1_329_, v___x_337_);
v_p00_367_ = lean_uint64_mul(v_a0_336_, v_b0_365_);
v_p01_368_ = lean_uint64_mul(v_a0_336_, v_b1_366_);
v_p10_369_ = lean_uint64_mul(v_a1_338_, v_b0_365_);
v_p11_370_ = lean_uint64_mul(v_a1_338_, v_b1_366_);
v___x_371_ = lean_uint64_shift_right(v_p00_367_, v___x_337_);
v___x_372_ = lean_uint64_land(v_p01_368_, v___x_335_);
v___x_373_ = lean_uint64_add(v___x_371_, v___x_372_);
v___x_374_ = lean_uint64_land(v_p10_369_, v___x_335_);
v_mid_375_ = lean_uint64_add(v___x_373_, v___x_374_);
v___x_376_ = lean_uint64_shift_right(v_p01_368_, v___x_337_);
v___x_377_ = lean_uint64_add(v_p11_370_, v___x_376_);
v___x_378_ = lean_uint64_shift_right(v_p10_369_, v___x_337_);
v___x_379_ = lean_uint64_add(v___x_377_, v___x_378_);
v___x_380_ = lean_uint64_shift_right(v_mid_375_, v___x_337_);
v___x_381_ = lean_uint64_add(v___x_379_, v___x_380_);
v___x_382_ = lean_uint64_land(v_p00_367_, v___x_335_);
v___x_383_ = lean_uint64_shift_left(v_mid_375_, v___x_337_);
v___x_384_ = lean_uint64_add(v___x_382_, v___x_383_);
v_s_385_ = lean_uint64_add(v___x_384_, v___x_364_);
v___x_386_ = lean_uint64_land(v___x_384_, v___x_364_);
v___x_387_ = lean_uint64_lor(v___x_384_, v___x_364_);
v___x_388_ = lean_uint64_complement(v_s_385_);
v___x_389_ = lean_uint64_land(v___x_387_, v___x_388_);
v___x_390_ = lean_uint64_lor(v___x_386_, v___x_389_);
v___x_391_ = lean_uint64_shift_right(v___x_390_, v___x_361_);
v___x_392_ = lean_uint64_land(v_s_385_, v___x_388_);
v___x_393_ = lean_uint64_shift_right(v___x_392_, v___x_361_);
v___x_394_ = lean_uint64_add(v___x_381_, v___x_391_);
v___x_395_ = lean_uint64_add(v___x_394_, v___x_393_);
v_b0_396_ = lean_uint64_land(v_a2_330_, v___x_335_);
v_b1_397_ = lean_uint64_shift_right(v_a2_330_, v___x_337_);
v_p00_398_ = lean_uint64_mul(v_a0_336_, v_b0_396_);
v_p01_399_ = lean_uint64_mul(v_a0_336_, v_b1_397_);
v_p10_400_ = lean_uint64_mul(v_a1_338_, v_b0_396_);
v_p11_401_ = lean_uint64_mul(v_a1_338_, v_b1_397_);
v___x_402_ = lean_uint64_shift_right(v_p00_398_, v___x_337_);
v___x_403_ = lean_uint64_land(v_p01_399_, v___x_335_);
v___x_404_ = lean_uint64_add(v___x_402_, v___x_403_);
v___x_405_ = lean_uint64_land(v_p10_400_, v___x_335_);
v_mid_406_ = lean_uint64_add(v___x_404_, v___x_405_);
v___x_407_ = lean_uint64_shift_right(v_p01_399_, v___x_337_);
v___x_408_ = lean_uint64_add(v_p11_401_, v___x_407_);
v___x_409_ = lean_uint64_shift_right(v_p10_400_, v___x_337_);
v___x_410_ = lean_uint64_add(v___x_408_, v___x_409_);
v___x_411_ = lean_uint64_shift_right(v_mid_406_, v___x_337_);
v___x_412_ = lean_uint64_add(v___x_410_, v___x_411_);
v___x_413_ = lean_uint64_land(v_p00_398_, v___x_335_);
v___x_414_ = lean_uint64_shift_left(v_mid_406_, v___x_337_);
v___x_415_ = lean_uint64_add(v___x_413_, v___x_414_);
v_s_416_ = lean_uint64_add(v___x_415_, v___x_395_);
v___x_417_ = lean_uint64_land(v___x_415_, v___x_395_);
v___x_418_ = lean_uint64_lor(v___x_415_, v___x_395_);
v___x_419_ = lean_uint64_complement(v_s_416_);
v___x_420_ = lean_uint64_land(v___x_418_, v___x_419_);
v___x_421_ = lean_uint64_lor(v___x_417_, v___x_420_);
v___x_422_ = lean_uint64_shift_right(v___x_421_, v___x_361_);
v___x_423_ = lean_uint64_land(v_s_416_, v___x_419_);
v___x_424_ = lean_uint64_shift_right(v___x_423_, v___x_361_);
v___x_425_ = lean_uint64_add(v___x_412_, v___x_422_);
v___x_426_ = lean_uint64_add(v___x_425_, v___x_424_);
v_b0_427_ = lean_uint64_land(v_a3_331_, v___x_335_);
v_b1_428_ = lean_uint64_shift_right(v_a3_331_, v___x_337_);
v_p00_429_ = lean_uint64_mul(v_a0_336_, v_b0_427_);
v_p01_430_ = lean_uint64_mul(v_a0_336_, v_b1_428_);
v_p10_431_ = lean_uint64_mul(v_a1_338_, v_b0_427_);
v_p11_432_ = lean_uint64_mul(v_a1_338_, v_b1_428_);
v___x_433_ = lean_uint64_shift_right(v_p00_429_, v___x_337_);
v___x_434_ = lean_uint64_land(v_p01_430_, v___x_335_);
v___x_435_ = lean_uint64_add(v___x_433_, v___x_434_);
v___x_436_ = lean_uint64_land(v_p10_431_, v___x_335_);
v_mid_437_ = lean_uint64_add(v___x_435_, v___x_436_);
v___x_438_ = lean_uint64_shift_right(v_p01_430_, v___x_337_);
v___x_439_ = lean_uint64_add(v_p11_432_, v___x_438_);
v___x_440_ = lean_uint64_shift_right(v_p10_431_, v___x_337_);
v___x_441_ = lean_uint64_add(v___x_439_, v___x_440_);
v___x_442_ = lean_uint64_shift_right(v_mid_437_, v___x_337_);
v___x_443_ = lean_uint64_add(v___x_441_, v___x_442_);
v___x_444_ = lean_uint64_land(v_p00_429_, v___x_335_);
v___x_445_ = lean_uint64_shift_left(v_mid_437_, v___x_337_);
v___x_446_ = lean_uint64_add(v___x_444_, v___x_445_);
v_s_447_ = lean_uint64_add(v___x_446_, v___x_426_);
v___x_448_ = lean_uint64_land(v___x_446_, v___x_426_);
v___x_449_ = lean_uint64_lor(v___x_446_, v___x_426_);
v___x_450_ = lean_uint64_complement(v_s_447_);
v___x_451_ = lean_uint64_land(v___x_449_, v___x_450_);
v___x_452_ = lean_uint64_lor(v___x_448_, v___x_451_);
v___x_453_ = lean_uint64_shift_right(v___x_452_, v___x_361_);
v___x_454_ = lean_uint64_land(v_s_447_, v___x_450_);
v___x_455_ = lean_uint64_shift_right(v___x_454_, v___x_361_);
v___x_456_ = lean_uint64_add(v___x_443_, v___x_453_);
v___x_457_ = lean_uint64_add(v___x_456_, v___x_455_);
v_a0_458_ = lean_uint64_land(v_a1_325_, v___x_335_);
v_a1_459_ = lean_uint64_shift_right(v_a1_325_, v___x_337_);
v_p00_460_ = lean_uint64_mul(v_a0_458_, v_b0_339_);
v_p01_461_ = lean_uint64_mul(v_a0_458_, v_b1_340_);
v_p10_462_ = lean_uint64_mul(v_a1_459_, v_b0_339_);
v_p11_463_ = lean_uint64_mul(v_a1_459_, v_b1_340_);
v___x_464_ = lean_uint64_shift_right(v_p00_460_, v___x_337_);
v___x_465_ = lean_uint64_land(v_p01_461_, v___x_335_);
v___x_466_ = lean_uint64_add(v___x_464_, v___x_465_);
v___x_467_ = lean_uint64_land(v_p10_462_, v___x_335_);
v_mid_468_ = lean_uint64_add(v___x_466_, v___x_467_);
v___x_469_ = lean_uint64_shift_right(v_p01_461_, v___x_337_);
v___x_470_ = lean_uint64_add(v_p11_463_, v___x_469_);
v___x_471_ = lean_uint64_shift_right(v_p10_462_, v___x_337_);
v___x_472_ = lean_uint64_add(v___x_470_, v___x_471_);
v___x_473_ = lean_uint64_shift_right(v_mid_468_, v___x_337_);
v___x_474_ = lean_uint64_add(v___x_472_, v___x_473_);
v___x_475_ = lean_uint64_land(v_p00_460_, v___x_335_);
v___x_476_ = lean_uint64_shift_left(v_mid_468_, v___x_337_);
v___x_477_ = lean_uint64_add(v___x_475_, v___x_476_);
v_s_478_ = lean_uint64_add(v___x_477_, v_s_385_);
v___x_479_ = lean_uint64_land(v___x_477_, v_s_385_);
v___x_480_ = lean_uint64_lor(v___x_477_, v_s_385_);
v___x_481_ = lean_uint64_complement(v_s_478_);
v___x_482_ = lean_uint64_land(v___x_480_, v___x_481_);
v___x_483_ = lean_uint64_lor(v___x_479_, v___x_482_);
v___x_484_ = lean_uint64_shift_right(v___x_483_, v___x_361_);
v___x_485_ = lean_uint64_land(v_s_478_, v___x_481_);
v___x_486_ = lean_uint64_shift_right(v___x_485_, v___x_361_);
v___x_487_ = lean_uint64_add(v___x_474_, v___x_484_);
v___x_488_ = lean_uint64_add(v___x_487_, v___x_486_);
v_p00_489_ = lean_uint64_mul(v_a0_458_, v_b0_365_);
v_p01_490_ = lean_uint64_mul(v_a0_458_, v_b1_366_);
v_p10_491_ = lean_uint64_mul(v_a1_459_, v_b0_365_);
v_p11_492_ = lean_uint64_mul(v_a1_459_, v_b1_366_);
v___x_493_ = lean_uint64_shift_right(v_p00_489_, v___x_337_);
v___x_494_ = lean_uint64_land(v_p01_490_, v___x_335_);
v___x_495_ = lean_uint64_add(v___x_493_, v___x_494_);
v___x_496_ = lean_uint64_land(v_p10_491_, v___x_335_);
v_mid_497_ = lean_uint64_add(v___x_495_, v___x_496_);
v___x_498_ = lean_uint64_shift_right(v_p01_490_, v___x_337_);
v___x_499_ = lean_uint64_add(v_p11_492_, v___x_498_);
v___x_500_ = lean_uint64_shift_right(v_p10_491_, v___x_337_);
v___x_501_ = lean_uint64_add(v___x_499_, v___x_500_);
v___x_502_ = lean_uint64_shift_right(v_mid_497_, v___x_337_);
v___x_503_ = lean_uint64_add(v___x_501_, v___x_502_);
v___x_504_ = lean_uint64_land(v_p00_489_, v___x_335_);
v___x_505_ = lean_uint64_shift_left(v_mid_497_, v___x_337_);
v___x_506_ = lean_uint64_add(v___x_504_, v___x_505_);
v_s_507_ = lean_uint64_add(v___x_506_, v_s_416_);
v___x_508_ = lean_uint64_land(v___x_506_, v_s_416_);
v___x_509_ = lean_uint64_lor(v___x_506_, v_s_416_);
v___x_510_ = lean_uint64_complement(v_s_507_);
v___x_511_ = lean_uint64_land(v___x_509_, v___x_510_);
v___x_512_ = lean_uint64_lor(v___x_508_, v___x_511_);
v___x_513_ = lean_uint64_shift_right(v___x_512_, v___x_361_);
v_s_514_ = lean_uint64_add(v_s_507_, v___x_488_);
v___x_515_ = lean_uint64_land(v_s_507_, v___x_488_);
v___x_516_ = lean_uint64_lor(v_s_507_, v___x_488_);
v___x_517_ = lean_uint64_complement(v_s_514_);
v___x_518_ = lean_uint64_land(v___x_516_, v___x_517_);
v___x_519_ = lean_uint64_lor(v___x_515_, v___x_518_);
v___x_520_ = lean_uint64_shift_right(v___x_519_, v___x_361_);
v___x_521_ = lean_uint64_add(v___x_503_, v___x_513_);
v___x_522_ = lean_uint64_add(v___x_521_, v___x_520_);
v_p00_523_ = lean_uint64_mul(v_a0_458_, v_b0_396_);
v_p01_524_ = lean_uint64_mul(v_a0_458_, v_b1_397_);
v_p10_525_ = lean_uint64_mul(v_a1_459_, v_b0_396_);
v_p11_526_ = lean_uint64_mul(v_a1_459_, v_b1_397_);
v___x_527_ = lean_uint64_shift_right(v_p00_523_, v___x_337_);
v___x_528_ = lean_uint64_land(v_p01_524_, v___x_335_);
v___x_529_ = lean_uint64_add(v___x_527_, v___x_528_);
v___x_530_ = lean_uint64_land(v_p10_525_, v___x_335_);
v_mid_531_ = lean_uint64_add(v___x_529_, v___x_530_);
v___x_532_ = lean_uint64_shift_right(v_p01_524_, v___x_337_);
v___x_533_ = lean_uint64_add(v_p11_526_, v___x_532_);
v___x_534_ = lean_uint64_shift_right(v_p10_525_, v___x_337_);
v___x_535_ = lean_uint64_add(v___x_533_, v___x_534_);
v___x_536_ = lean_uint64_shift_right(v_mid_531_, v___x_337_);
v___x_537_ = lean_uint64_add(v___x_535_, v___x_536_);
v___x_538_ = lean_uint64_land(v_p00_523_, v___x_335_);
v___x_539_ = lean_uint64_shift_left(v_mid_531_, v___x_337_);
v___x_540_ = lean_uint64_add(v___x_538_, v___x_539_);
v_s_541_ = lean_uint64_add(v___x_540_, v_s_447_);
v___x_542_ = lean_uint64_land(v___x_540_, v_s_447_);
v___x_543_ = lean_uint64_lor(v___x_540_, v_s_447_);
v___x_544_ = lean_uint64_complement(v_s_541_);
v___x_545_ = lean_uint64_land(v___x_543_, v___x_544_);
v___x_546_ = lean_uint64_lor(v___x_542_, v___x_545_);
v___x_547_ = lean_uint64_shift_right(v___x_546_, v___x_361_);
v_s_548_ = lean_uint64_add(v_s_541_, v___x_522_);
v___x_549_ = lean_uint64_land(v_s_541_, v___x_522_);
v___x_550_ = lean_uint64_lor(v_s_541_, v___x_522_);
v___x_551_ = lean_uint64_complement(v_s_548_);
v___x_552_ = lean_uint64_land(v___x_550_, v___x_551_);
v___x_553_ = lean_uint64_lor(v___x_549_, v___x_552_);
v___x_554_ = lean_uint64_shift_right(v___x_553_, v___x_361_);
v___x_555_ = lean_uint64_add(v___x_537_, v___x_547_);
v___x_556_ = lean_uint64_add(v___x_555_, v___x_554_);
v_p00_557_ = lean_uint64_mul(v_a0_458_, v_b0_427_);
v_p01_558_ = lean_uint64_mul(v_a0_458_, v_b1_428_);
v_p10_559_ = lean_uint64_mul(v_a1_459_, v_b0_427_);
v_p11_560_ = lean_uint64_mul(v_a1_459_, v_b1_428_);
v___x_561_ = lean_uint64_shift_right(v_p00_557_, v___x_337_);
v___x_562_ = lean_uint64_land(v_p01_558_, v___x_335_);
v___x_563_ = lean_uint64_add(v___x_561_, v___x_562_);
v___x_564_ = lean_uint64_land(v_p10_559_, v___x_335_);
v_mid_565_ = lean_uint64_add(v___x_563_, v___x_564_);
v___x_566_ = lean_uint64_shift_right(v_p01_558_, v___x_337_);
v___x_567_ = lean_uint64_add(v_p11_560_, v___x_566_);
v___x_568_ = lean_uint64_shift_right(v_p10_559_, v___x_337_);
v___x_569_ = lean_uint64_add(v___x_567_, v___x_568_);
v___x_570_ = lean_uint64_shift_right(v_mid_565_, v___x_337_);
v___x_571_ = lean_uint64_add(v___x_569_, v___x_570_);
v___x_572_ = lean_uint64_land(v_p00_557_, v___x_335_);
v___x_573_ = lean_uint64_shift_left(v_mid_565_, v___x_337_);
v___x_574_ = lean_uint64_add(v___x_572_, v___x_573_);
v_s_575_ = lean_uint64_add(v___x_574_, v___x_457_);
v___x_576_ = lean_uint64_land(v___x_574_, v___x_457_);
v___x_577_ = lean_uint64_lor(v___x_574_, v___x_457_);
v___x_578_ = lean_uint64_complement(v_s_575_);
v___x_579_ = lean_uint64_land(v___x_577_, v___x_578_);
v___x_580_ = lean_uint64_lor(v___x_576_, v___x_579_);
v___x_581_ = lean_uint64_shift_right(v___x_580_, v___x_361_);
v_s_582_ = lean_uint64_add(v_s_575_, v___x_556_);
v___x_583_ = lean_uint64_land(v_s_575_, v___x_556_);
v___x_584_ = lean_uint64_lor(v_s_575_, v___x_556_);
v___x_585_ = lean_uint64_complement(v_s_582_);
v___x_586_ = lean_uint64_land(v___x_584_, v___x_585_);
v___x_587_ = lean_uint64_lor(v___x_583_, v___x_586_);
v___x_588_ = lean_uint64_shift_right(v___x_587_, v___x_361_);
v___x_589_ = lean_uint64_add(v___x_571_, v___x_581_);
v___x_590_ = lean_uint64_add(v___x_589_, v___x_588_);
v_a0_591_ = lean_uint64_land(v_a2_326_, v___x_335_);
v_a1_592_ = lean_uint64_shift_right(v_a2_326_, v___x_337_);
v_p00_593_ = lean_uint64_mul(v_a0_591_, v_b0_339_);
v_p01_594_ = lean_uint64_mul(v_a0_591_, v_b1_340_);
v_p10_595_ = lean_uint64_mul(v_a1_592_, v_b0_339_);
v_p11_596_ = lean_uint64_mul(v_a1_592_, v_b1_340_);
v___x_597_ = lean_uint64_shift_right(v_p00_593_, v___x_337_);
v___x_598_ = lean_uint64_land(v_p01_594_, v___x_335_);
v___x_599_ = lean_uint64_add(v___x_597_, v___x_598_);
v___x_600_ = lean_uint64_land(v_p10_595_, v___x_335_);
v_mid_601_ = lean_uint64_add(v___x_599_, v___x_600_);
v___x_602_ = lean_uint64_shift_right(v_p01_594_, v___x_337_);
v___x_603_ = lean_uint64_add(v_p11_596_, v___x_602_);
v___x_604_ = lean_uint64_shift_right(v_p10_595_, v___x_337_);
v___x_605_ = lean_uint64_add(v___x_603_, v___x_604_);
v___x_606_ = lean_uint64_shift_right(v_mid_601_, v___x_337_);
v___x_607_ = lean_uint64_add(v___x_605_, v___x_606_);
v___x_608_ = lean_uint64_land(v_p00_593_, v___x_335_);
v___x_609_ = lean_uint64_shift_left(v_mid_601_, v___x_337_);
v___x_610_ = lean_uint64_add(v___x_608_, v___x_609_);
v_s_611_ = lean_uint64_add(v___x_610_, v_s_514_);
v___x_612_ = lean_uint64_land(v___x_610_, v_s_514_);
v___x_613_ = lean_uint64_lor(v___x_610_, v_s_514_);
v___x_614_ = lean_uint64_complement(v_s_611_);
v___x_615_ = lean_uint64_land(v___x_613_, v___x_614_);
v___x_616_ = lean_uint64_lor(v___x_612_, v___x_615_);
v___x_617_ = lean_uint64_shift_right(v___x_616_, v___x_361_);
v___x_618_ = lean_uint64_land(v_s_611_, v___x_614_);
v___x_619_ = lean_uint64_shift_right(v___x_618_, v___x_361_);
v___x_620_ = lean_uint64_add(v___x_607_, v___x_617_);
v___x_621_ = lean_uint64_add(v___x_620_, v___x_619_);
v_p00_622_ = lean_uint64_mul(v_a0_591_, v_b0_365_);
v_p01_623_ = lean_uint64_mul(v_a0_591_, v_b1_366_);
v_p10_624_ = lean_uint64_mul(v_a1_592_, v_b0_365_);
v_p11_625_ = lean_uint64_mul(v_a1_592_, v_b1_366_);
v___x_626_ = lean_uint64_shift_right(v_p00_622_, v___x_337_);
v___x_627_ = lean_uint64_land(v_p01_623_, v___x_335_);
v___x_628_ = lean_uint64_add(v___x_626_, v___x_627_);
v___x_629_ = lean_uint64_land(v_p10_624_, v___x_335_);
v_mid_630_ = lean_uint64_add(v___x_628_, v___x_629_);
v___x_631_ = lean_uint64_shift_right(v_p01_623_, v___x_337_);
v___x_632_ = lean_uint64_add(v_p11_625_, v___x_631_);
v___x_633_ = lean_uint64_shift_right(v_p10_624_, v___x_337_);
v___x_634_ = lean_uint64_add(v___x_632_, v___x_633_);
v___x_635_ = lean_uint64_shift_right(v_mid_630_, v___x_337_);
v___x_636_ = lean_uint64_add(v___x_634_, v___x_635_);
v___x_637_ = lean_uint64_land(v_p00_622_, v___x_335_);
v___x_638_ = lean_uint64_shift_left(v_mid_630_, v___x_337_);
v___x_639_ = lean_uint64_add(v___x_637_, v___x_638_);
v_s_640_ = lean_uint64_add(v___x_639_, v_s_548_);
v___x_641_ = lean_uint64_land(v___x_639_, v_s_548_);
v___x_642_ = lean_uint64_lor(v___x_639_, v_s_548_);
v___x_643_ = lean_uint64_complement(v_s_640_);
v___x_644_ = lean_uint64_land(v___x_642_, v___x_643_);
v___x_645_ = lean_uint64_lor(v___x_641_, v___x_644_);
v___x_646_ = lean_uint64_shift_right(v___x_645_, v___x_361_);
v_s_647_ = lean_uint64_add(v_s_640_, v___x_621_);
v___x_648_ = lean_uint64_land(v_s_640_, v___x_621_);
v___x_649_ = lean_uint64_lor(v_s_640_, v___x_621_);
v___x_650_ = lean_uint64_complement(v_s_647_);
v___x_651_ = lean_uint64_land(v___x_649_, v___x_650_);
v___x_652_ = lean_uint64_lor(v___x_648_, v___x_651_);
v___x_653_ = lean_uint64_shift_right(v___x_652_, v___x_361_);
v___x_654_ = lean_uint64_add(v___x_636_, v___x_646_);
v___x_655_ = lean_uint64_add(v___x_654_, v___x_653_);
v_p00_656_ = lean_uint64_mul(v_a0_591_, v_b0_396_);
v_p01_657_ = lean_uint64_mul(v_a0_591_, v_b1_397_);
v_p10_658_ = lean_uint64_mul(v_a1_592_, v_b0_396_);
v_p11_659_ = lean_uint64_mul(v_a1_592_, v_b1_397_);
v___x_660_ = lean_uint64_shift_right(v_p00_656_, v___x_337_);
v___x_661_ = lean_uint64_land(v_p01_657_, v___x_335_);
v___x_662_ = lean_uint64_add(v___x_660_, v___x_661_);
v___x_663_ = lean_uint64_land(v_p10_658_, v___x_335_);
v_mid_664_ = lean_uint64_add(v___x_662_, v___x_663_);
v___x_665_ = lean_uint64_shift_right(v_p01_657_, v___x_337_);
v___x_666_ = lean_uint64_add(v_p11_659_, v___x_665_);
v___x_667_ = lean_uint64_shift_right(v_p10_658_, v___x_337_);
v___x_668_ = lean_uint64_add(v___x_666_, v___x_667_);
v___x_669_ = lean_uint64_shift_right(v_mid_664_, v___x_337_);
v___x_670_ = lean_uint64_add(v___x_668_, v___x_669_);
v___x_671_ = lean_uint64_land(v_p00_656_, v___x_335_);
v___x_672_ = lean_uint64_shift_left(v_mid_664_, v___x_337_);
v___x_673_ = lean_uint64_add(v___x_671_, v___x_672_);
v_s_674_ = lean_uint64_add(v___x_673_, v_s_582_);
v___x_675_ = lean_uint64_land(v___x_673_, v_s_582_);
v___x_676_ = lean_uint64_lor(v___x_673_, v_s_582_);
v___x_677_ = lean_uint64_complement(v_s_674_);
v___x_678_ = lean_uint64_land(v___x_676_, v___x_677_);
v___x_679_ = lean_uint64_lor(v___x_675_, v___x_678_);
v___x_680_ = lean_uint64_shift_right(v___x_679_, v___x_361_);
v_s_681_ = lean_uint64_add(v_s_674_, v___x_655_);
v___x_682_ = lean_uint64_land(v_s_674_, v___x_655_);
v___x_683_ = lean_uint64_lor(v_s_674_, v___x_655_);
v___x_684_ = lean_uint64_complement(v_s_681_);
v___x_685_ = lean_uint64_land(v___x_683_, v___x_684_);
v___x_686_ = lean_uint64_lor(v___x_682_, v___x_685_);
v___x_687_ = lean_uint64_shift_right(v___x_686_, v___x_361_);
v___x_688_ = lean_uint64_add(v___x_670_, v___x_680_);
v___x_689_ = lean_uint64_add(v___x_688_, v___x_687_);
v_p00_690_ = lean_uint64_mul(v_a0_591_, v_b0_427_);
v_p01_691_ = lean_uint64_mul(v_a0_591_, v_b1_428_);
v_p10_692_ = lean_uint64_mul(v_a1_592_, v_b0_427_);
v_p11_693_ = lean_uint64_mul(v_a1_592_, v_b1_428_);
v___x_694_ = lean_uint64_shift_right(v_p00_690_, v___x_337_);
v___x_695_ = lean_uint64_land(v_p01_691_, v___x_335_);
v___x_696_ = lean_uint64_add(v___x_694_, v___x_695_);
v___x_697_ = lean_uint64_land(v_p10_692_, v___x_335_);
v_mid_698_ = lean_uint64_add(v___x_696_, v___x_697_);
v___x_699_ = lean_uint64_shift_right(v_p01_691_, v___x_337_);
v___x_700_ = lean_uint64_add(v_p11_693_, v___x_699_);
v___x_701_ = lean_uint64_shift_right(v_p10_692_, v___x_337_);
v___x_702_ = lean_uint64_add(v___x_700_, v___x_701_);
v___x_703_ = lean_uint64_shift_right(v_mid_698_, v___x_337_);
v___x_704_ = lean_uint64_add(v___x_702_, v___x_703_);
v___x_705_ = lean_uint64_land(v_p00_690_, v___x_335_);
v___x_706_ = lean_uint64_shift_left(v_mid_698_, v___x_337_);
v___x_707_ = lean_uint64_add(v___x_705_, v___x_706_);
v_s_708_ = lean_uint64_add(v___x_707_, v___x_590_);
v___x_709_ = lean_uint64_land(v___x_707_, v___x_590_);
v___x_710_ = lean_uint64_lor(v___x_707_, v___x_590_);
v___x_711_ = lean_uint64_complement(v_s_708_);
v___x_712_ = lean_uint64_land(v___x_710_, v___x_711_);
v___x_713_ = lean_uint64_lor(v___x_709_, v___x_712_);
v___x_714_ = lean_uint64_shift_right(v___x_713_, v___x_361_);
v_s_715_ = lean_uint64_add(v_s_708_, v___x_689_);
v___x_716_ = lean_uint64_land(v_s_708_, v___x_689_);
v___x_717_ = lean_uint64_lor(v_s_708_, v___x_689_);
v___x_718_ = lean_uint64_complement(v_s_715_);
v___x_719_ = lean_uint64_land(v___x_717_, v___x_718_);
v___x_720_ = lean_uint64_lor(v___x_716_, v___x_719_);
v___x_721_ = lean_uint64_shift_right(v___x_720_, v___x_361_);
v___x_722_ = lean_uint64_add(v___x_704_, v___x_714_);
v___x_723_ = lean_uint64_add(v___x_722_, v___x_721_);
v_a0_724_ = lean_uint64_land(v_a3_327_, v___x_335_);
v_a1_725_ = lean_uint64_shift_right(v_a3_327_, v___x_337_);
v_p00_726_ = lean_uint64_mul(v_a0_724_, v_b0_339_);
v_p01_727_ = lean_uint64_mul(v_a0_724_, v_b1_340_);
v_p10_728_ = lean_uint64_mul(v_a1_725_, v_b0_339_);
v_p11_729_ = lean_uint64_mul(v_a1_725_, v_b1_340_);
v___x_730_ = lean_uint64_shift_right(v_p00_726_, v___x_337_);
v___x_731_ = lean_uint64_land(v_p01_727_, v___x_335_);
v___x_732_ = lean_uint64_add(v___x_730_, v___x_731_);
v___x_733_ = lean_uint64_land(v_p10_728_, v___x_335_);
v_mid_734_ = lean_uint64_add(v___x_732_, v___x_733_);
v___x_735_ = lean_uint64_shift_right(v_p01_727_, v___x_337_);
v___x_736_ = lean_uint64_add(v_p11_729_, v___x_735_);
v___x_737_ = lean_uint64_shift_right(v_p10_728_, v___x_337_);
v___x_738_ = lean_uint64_add(v___x_736_, v___x_737_);
v___x_739_ = lean_uint64_shift_right(v_mid_734_, v___x_337_);
v___x_740_ = lean_uint64_add(v___x_738_, v___x_739_);
v___x_741_ = lean_uint64_land(v_p00_726_, v___x_335_);
v___x_742_ = lean_uint64_shift_left(v_mid_734_, v___x_337_);
v___x_743_ = lean_uint64_add(v___x_741_, v___x_742_);
v_s_744_ = lean_uint64_add(v___x_743_, v_s_647_);
v___x_745_ = lean_uint64_land(v___x_743_, v_s_647_);
v___x_746_ = lean_uint64_lor(v___x_743_, v_s_647_);
v___x_747_ = lean_uint64_complement(v_s_744_);
v___x_748_ = lean_uint64_land(v___x_746_, v___x_747_);
v___x_749_ = lean_uint64_lor(v___x_745_, v___x_748_);
v___x_750_ = lean_uint64_shift_right(v___x_749_, v___x_361_);
v___x_751_ = lean_uint64_land(v_s_744_, v___x_747_);
v___x_752_ = lean_uint64_shift_right(v___x_751_, v___x_361_);
v___x_753_ = lean_uint64_add(v___x_740_, v___x_750_);
v___x_754_ = lean_uint64_add(v___x_753_, v___x_752_);
v_p00_755_ = lean_uint64_mul(v_a0_724_, v_b0_365_);
v_p01_756_ = lean_uint64_mul(v_a0_724_, v_b1_366_);
v_p10_757_ = lean_uint64_mul(v_a1_725_, v_b0_365_);
v_p11_758_ = lean_uint64_mul(v_a1_725_, v_b1_366_);
v___x_759_ = lean_uint64_shift_right(v_p00_755_, v___x_337_);
v___x_760_ = lean_uint64_land(v_p01_756_, v___x_335_);
v___x_761_ = lean_uint64_add(v___x_759_, v___x_760_);
v___x_762_ = lean_uint64_land(v_p10_757_, v___x_335_);
v_mid_763_ = lean_uint64_add(v___x_761_, v___x_762_);
v___x_764_ = lean_uint64_shift_right(v_p01_756_, v___x_337_);
v___x_765_ = lean_uint64_add(v_p11_758_, v___x_764_);
v___x_766_ = lean_uint64_shift_right(v_p10_757_, v___x_337_);
v___x_767_ = lean_uint64_add(v___x_765_, v___x_766_);
v___x_768_ = lean_uint64_shift_right(v_mid_763_, v___x_337_);
v___x_769_ = lean_uint64_add(v___x_767_, v___x_768_);
v___x_770_ = lean_uint64_land(v_p00_755_, v___x_335_);
v___x_771_ = lean_uint64_shift_left(v_mid_763_, v___x_337_);
v___x_772_ = lean_uint64_add(v___x_770_, v___x_771_);
v_s_773_ = lean_uint64_add(v___x_772_, v_s_681_);
v___x_774_ = lean_uint64_land(v___x_772_, v_s_681_);
v___x_775_ = lean_uint64_lor(v___x_772_, v_s_681_);
v___x_776_ = lean_uint64_complement(v_s_773_);
v___x_777_ = lean_uint64_land(v___x_775_, v___x_776_);
v___x_778_ = lean_uint64_lor(v___x_774_, v___x_777_);
v___x_779_ = lean_uint64_shift_right(v___x_778_, v___x_361_);
v_s_780_ = lean_uint64_add(v_s_773_, v___x_754_);
v___x_781_ = lean_uint64_land(v_s_773_, v___x_754_);
v___x_782_ = lean_uint64_lor(v_s_773_, v___x_754_);
v___x_783_ = lean_uint64_complement(v_s_780_);
v___x_784_ = lean_uint64_land(v___x_782_, v___x_783_);
v___x_785_ = lean_uint64_lor(v___x_781_, v___x_784_);
v___x_786_ = lean_uint64_shift_right(v___x_785_, v___x_361_);
v___x_787_ = lean_uint64_add(v___x_769_, v___x_779_);
v___x_788_ = lean_uint64_add(v___x_787_, v___x_786_);
v_p00_789_ = lean_uint64_mul(v_a0_724_, v_b0_396_);
v_p01_790_ = lean_uint64_mul(v_a0_724_, v_b1_397_);
v_p10_791_ = lean_uint64_mul(v_a1_725_, v_b0_396_);
v_p11_792_ = lean_uint64_mul(v_a1_725_, v_b1_397_);
v___x_793_ = lean_uint64_shift_right(v_p00_789_, v___x_337_);
v___x_794_ = lean_uint64_land(v_p01_790_, v___x_335_);
v___x_795_ = lean_uint64_add(v___x_793_, v___x_794_);
v___x_796_ = lean_uint64_land(v_p10_791_, v___x_335_);
v_mid_797_ = lean_uint64_add(v___x_795_, v___x_796_);
v___x_798_ = lean_uint64_shift_right(v_p01_790_, v___x_337_);
v___x_799_ = lean_uint64_add(v_p11_792_, v___x_798_);
v___x_800_ = lean_uint64_shift_right(v_p10_791_, v___x_337_);
v___x_801_ = lean_uint64_add(v___x_799_, v___x_800_);
v___x_802_ = lean_uint64_shift_right(v_mid_797_, v___x_337_);
v___x_803_ = lean_uint64_add(v___x_801_, v___x_802_);
v___x_804_ = lean_uint64_land(v_p00_789_, v___x_335_);
v___x_805_ = lean_uint64_shift_left(v_mid_797_, v___x_337_);
v___x_806_ = lean_uint64_add(v___x_804_, v___x_805_);
v_s_807_ = lean_uint64_add(v___x_806_, v_s_715_);
v___x_808_ = lean_uint64_land(v___x_806_, v_s_715_);
v___x_809_ = lean_uint64_lor(v___x_806_, v_s_715_);
v___x_810_ = lean_uint64_complement(v_s_807_);
v___x_811_ = lean_uint64_land(v___x_809_, v___x_810_);
v___x_812_ = lean_uint64_lor(v___x_808_, v___x_811_);
v___x_813_ = lean_uint64_shift_right(v___x_812_, v___x_361_);
v_s_814_ = lean_uint64_add(v_s_807_, v___x_788_);
v___x_815_ = lean_uint64_land(v_s_807_, v___x_788_);
v___x_816_ = lean_uint64_lor(v_s_807_, v___x_788_);
v___x_817_ = lean_uint64_complement(v_s_814_);
v___x_818_ = lean_uint64_land(v___x_816_, v___x_817_);
v___x_819_ = lean_uint64_lor(v___x_815_, v___x_818_);
v___x_820_ = lean_uint64_shift_right(v___x_819_, v___x_361_);
v___x_821_ = lean_uint64_add(v___x_803_, v___x_813_);
v___x_822_ = lean_uint64_add(v___x_821_, v___x_820_);
v_p00_823_ = lean_uint64_mul(v_a0_724_, v_b0_427_);
v_p01_824_ = lean_uint64_mul(v_a0_724_, v_b1_428_);
v_p10_825_ = lean_uint64_mul(v_a1_725_, v_b0_427_);
v_p11_826_ = lean_uint64_mul(v_a1_725_, v_b1_428_);
v___x_827_ = lean_uint64_shift_right(v_p00_823_, v___x_337_);
v___x_828_ = lean_uint64_land(v_p01_824_, v___x_335_);
v___x_829_ = lean_uint64_add(v___x_827_, v___x_828_);
v___x_830_ = lean_uint64_land(v_p10_825_, v___x_335_);
v_mid_831_ = lean_uint64_add(v___x_829_, v___x_830_);
v___x_832_ = lean_uint64_shift_right(v_p01_824_, v___x_337_);
v___x_833_ = lean_uint64_add(v_p11_826_, v___x_832_);
v___x_834_ = lean_uint64_shift_right(v_p10_825_, v___x_337_);
v___x_835_ = lean_uint64_add(v___x_833_, v___x_834_);
v___x_836_ = lean_uint64_shift_right(v_mid_831_, v___x_337_);
v___x_837_ = lean_uint64_add(v___x_835_, v___x_836_);
v___x_838_ = lean_uint64_land(v_p00_823_, v___x_335_);
v___x_839_ = lean_uint64_shift_left(v_mid_831_, v___x_337_);
v___x_840_ = lean_uint64_add(v___x_838_, v___x_839_);
v_s_841_ = lean_uint64_add(v___x_840_, v___x_723_);
v___x_842_ = lean_uint64_land(v___x_840_, v___x_723_);
v___x_843_ = lean_uint64_lor(v___x_840_, v___x_723_);
v___x_844_ = lean_uint64_complement(v_s_841_);
v___x_845_ = lean_uint64_land(v___x_843_, v___x_844_);
v___x_846_ = lean_uint64_lor(v___x_842_, v___x_845_);
v___x_847_ = lean_uint64_shift_right(v___x_846_, v___x_361_);
v_s_848_ = lean_uint64_add(v_s_841_, v___x_822_);
v___x_849_ = lean_uint64_land(v_s_841_, v___x_822_);
v___x_850_ = lean_uint64_lor(v_s_841_, v___x_822_);
v___x_851_ = lean_uint64_complement(v_s_848_);
v___x_852_ = lean_uint64_land(v___x_850_, v___x_851_);
v___x_853_ = lean_uint64_lor(v___x_849_, v___x_852_);
v___x_854_ = lean_uint64_shift_right(v___x_853_, v___x_361_);
v___x_855_ = lean_uint64_add(v___x_837_, v___x_847_);
v___x_856_ = lean_uint64_add(v___x_855_, v___x_854_);
v_a0_857_ = lean_uint64_land(v_s_780_, v___x_335_);
v_a1_858_ = lean_uint64_shift_right(v_s_780_, v___x_337_);
v_b0_859_ = 977ULL;
v_p00_860_ = lean_uint64_mul(v_a0_857_, v_b0_859_);
v_p10_861_ = lean_uint64_mul(v_a1_858_, v_b0_859_);
v___x_862_ = lean_uint64_shift_right(v_p00_860_, v___x_337_);
v___x_863_ = lean_uint64_land(v_a0_857_, v___x_335_);
v___x_864_ = lean_uint64_add(v___x_862_, v___x_863_);
v___x_865_ = lean_uint64_land(v_p10_861_, v___x_335_);
v_mid_866_ = lean_uint64_add(v___x_864_, v___x_865_);
v___x_867_ = lean_uint64_shift_right(v_a0_857_, v___x_337_);
v___x_868_ = lean_uint64_add(v_a1_858_, v___x_867_);
v___x_869_ = lean_uint64_shift_right(v_p10_861_, v___x_337_);
v___x_870_ = lean_uint64_add(v___x_868_, v___x_869_);
v___x_871_ = lean_uint64_shift_right(v_mid_866_, v___x_337_);
v___x_872_ = lean_uint64_add(v___x_870_, v___x_871_);
v___x_873_ = lean_uint64_land(v_p00_860_, v___x_335_);
v___x_874_ = lean_uint64_shift_left(v_mid_866_, v___x_337_);
v___x_875_ = lean_uint64_add(v___x_873_, v___x_874_);
v_s_876_ = lean_uint64_add(v___x_875_, v_s_358_);
v___x_877_ = lean_uint64_land(v___x_875_, v_s_358_);
v___x_878_ = lean_uint64_lor(v___x_875_, v_s_358_);
v___x_879_ = lean_uint64_complement(v_s_876_);
v___x_880_ = lean_uint64_land(v___x_878_, v___x_879_);
v___x_881_ = lean_uint64_lor(v___x_877_, v___x_880_);
v___x_882_ = lean_uint64_shift_right(v___x_881_, v___x_361_);
v___x_883_ = lean_uint64_land(v_s_876_, v___x_879_);
v___x_884_ = lean_uint64_shift_right(v___x_883_, v___x_361_);
v___x_885_ = lean_uint64_add(v___x_872_, v___x_882_);
v___x_886_ = lean_uint64_add(v___x_885_, v___x_884_);
v_a0_887_ = lean_uint64_land(v_s_814_, v___x_335_);
v_a1_888_ = lean_uint64_shift_right(v_s_814_, v___x_337_);
v_p00_889_ = lean_uint64_mul(v_a0_887_, v_b0_859_);
v_p10_890_ = lean_uint64_mul(v_a1_888_, v_b0_859_);
v___x_891_ = lean_uint64_shift_right(v_p00_889_, v___x_337_);
v___x_892_ = lean_uint64_land(v_a0_887_, v___x_335_);
v___x_893_ = lean_uint64_add(v___x_891_, v___x_892_);
v___x_894_ = lean_uint64_land(v_p10_890_, v___x_335_);
v_mid_895_ = lean_uint64_add(v___x_893_, v___x_894_);
v___x_896_ = lean_uint64_shift_right(v_a0_887_, v___x_337_);
v___x_897_ = lean_uint64_add(v_a1_888_, v___x_896_);
v___x_898_ = lean_uint64_shift_right(v_p10_890_, v___x_337_);
v___x_899_ = lean_uint64_add(v___x_897_, v___x_898_);
v___x_900_ = lean_uint64_shift_right(v_mid_895_, v___x_337_);
v___x_901_ = lean_uint64_add(v___x_899_, v___x_900_);
v___x_902_ = lean_uint64_land(v_p00_889_, v___x_335_);
v___x_903_ = lean_uint64_shift_left(v_mid_895_, v___x_337_);
v___x_904_ = lean_uint64_add(v___x_902_, v___x_903_);
v_s_905_ = lean_uint64_add(v___x_904_, v_s_478_);
v___x_906_ = lean_uint64_land(v___x_904_, v_s_478_);
v___x_907_ = lean_uint64_lor(v___x_904_, v_s_478_);
v___x_908_ = lean_uint64_complement(v_s_905_);
v___x_909_ = lean_uint64_land(v___x_907_, v___x_908_);
v___x_910_ = lean_uint64_lor(v___x_906_, v___x_909_);
v___x_911_ = lean_uint64_shift_right(v___x_910_, v___x_361_);
v_s_912_ = lean_uint64_add(v_s_905_, v___x_886_);
v___x_913_ = lean_uint64_land(v_s_905_, v___x_886_);
v___x_914_ = lean_uint64_lor(v_s_905_, v___x_886_);
v___x_915_ = lean_uint64_complement(v_s_912_);
v___x_916_ = lean_uint64_land(v___x_914_, v___x_915_);
v___x_917_ = lean_uint64_lor(v___x_913_, v___x_916_);
v___x_918_ = lean_uint64_shift_right(v___x_917_, v___x_361_);
v___x_919_ = lean_uint64_add(v___x_901_, v___x_911_);
v___x_920_ = lean_uint64_add(v___x_919_, v___x_918_);
v_a0_921_ = lean_uint64_land(v_s_848_, v___x_335_);
v_a1_922_ = lean_uint64_shift_right(v_s_848_, v___x_337_);
v_p00_923_ = lean_uint64_mul(v_a0_921_, v_b0_859_);
v_p10_924_ = lean_uint64_mul(v_a1_922_, v_b0_859_);
v___x_925_ = lean_uint64_shift_right(v_p00_923_, v___x_337_);
v___x_926_ = lean_uint64_land(v_a0_921_, v___x_335_);
v___x_927_ = lean_uint64_add(v___x_925_, v___x_926_);
v___x_928_ = lean_uint64_land(v_p10_924_, v___x_335_);
v_mid_929_ = lean_uint64_add(v___x_927_, v___x_928_);
v___x_930_ = lean_uint64_shift_right(v_a0_921_, v___x_337_);
v___x_931_ = lean_uint64_add(v_a1_922_, v___x_930_);
v___x_932_ = lean_uint64_shift_right(v_p10_924_, v___x_337_);
v___x_933_ = lean_uint64_add(v___x_931_, v___x_932_);
v___x_934_ = lean_uint64_shift_right(v_mid_929_, v___x_337_);
v___x_935_ = lean_uint64_add(v___x_933_, v___x_934_);
v___x_936_ = lean_uint64_land(v_p00_923_, v___x_335_);
v___x_937_ = lean_uint64_shift_left(v_mid_929_, v___x_337_);
v___x_938_ = lean_uint64_add(v___x_936_, v___x_937_);
v_s_939_ = lean_uint64_add(v___x_938_, v_s_611_);
v___x_940_ = lean_uint64_land(v___x_938_, v_s_611_);
v___x_941_ = lean_uint64_lor(v___x_938_, v_s_611_);
v___x_942_ = lean_uint64_complement(v_s_939_);
v___x_943_ = lean_uint64_land(v___x_941_, v___x_942_);
v___x_944_ = lean_uint64_lor(v___x_940_, v___x_943_);
v___x_945_ = lean_uint64_shift_right(v___x_944_, v___x_361_);
v_s_946_ = lean_uint64_add(v_s_939_, v___x_920_);
v___x_947_ = lean_uint64_land(v_s_939_, v___x_920_);
v___x_948_ = lean_uint64_lor(v_s_939_, v___x_920_);
v___x_949_ = lean_uint64_complement(v_s_946_);
v___x_950_ = lean_uint64_land(v___x_948_, v___x_949_);
v___x_951_ = lean_uint64_lor(v___x_947_, v___x_950_);
v___x_952_ = lean_uint64_shift_right(v___x_951_, v___x_361_);
v___x_953_ = lean_uint64_add(v___x_935_, v___x_945_);
v___x_954_ = lean_uint64_add(v___x_953_, v___x_952_);
v_a0_955_ = lean_uint64_land(v___x_856_, v___x_335_);
v_a1_956_ = lean_uint64_shift_right(v___x_856_, v___x_337_);
v_p00_957_ = lean_uint64_mul(v_a0_955_, v_b0_859_);
v_p10_958_ = lean_uint64_mul(v_a1_956_, v_b0_859_);
v___x_959_ = lean_uint64_shift_right(v_p00_957_, v___x_337_);
v___x_960_ = lean_uint64_land(v_a0_955_, v___x_335_);
v___x_961_ = lean_uint64_add(v___x_959_, v___x_960_);
v___x_962_ = lean_uint64_land(v_p10_958_, v___x_335_);
v_mid_963_ = lean_uint64_add(v___x_961_, v___x_962_);
v___x_964_ = lean_uint64_shift_right(v_a0_955_, v___x_337_);
v___x_965_ = lean_uint64_add(v_a1_956_, v___x_964_);
v___x_966_ = lean_uint64_shift_right(v_p10_958_, v___x_337_);
v___x_967_ = lean_uint64_add(v___x_965_, v___x_966_);
v___x_968_ = lean_uint64_shift_right(v_mid_963_, v___x_337_);
v___x_969_ = lean_uint64_add(v___x_967_, v___x_968_);
v___x_970_ = lean_uint64_land(v_p00_957_, v___x_335_);
v___x_971_ = lean_uint64_shift_left(v_mid_963_, v___x_337_);
v___x_972_ = lean_uint64_add(v___x_970_, v___x_971_);
v_s_973_ = lean_uint64_add(v___x_972_, v_s_744_);
v___x_974_ = lean_uint64_land(v___x_972_, v_s_744_);
v___x_975_ = lean_uint64_lor(v___x_972_, v_s_744_);
v___x_976_ = lean_uint64_complement(v_s_973_);
v___x_977_ = lean_uint64_land(v___x_975_, v___x_976_);
v___x_978_ = lean_uint64_lor(v___x_974_, v___x_977_);
v___x_979_ = lean_uint64_shift_right(v___x_978_, v___x_361_);
v_s_980_ = lean_uint64_add(v_s_973_, v___x_954_);
v___x_981_ = lean_uint64_land(v_s_973_, v___x_954_);
v___x_982_ = lean_uint64_lor(v_s_973_, v___x_954_);
v___x_983_ = lean_uint64_complement(v_s_980_);
v___x_984_ = lean_uint64_land(v___x_982_, v___x_983_);
v___x_985_ = lean_uint64_lor(v___x_981_, v___x_984_);
v___x_986_ = lean_uint64_shift_right(v___x_985_, v___x_361_);
v___x_987_ = lean_uint64_add(v___x_969_, v___x_979_);
v___x_988_ = lean_uint64_add(v___x_987_, v___x_986_);
v_a0_989_ = lean_uint64_land(v___x_988_, v___x_335_);
v_a1_990_ = lean_uint64_shift_right(v___x_988_, v___x_337_);
v_p00_991_ = lean_uint64_mul(v_a0_989_, v_b0_859_);
v_p10_992_ = lean_uint64_mul(v_a1_990_, v_b0_859_);
v___x_993_ = lean_uint64_shift_right(v_p00_991_, v___x_337_);
v___x_994_ = lean_uint64_land(v_a0_989_, v___x_335_);
v___x_995_ = lean_uint64_add(v___x_993_, v___x_994_);
v___x_996_ = lean_uint64_land(v_p10_992_, v___x_335_);
v_mid_997_ = lean_uint64_add(v___x_995_, v___x_996_);
v___x_998_ = lean_uint64_shift_right(v_a0_989_, v___x_337_);
v___x_999_ = lean_uint64_add(v_a1_990_, v___x_998_);
v___x_1000_ = lean_uint64_shift_right(v_p10_992_, v___x_337_);
v___x_1001_ = lean_uint64_add(v___x_999_, v___x_1000_);
v___x_1002_ = lean_uint64_shift_right(v_mid_997_, v___x_337_);
v___x_1003_ = lean_uint64_add(v___x_1001_, v___x_1002_);
v___x_1004_ = lean_uint64_land(v_p00_991_, v___x_335_);
v___x_1005_ = lean_uint64_shift_left(v_mid_997_, v___x_337_);
v___x_1006_ = lean_uint64_add(v___x_1004_, v___x_1005_);
v_s_1007_ = lean_uint64_add(v_s_876_, v___x_1006_);
v___x_1008_ = lean_uint64_land(v_s_876_, v___x_1006_);
v___x_1009_ = lean_uint64_lor(v_s_876_, v___x_1006_);
v___x_1010_ = lean_uint64_complement(v_s_1007_);
v___x_1011_ = lean_uint64_land(v___x_1009_, v___x_1010_);
v___x_1012_ = lean_uint64_lor(v___x_1008_, v___x_1011_);
v___x_1013_ = lean_uint64_shift_right(v___x_1012_, v___x_361_);
v___x_1014_ = lean_uint64_add(v_s_912_, v___x_1003_);
v_s_1015_ = lean_uint64_add(v___x_1014_, v___x_1013_);
v___x_1016_ = lean_uint64_land(v_s_912_, v___x_1003_);
v___x_1017_ = lean_uint64_lor(v_s_912_, v___x_1003_);
v___x_1018_ = lean_uint64_complement(v_s_1015_);
v___x_1019_ = lean_uint64_land(v___x_1017_, v___x_1018_);
v___x_1020_ = lean_uint64_lor(v___x_1016_, v___x_1019_);
v___x_1021_ = lean_uint64_shift_right(v___x_1020_, v___x_361_);
v_s_1022_ = lean_uint64_add(v_s_946_, v___x_1021_);
v___x_1023_ = lean_uint64_complement(v_s_1022_);
v___x_1024_ = lean_uint64_land(v_s_946_, v___x_1023_);
v___x_1025_ = lean_uint64_shift_right(v___x_1024_, v___x_361_);
v_s_1026_ = lean_uint64_add(v_s_980_, v___x_1025_);
v___x_1027_ = lean_uint64_complement(v_s_1026_);
v___x_1028_ = lean_uint64_land(v_s_980_, v___x_1027_);
v___x_1029_ = lean_uint64_shift_right(v___x_1028_, v___x_361_);
v___x_1030_ = 4294968273ULL;
v___x_1031_ = 0ULL;
v___x_1032_ = lean_uint64_sub(v___x_1031_, v___x_1029_);
v___x_1033_ = lean_uint64_land(v___x_1030_, v___x_1032_);
v_s_1034_ = lean_uint64_add(v_s_1007_, v___x_1033_);
v___x_1035_ = lean_uint64_land(v_s_1007_, v___x_1033_);
v___x_1036_ = lean_uint64_lor(v_s_1007_, v___x_1033_);
v___x_1037_ = lean_uint64_complement(v_s_1034_);
v___x_1038_ = lean_uint64_land(v___x_1036_, v___x_1037_);
v___x_1039_ = lean_uint64_lor(v___x_1035_, v___x_1038_);
v___x_1040_ = lean_uint64_shift_right(v___x_1039_, v___x_361_);
v_s_1041_ = lean_uint64_add(v_s_1015_, v___x_1040_);
v___x_1042_ = lean_uint64_complement(v_s_1041_);
v___x_1043_ = lean_uint64_land(v_s_1015_, v___x_1042_);
v___x_1044_ = lean_uint64_shift_right(v___x_1043_, v___x_361_);
v_s_1045_ = lean_uint64_add(v_s_1022_, v___x_1044_);
v___x_1046_ = lean_uint64_complement(v_s_1045_);
v___x_1047_ = lean_uint64_land(v_s_1022_, v___x_1046_);
v___x_1048_ = lean_uint64_shift_right(v___x_1047_, v___x_361_);
v_s_1049_ = lean_uint64_add(v_s_1026_, v___x_1048_);
v_s_1050_ = lean_uint64_add(v_s_1034_, v___x_1030_);
v___x_1051_ = lean_uint64_land(v_s_1034_, v___x_1030_);
v___x_1052_ = lean_uint64_lor(v_s_1034_, v___x_1030_);
v___x_1053_ = lean_uint64_complement(v_s_1050_);
v___x_1054_ = lean_uint64_land(v___x_1052_, v___x_1053_);
v___x_1055_ = lean_uint64_lor(v___x_1051_, v___x_1054_);
v___x_1056_ = lean_uint64_shift_right(v___x_1055_, v___x_361_);
v_s_1057_ = lean_uint64_add(v_s_1041_, v___x_1056_);
v___x_1058_ = lean_uint64_complement(v_s_1057_);
v___x_1059_ = lean_uint64_land(v_s_1041_, v___x_1058_);
v___x_1060_ = lean_uint64_shift_right(v___x_1059_, v___x_361_);
v_s_1061_ = lean_uint64_add(v_s_1045_, v___x_1060_);
v___x_1062_ = lean_uint64_complement(v_s_1061_);
v___x_1063_ = lean_uint64_land(v_s_1045_, v___x_1062_);
v___x_1064_ = lean_uint64_shift_right(v___x_1063_, v___x_361_);
v_s_1065_ = lean_uint64_add(v_s_1049_, v___x_1064_);
v___x_1066_ = lean_uint64_complement(v_s_1065_);
v___x_1067_ = lean_uint64_land(v_s_1049_, v___x_1066_);
v___x_1068_ = lean_uint64_shift_right(v___x_1067_, v___x_361_);
v_m_1069_ = lean_uint64_sub(v___x_1031_, v___x_1068_);
v___x_1070_ = lean_uint64_land(v_s_1050_, v_m_1069_);
v___x_1071_ = lean_uint64_complement(v_m_1069_);
v___x_1072_ = lean_uint64_land(v_s_1034_, v___x_1071_);
v___x_1073_ = lean_uint64_lor(v___x_1070_, v___x_1072_);
v___x_1074_ = lean_uint64_land(v_s_1057_, v_m_1069_);
v___x_1075_ = lean_uint64_land(v_s_1041_, v___x_1071_);
v___x_1076_ = lean_uint64_lor(v___x_1074_, v___x_1075_);
v___x_1077_ = lean_uint64_land(v_s_1061_, v_m_1069_);
v___x_1078_ = lean_uint64_land(v_s_1045_, v___x_1071_);
v___x_1079_ = lean_uint64_lor(v___x_1077_, v___x_1078_);
v___x_1080_ = lean_uint64_land(v_s_1065_, v_m_1069_);
v___x_1081_ = lean_uint64_land(v_s_1049_, v___x_1071_);
v___x_1082_ = lean_uint64_lor(v___x_1080_, v___x_1081_);
if (v_isShared_334_ == 0)
{
v___x_1084_ = v___x_333_;
goto v_reusejp_1083_;
}
else
{
lean_object* v_reuseFailAlloc_1085_; 
v_reuseFailAlloc_1085_ = lean_alloc_ctor(0, 0, 32);
v___x_1084_ = v_reuseFailAlloc_1085_;
goto v_reusejp_1083_;
}
v_reusejp_1083_:
{
lean_ctor_set_uint64(v___x_1084_, 0, v___x_1073_);
lean_ctor_set_uint64(v___x_1084_, 8, v___x_1076_);
lean_ctor_set_uint64(v___x_1084_, 16, v___x_1079_);
lean_ctor_set_uint64(v___x_1084_, 24, v___x_1082_);
return v___x_1084_;
}
}
}
}
LEAN_EXPORT lean_object* l_SecpCt_Fe_mul___boxed(lean_object* v_a_1087_, lean_object* v_b_1088_){
_start:
{
lean_object* v_res_1089_; 
v_res_1089_ = l_SecpCt_Fe_mul(v_a_1087_, v_b_1088_);
lean_dec_ref(v_a_1087_);
return v_res_1089_;
}
}
LEAN_EXPORT lean_object* l_SecpCt_Fe_sqr(lean_object* v_a_1090_){
_start:
{
lean_object* v___x_1091_; 
lean_inc_ref(v_a_1090_);
v___x_1091_ = l_SecpCt_Fe_mul(v_a_1090_, v_a_1090_);
lean_dec_ref(v_a_1090_);
return v___x_1091_;
}
}
LEAN_EXPORT lean_object* l_SecpCt_Fe_add(lean_object* v_a_1092_, lean_object* v_b_1093_){
_start:
{
uint64_t v_a0_1094_; uint64_t v_a1_1095_; uint64_t v_a2_1096_; uint64_t v_a3_1097_; uint64_t v_a0_1098_; uint64_t v_a1_1099_; uint64_t v_a2_1100_; uint64_t v_a3_1101_; lean_object* v___x_1103_; uint8_t v_isShared_1104_; uint8_t v_isSharedCheck_1193_; 
v_a0_1094_ = lean_ctor_get_uint64(v_a_1092_, 0);
v_a1_1095_ = lean_ctor_get_uint64(v_a_1092_, 8);
v_a2_1096_ = lean_ctor_get_uint64(v_a_1092_, 16);
v_a3_1097_ = lean_ctor_get_uint64(v_a_1092_, 24);
v_a0_1098_ = lean_ctor_get_uint64(v_b_1093_, 0);
v_a1_1099_ = lean_ctor_get_uint64(v_b_1093_, 8);
v_a2_1100_ = lean_ctor_get_uint64(v_b_1093_, 16);
v_a3_1101_ = lean_ctor_get_uint64(v_b_1093_, 24);
v_isSharedCheck_1193_ = !lean_is_exclusive(v_b_1093_);
if (v_isSharedCheck_1193_ == 0)
{
v___x_1103_ = v_b_1093_;
v_isShared_1104_ = v_isSharedCheck_1193_;
goto v_resetjp_1102_;
}
else
{
lean_dec(v_b_1093_);
v___x_1103_ = lean_box(0);
v_isShared_1104_ = v_isSharedCheck_1193_;
goto v_resetjp_1102_;
}
v_resetjp_1102_:
{
uint64_t v_s_1105_; uint64_t v___x_1106_; uint64_t v___x_1107_; uint64_t v___x_1108_; uint64_t v___x_1109_; uint64_t v___x_1110_; uint64_t v___x_1111_; uint64_t v___x_1112_; uint64_t v___x_1113_; uint64_t v_s_1114_; uint64_t v___x_1115_; uint64_t v___x_1116_; uint64_t v___x_1117_; uint64_t v___x_1118_; uint64_t v___x_1119_; uint64_t v___x_1120_; uint64_t v___x_1121_; uint64_t v_s_1122_; uint64_t v___x_1123_; uint64_t v___x_1124_; uint64_t v___x_1125_; uint64_t v___x_1126_; uint64_t v___x_1127_; uint64_t v___x_1128_; uint64_t v___x_1129_; uint64_t v_s_1130_; uint64_t v___x_1131_; uint64_t v___x_1132_; uint64_t v___x_1133_; uint64_t v___x_1134_; uint64_t v___x_1135_; uint64_t v___x_1136_; uint64_t v___x_1137_; uint64_t v___x_1138_; uint64_t v___x_1139_; uint64_t v___x_1140_; uint64_t v_s_1141_; uint64_t v___x_1142_; uint64_t v___x_1143_; uint64_t v___x_1144_; uint64_t v___x_1145_; uint64_t v___x_1146_; uint64_t v___x_1147_; uint64_t v_s_1148_; uint64_t v___x_1149_; uint64_t v___x_1150_; uint64_t v___x_1151_; uint64_t v_s_1152_; uint64_t v___x_1153_; uint64_t v___x_1154_; uint64_t v___x_1155_; uint64_t v_s_1156_; uint64_t v_s_1157_; uint64_t v___x_1158_; uint64_t v___x_1159_; uint64_t v___x_1160_; uint64_t v___x_1161_; uint64_t v___x_1162_; uint64_t v___x_1163_; uint64_t v_s_1164_; uint64_t v___x_1165_; uint64_t v___x_1166_; uint64_t v___x_1167_; uint64_t v_s_1168_; uint64_t v___x_1169_; uint64_t v___x_1170_; uint64_t v___x_1171_; uint64_t v_s_1172_; uint64_t v___x_1173_; uint64_t v___x_1174_; uint64_t v___x_1175_; uint64_t v_m_1176_; uint64_t v___x_1177_; uint64_t v___x_1178_; uint64_t v___x_1179_; uint64_t v___x_1180_; uint64_t v___x_1181_; uint64_t v___x_1182_; uint64_t v___x_1183_; uint64_t v___x_1184_; uint64_t v___x_1185_; uint64_t v___x_1186_; uint64_t v___x_1187_; uint64_t v___x_1188_; uint64_t v___x_1189_; lean_object* v___x_1191_; 
v_s_1105_ = lean_uint64_add(v_a0_1094_, v_a0_1098_);
v___x_1106_ = lean_uint64_land(v_a0_1094_, v_a0_1098_);
v___x_1107_ = lean_uint64_lor(v_a0_1094_, v_a0_1098_);
v___x_1108_ = lean_uint64_complement(v_s_1105_);
v___x_1109_ = lean_uint64_land(v___x_1107_, v___x_1108_);
v___x_1110_ = lean_uint64_lor(v___x_1106_, v___x_1109_);
v___x_1111_ = 63ULL;
v___x_1112_ = lean_uint64_shift_right(v___x_1110_, v___x_1111_);
v___x_1113_ = lean_uint64_add(v_a1_1095_, v_a1_1099_);
v_s_1114_ = lean_uint64_add(v___x_1113_, v___x_1112_);
v___x_1115_ = lean_uint64_land(v_a1_1095_, v_a1_1099_);
v___x_1116_ = lean_uint64_lor(v_a1_1095_, v_a1_1099_);
v___x_1117_ = lean_uint64_complement(v_s_1114_);
v___x_1118_ = lean_uint64_land(v___x_1116_, v___x_1117_);
v___x_1119_ = lean_uint64_lor(v___x_1115_, v___x_1118_);
v___x_1120_ = lean_uint64_shift_right(v___x_1119_, v___x_1111_);
v___x_1121_ = lean_uint64_add(v_a2_1096_, v_a2_1100_);
v_s_1122_ = lean_uint64_add(v___x_1121_, v___x_1120_);
v___x_1123_ = lean_uint64_land(v_a2_1096_, v_a2_1100_);
v___x_1124_ = lean_uint64_lor(v_a2_1096_, v_a2_1100_);
v___x_1125_ = lean_uint64_complement(v_s_1122_);
v___x_1126_ = lean_uint64_land(v___x_1124_, v___x_1125_);
v___x_1127_ = lean_uint64_lor(v___x_1123_, v___x_1126_);
v___x_1128_ = lean_uint64_shift_right(v___x_1127_, v___x_1111_);
v___x_1129_ = lean_uint64_add(v_a3_1097_, v_a3_1101_);
v_s_1130_ = lean_uint64_add(v___x_1129_, v___x_1128_);
v___x_1131_ = lean_uint64_land(v_a3_1097_, v_a3_1101_);
v___x_1132_ = lean_uint64_lor(v_a3_1097_, v_a3_1101_);
v___x_1133_ = lean_uint64_complement(v_s_1130_);
v___x_1134_ = lean_uint64_land(v___x_1132_, v___x_1133_);
v___x_1135_ = lean_uint64_lor(v___x_1131_, v___x_1134_);
v___x_1136_ = lean_uint64_shift_right(v___x_1135_, v___x_1111_);
v___x_1137_ = 4294968273ULL;
v___x_1138_ = 0ULL;
v___x_1139_ = lean_uint64_sub(v___x_1138_, v___x_1136_);
v___x_1140_ = lean_uint64_land(v___x_1137_, v___x_1139_);
v_s_1141_ = lean_uint64_add(v_s_1105_, v___x_1140_);
v___x_1142_ = lean_uint64_land(v_s_1105_, v___x_1140_);
v___x_1143_ = lean_uint64_lor(v_s_1105_, v___x_1140_);
v___x_1144_ = lean_uint64_complement(v_s_1141_);
v___x_1145_ = lean_uint64_land(v___x_1143_, v___x_1144_);
v___x_1146_ = lean_uint64_lor(v___x_1142_, v___x_1145_);
v___x_1147_ = lean_uint64_shift_right(v___x_1146_, v___x_1111_);
v_s_1148_ = lean_uint64_add(v_s_1114_, v___x_1147_);
v___x_1149_ = lean_uint64_complement(v_s_1148_);
v___x_1150_ = lean_uint64_land(v_s_1114_, v___x_1149_);
v___x_1151_ = lean_uint64_shift_right(v___x_1150_, v___x_1111_);
v_s_1152_ = lean_uint64_add(v_s_1122_, v___x_1151_);
v___x_1153_ = lean_uint64_complement(v_s_1152_);
v___x_1154_ = lean_uint64_land(v_s_1122_, v___x_1153_);
v___x_1155_ = lean_uint64_shift_right(v___x_1154_, v___x_1111_);
v_s_1156_ = lean_uint64_add(v_s_1130_, v___x_1155_);
v_s_1157_ = lean_uint64_add(v_s_1141_, v___x_1137_);
v___x_1158_ = lean_uint64_land(v_s_1141_, v___x_1137_);
v___x_1159_ = lean_uint64_lor(v_s_1141_, v___x_1137_);
v___x_1160_ = lean_uint64_complement(v_s_1157_);
v___x_1161_ = lean_uint64_land(v___x_1159_, v___x_1160_);
v___x_1162_ = lean_uint64_lor(v___x_1158_, v___x_1161_);
v___x_1163_ = lean_uint64_shift_right(v___x_1162_, v___x_1111_);
v_s_1164_ = lean_uint64_add(v_s_1148_, v___x_1163_);
v___x_1165_ = lean_uint64_complement(v_s_1164_);
v___x_1166_ = lean_uint64_land(v_s_1148_, v___x_1165_);
v___x_1167_ = lean_uint64_shift_right(v___x_1166_, v___x_1111_);
v_s_1168_ = lean_uint64_add(v_s_1152_, v___x_1167_);
v___x_1169_ = lean_uint64_complement(v_s_1168_);
v___x_1170_ = lean_uint64_land(v_s_1152_, v___x_1169_);
v___x_1171_ = lean_uint64_shift_right(v___x_1170_, v___x_1111_);
v_s_1172_ = lean_uint64_add(v_s_1156_, v___x_1171_);
v___x_1173_ = lean_uint64_complement(v_s_1172_);
v___x_1174_ = lean_uint64_land(v_s_1156_, v___x_1173_);
v___x_1175_ = lean_uint64_shift_right(v___x_1174_, v___x_1111_);
v_m_1176_ = lean_uint64_sub(v___x_1138_, v___x_1175_);
v___x_1177_ = lean_uint64_land(v_s_1157_, v_m_1176_);
v___x_1178_ = lean_uint64_complement(v_m_1176_);
v___x_1179_ = lean_uint64_land(v_s_1141_, v___x_1178_);
v___x_1180_ = lean_uint64_lor(v___x_1177_, v___x_1179_);
v___x_1181_ = lean_uint64_land(v_s_1164_, v_m_1176_);
v___x_1182_ = lean_uint64_land(v_s_1148_, v___x_1178_);
v___x_1183_ = lean_uint64_lor(v___x_1181_, v___x_1182_);
v___x_1184_ = lean_uint64_land(v_s_1168_, v_m_1176_);
v___x_1185_ = lean_uint64_land(v_s_1152_, v___x_1178_);
v___x_1186_ = lean_uint64_lor(v___x_1184_, v___x_1185_);
v___x_1187_ = lean_uint64_land(v_s_1172_, v_m_1176_);
v___x_1188_ = lean_uint64_land(v_s_1156_, v___x_1178_);
v___x_1189_ = lean_uint64_lor(v___x_1187_, v___x_1188_);
if (v_isShared_1104_ == 0)
{
v___x_1191_ = v___x_1103_;
goto v_reusejp_1190_;
}
else
{
lean_object* v_reuseFailAlloc_1192_; 
v_reuseFailAlloc_1192_ = lean_alloc_ctor(0, 0, 32);
v___x_1191_ = v_reuseFailAlloc_1192_;
goto v_reusejp_1190_;
}
v_reusejp_1190_:
{
lean_ctor_set_uint64(v___x_1191_, 0, v___x_1180_);
lean_ctor_set_uint64(v___x_1191_, 8, v___x_1183_);
lean_ctor_set_uint64(v___x_1191_, 16, v___x_1186_);
lean_ctor_set_uint64(v___x_1191_, 24, v___x_1189_);
return v___x_1191_;
}
}
}
}
LEAN_EXPORT lean_object* l_SecpCt_Fe_add___boxed(lean_object* v_a_1194_, lean_object* v_b_1195_){
_start:
{
lean_object* v_res_1196_; 
v_res_1196_ = l_SecpCt_Fe_add(v_a_1194_, v_b_1195_);
lean_dec_ref(v_a_1194_);
return v_res_1196_;
}
}
LEAN_EXPORT lean_object* l_SecpCt_Fe_sub(lean_object* v_a_1197_, lean_object* v_b_1198_){
_start:
{
uint64_t v_a0_1199_; uint64_t v_a1_1200_; uint64_t v_a2_1201_; uint64_t v_a3_1202_; uint64_t v_a0_1203_; uint64_t v_a1_1204_; uint64_t v_a2_1205_; uint64_t v_a3_1206_; lean_object* v___x_1208_; uint8_t v_isShared_1209_; uint8_t v_isSharedCheck_1265_; 
v_a0_1199_ = lean_ctor_get_uint64(v_a_1197_, 0);
v_a1_1200_ = lean_ctor_get_uint64(v_a_1197_, 8);
v_a2_1201_ = lean_ctor_get_uint64(v_a_1197_, 16);
v_a3_1202_ = lean_ctor_get_uint64(v_a_1197_, 24);
v_a0_1203_ = lean_ctor_get_uint64(v_b_1198_, 0);
v_a1_1204_ = lean_ctor_get_uint64(v_b_1198_, 8);
v_a2_1205_ = lean_ctor_get_uint64(v_b_1198_, 16);
v_a3_1206_ = lean_ctor_get_uint64(v_b_1198_, 24);
v_isSharedCheck_1265_ = !lean_is_exclusive(v_b_1198_);
if (v_isSharedCheck_1265_ == 0)
{
v___x_1208_ = v_b_1198_;
v_isShared_1209_ = v_isSharedCheck_1265_;
goto v_resetjp_1207_;
}
else
{
lean_dec(v_b_1198_);
v___x_1208_ = lean_box(0);
v_isShared_1209_ = v_isSharedCheck_1265_;
goto v_resetjp_1207_;
}
v_resetjp_1207_:
{
uint64_t v_d_1210_; uint64_t v___x_1211_; uint64_t v___x_1212_; uint64_t v___x_1213_; uint64_t v___x_1214_; uint64_t v___x_1215_; uint64_t v___x_1216_; uint64_t v___x_1217_; uint64_t v___x_1218_; uint64_t v_d_1219_; uint64_t v___x_1220_; uint64_t v___x_1221_; uint64_t v___x_1222_; uint64_t v___x_1223_; uint64_t v___x_1224_; uint64_t v___x_1225_; uint64_t v___x_1226_; uint64_t v_d_1227_; uint64_t v___x_1228_; uint64_t v___x_1229_; uint64_t v___x_1230_; uint64_t v___x_1231_; uint64_t v___x_1232_; uint64_t v___x_1233_; uint64_t v___x_1234_; uint64_t v_d_1235_; uint64_t v___x_1236_; uint64_t v___x_1237_; uint64_t v___x_1238_; uint64_t v___x_1239_; uint64_t v___x_1240_; uint64_t v___x_1241_; uint64_t v___x_1242_; uint64_t v___x_1243_; uint64_t v___x_1244_; uint64_t v___x_1245_; uint64_t v_d_1246_; uint64_t v___x_1247_; uint64_t v___x_1248_; uint64_t v___x_1249_; uint64_t v___x_1250_; uint64_t v___x_1251_; uint64_t v___x_1252_; uint64_t v_d_1253_; uint64_t v___x_1254_; uint64_t v___x_1255_; uint64_t v___x_1256_; uint64_t v_d_1257_; uint64_t v___x_1258_; uint64_t v___x_1259_; uint64_t v___x_1260_; uint64_t v_d_1261_; lean_object* v___x_1263_; 
v_d_1210_ = lean_uint64_sub(v_a0_1199_, v_a0_1203_);
v___x_1211_ = lean_uint64_complement(v_a0_1199_);
v___x_1212_ = lean_uint64_land(v___x_1211_, v_a0_1203_);
v___x_1213_ = lean_uint64_lor(v___x_1211_, v_a0_1203_);
v___x_1214_ = lean_uint64_land(v___x_1213_, v_d_1210_);
v___x_1215_ = lean_uint64_lor(v___x_1212_, v___x_1214_);
v___x_1216_ = 63ULL;
v___x_1217_ = lean_uint64_shift_right(v___x_1215_, v___x_1216_);
v___x_1218_ = lean_uint64_sub(v_a1_1200_, v_a1_1204_);
v_d_1219_ = lean_uint64_sub(v___x_1218_, v___x_1217_);
v___x_1220_ = lean_uint64_complement(v_a1_1200_);
v___x_1221_ = lean_uint64_land(v___x_1220_, v_a1_1204_);
v___x_1222_ = lean_uint64_lor(v___x_1220_, v_a1_1204_);
v___x_1223_ = lean_uint64_land(v___x_1222_, v_d_1219_);
v___x_1224_ = lean_uint64_lor(v___x_1221_, v___x_1223_);
v___x_1225_ = lean_uint64_shift_right(v___x_1224_, v___x_1216_);
v___x_1226_ = lean_uint64_sub(v_a2_1201_, v_a2_1205_);
v_d_1227_ = lean_uint64_sub(v___x_1226_, v___x_1225_);
v___x_1228_ = lean_uint64_complement(v_a2_1201_);
v___x_1229_ = lean_uint64_land(v___x_1228_, v_a2_1205_);
v___x_1230_ = lean_uint64_lor(v___x_1228_, v_a2_1205_);
v___x_1231_ = lean_uint64_land(v___x_1230_, v_d_1227_);
v___x_1232_ = lean_uint64_lor(v___x_1229_, v___x_1231_);
v___x_1233_ = lean_uint64_shift_right(v___x_1232_, v___x_1216_);
v___x_1234_ = lean_uint64_sub(v_a3_1202_, v_a3_1206_);
v_d_1235_ = lean_uint64_sub(v___x_1234_, v___x_1233_);
v___x_1236_ = lean_uint64_complement(v_a3_1202_);
v___x_1237_ = lean_uint64_land(v___x_1236_, v_a3_1206_);
v___x_1238_ = lean_uint64_lor(v___x_1236_, v_a3_1206_);
v___x_1239_ = lean_uint64_land(v___x_1238_, v_d_1235_);
v___x_1240_ = lean_uint64_lor(v___x_1237_, v___x_1239_);
v___x_1241_ = lean_uint64_shift_right(v___x_1240_, v___x_1216_);
v___x_1242_ = 4294968273ULL;
v___x_1243_ = 0ULL;
v___x_1244_ = lean_uint64_sub(v___x_1243_, v___x_1241_);
v___x_1245_ = lean_uint64_land(v___x_1242_, v___x_1244_);
v_d_1246_ = lean_uint64_sub(v_d_1210_, v___x_1245_);
v___x_1247_ = lean_uint64_complement(v_d_1210_);
v___x_1248_ = lean_uint64_land(v___x_1247_, v___x_1245_);
v___x_1249_ = lean_uint64_lor(v___x_1247_, v___x_1245_);
v___x_1250_ = lean_uint64_land(v___x_1249_, v_d_1246_);
v___x_1251_ = lean_uint64_lor(v___x_1248_, v___x_1250_);
v___x_1252_ = lean_uint64_shift_right(v___x_1251_, v___x_1216_);
v_d_1253_ = lean_uint64_sub(v_d_1219_, v___x_1252_);
v___x_1254_ = lean_uint64_complement(v_d_1219_);
v___x_1255_ = lean_uint64_land(v___x_1254_, v_d_1253_);
v___x_1256_ = lean_uint64_shift_right(v___x_1255_, v___x_1216_);
v_d_1257_ = lean_uint64_sub(v_d_1227_, v___x_1256_);
v___x_1258_ = lean_uint64_complement(v_d_1227_);
v___x_1259_ = lean_uint64_land(v___x_1258_, v_d_1257_);
v___x_1260_ = lean_uint64_shift_right(v___x_1259_, v___x_1216_);
v_d_1261_ = lean_uint64_sub(v_d_1235_, v___x_1260_);
if (v_isShared_1209_ == 0)
{
v___x_1263_ = v___x_1208_;
goto v_reusejp_1262_;
}
else
{
lean_object* v_reuseFailAlloc_1264_; 
v_reuseFailAlloc_1264_ = lean_alloc_ctor(0, 0, 32);
v___x_1263_ = v_reuseFailAlloc_1264_;
goto v_reusejp_1262_;
}
v_reusejp_1262_:
{
lean_ctor_set_uint64(v___x_1263_, 0, v_d_1246_);
lean_ctor_set_uint64(v___x_1263_, 8, v_d_1253_);
lean_ctor_set_uint64(v___x_1263_, 16, v_d_1257_);
lean_ctor_set_uint64(v___x_1263_, 24, v_d_1261_);
return v___x_1263_;
}
}
}
}
LEAN_EXPORT lean_object* l_SecpCt_Fe_sub___boxed(lean_object* v_a_1266_, lean_object* v_b_1267_){
_start:
{
lean_object* v_res_1268_; 
v_res_1268_ = l_SecpCt_Fe_sub(v_a_1266_, v_b_1267_);
lean_dec_ref(v_a_1266_);
return v_res_1268_;
}
}
LEAN_EXPORT lean_object* l_SecpCt_Fe_neg(lean_object* v_a_1269_){
_start:
{
lean_object* v___x_1270_; lean_object* v___x_1271_; 
v___x_1270_ = ((lean_object*)(l_SecpCt_Fe_zero));
v___x_1271_ = l_SecpCt_Fe_sub(v___x_1270_, v_a_1269_);
return v___x_1271_;
}
}
LEAN_EXPORT uint64_t l_SecpCt_Fe_isZero(lean_object* v_a_1272_){
_start:
{
uint64_t v_a0_1273_; uint64_t v_a1_1274_; uint64_t v_a2_1275_; uint64_t v_a3_1276_; uint64_t v___x_1277_; uint64_t v___x_1278_; uint64_t v___x_1279_; uint64_t v___x_1280_; uint64_t v___x_1281_; uint64_t v___x_1282_; uint64_t v___x_1283_; uint64_t v___x_1284_; uint64_t v___x_1285_; uint64_t v___x_1286_; 
v_a0_1273_ = lean_ctor_get_uint64(v_a_1272_, 0);
v_a1_1274_ = lean_ctor_get_uint64(v_a_1272_, 8);
v_a2_1275_ = lean_ctor_get_uint64(v_a_1272_, 16);
v_a3_1276_ = lean_ctor_get_uint64(v_a_1272_, 24);
v___x_1277_ = lean_uint64_lor(v_a0_1273_, v_a1_1274_);
v___x_1278_ = lean_uint64_lor(v___x_1277_, v_a2_1275_);
v___x_1279_ = lean_uint64_lor(v___x_1278_, v_a3_1276_);
v___x_1280_ = 0ULL;
v___x_1281_ = lean_uint64_sub(v___x_1280_, v___x_1279_);
v___x_1282_ = lean_uint64_lor(v___x_1279_, v___x_1281_);
v___x_1283_ = 63ULL;
v___x_1284_ = lean_uint64_shift_right(v___x_1282_, v___x_1283_);
v___x_1285_ = 1ULL;
v___x_1286_ = lean_uint64_xor(v___x_1284_, v___x_1285_);
return v___x_1286_;
}
}
LEAN_EXPORT lean_object* l_SecpCt_Fe_isZero___boxed(lean_object* v_a_1287_){
_start:
{
uint64_t v_res_1288_; lean_object* v_r_1289_; 
v_res_1288_ = l_SecpCt_Fe_isZero(v_a_1287_);
lean_dec_ref(v_a_1287_);
v_r_1289_ = lean_box_uint64(v_res_1288_);
return v_r_1289_;
}
}
LEAN_EXPORT uint64_t l_SecpCt_Fe_isOdd(lean_object* v_a_1290_){
_start:
{
uint64_t v_a0_1291_; uint64_t v___x_1292_; uint64_t v___x_1293_; 
v_a0_1291_ = lean_ctor_get_uint64(v_a_1290_, 0);
v___x_1292_ = 1ULL;
v___x_1293_ = lean_uint64_land(v_a0_1291_, v___x_1292_);
return v___x_1293_;
}
}
LEAN_EXPORT lean_object* l_SecpCt_Fe_isOdd___boxed(lean_object* v_a_1294_){
_start:
{
uint64_t v_res_1295_; lean_object* v_r_1296_; 
v_res_1295_ = l_SecpCt_Fe_isOdd(v_a_1294_);
lean_dec_ref(v_a_1294_);
v_r_1296_ = lean_box_uint64(v_res_1295_);
return v_r_1296_;
}
}
LEAN_EXPORT lean_object* l_SecpCt_Fe_choose(uint64_t v_m_1297_, lean_object* v_a_1298_, lean_object* v_b_1299_){
_start:
{
uint64_t v_a0_1300_; uint64_t v_a1_1301_; uint64_t v_a2_1302_; uint64_t v_a3_1303_; uint64_t v_a0_1304_; uint64_t v_a1_1305_; uint64_t v_a2_1306_; uint64_t v_a3_1307_; lean_object* v___x_1309_; uint8_t v_isShared_1310_; uint8_t v_isSharedCheck_1327_; 
v_a0_1300_ = lean_ctor_get_uint64(v_a_1298_, 0);
v_a1_1301_ = lean_ctor_get_uint64(v_a_1298_, 8);
v_a2_1302_ = lean_ctor_get_uint64(v_a_1298_, 16);
v_a3_1303_ = lean_ctor_get_uint64(v_a_1298_, 24);
v_a0_1304_ = lean_ctor_get_uint64(v_b_1299_, 0);
v_a1_1305_ = lean_ctor_get_uint64(v_b_1299_, 8);
v_a2_1306_ = lean_ctor_get_uint64(v_b_1299_, 16);
v_a3_1307_ = lean_ctor_get_uint64(v_b_1299_, 24);
v_isSharedCheck_1327_ = !lean_is_exclusive(v_b_1299_);
if (v_isSharedCheck_1327_ == 0)
{
v___x_1309_ = v_b_1299_;
v_isShared_1310_ = v_isSharedCheck_1327_;
goto v_resetjp_1308_;
}
else
{
lean_dec(v_b_1299_);
v___x_1309_ = lean_box(0);
v_isShared_1310_ = v_isSharedCheck_1327_;
goto v_resetjp_1308_;
}
v_resetjp_1308_:
{
uint64_t v___x_1311_; uint64_t v___x_1312_; uint64_t v___x_1313_; uint64_t v___x_1314_; uint64_t v___x_1315_; uint64_t v___x_1316_; uint64_t v___x_1317_; uint64_t v___x_1318_; uint64_t v___x_1319_; uint64_t v___x_1320_; uint64_t v___x_1321_; uint64_t v___x_1322_; uint64_t v___x_1323_; lean_object* v___x_1325_; 
v___x_1311_ = lean_uint64_land(v_a0_1300_, v_m_1297_);
v___x_1312_ = lean_uint64_complement(v_m_1297_);
v___x_1313_ = lean_uint64_land(v_a0_1304_, v___x_1312_);
v___x_1314_ = lean_uint64_lor(v___x_1311_, v___x_1313_);
v___x_1315_ = lean_uint64_land(v_a1_1301_, v_m_1297_);
v___x_1316_ = lean_uint64_land(v_a1_1305_, v___x_1312_);
v___x_1317_ = lean_uint64_lor(v___x_1315_, v___x_1316_);
v___x_1318_ = lean_uint64_land(v_a2_1302_, v_m_1297_);
v___x_1319_ = lean_uint64_land(v_a2_1306_, v___x_1312_);
v___x_1320_ = lean_uint64_lor(v___x_1318_, v___x_1319_);
v___x_1321_ = lean_uint64_land(v_a3_1303_, v_m_1297_);
v___x_1322_ = lean_uint64_land(v_a3_1307_, v___x_1312_);
v___x_1323_ = lean_uint64_lor(v___x_1321_, v___x_1322_);
if (v_isShared_1310_ == 0)
{
v___x_1325_ = v___x_1309_;
goto v_reusejp_1324_;
}
else
{
lean_object* v_reuseFailAlloc_1326_; 
v_reuseFailAlloc_1326_ = lean_alloc_ctor(0, 0, 32);
v___x_1325_ = v_reuseFailAlloc_1326_;
goto v_reusejp_1324_;
}
v_reusejp_1324_:
{
lean_ctor_set_uint64(v___x_1325_, 0, v___x_1314_);
lean_ctor_set_uint64(v___x_1325_, 8, v___x_1317_);
lean_ctor_set_uint64(v___x_1325_, 16, v___x_1320_);
lean_ctor_set_uint64(v___x_1325_, 24, v___x_1323_);
return v___x_1325_;
}
}
}
}
LEAN_EXPORT lean_object* l_SecpCt_Fe_choose___boxed(lean_object* v_m_1328_, lean_object* v_a_1329_, lean_object* v_b_1330_){
_start:
{
uint64_t v_m_boxed_1331_; lean_object* v_res_1332_; 
v_m_boxed_1331_ = lean_unbox_uint64(v_m_1328_);
lean_dec_ref(v_m_1328_);
v_res_1332_ = l_SecpCt_Fe_choose(v_m_boxed_1331_, v_a_1329_, v_b_1330_);
lean_dec_ref(v_a_1329_);
return v_res_1332_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00SecpCt_Fe_power_spec__0___redArg(uint64_t v_a_1333_, lean_object* v_a_1334_, lean_object* v_range_1335_, lean_object* v_b_1336_, lean_object* v_i_1337_){
_start:
{
lean_object* v_stop_1338_; lean_object* v_step_1339_; lean_object* v_a_1341_; uint8_t v___x_1344_; 
v_stop_1338_ = lean_ctor_get(v_range_1335_, 1);
v_step_1339_ = lean_ctor_get(v_range_1335_, 2);
v___x_1344_ = lean_nat_dec_lt(v_i_1337_, v_stop_1338_);
if (v___x_1344_ == 0)
{
lean_dec(v_i_1337_);
lean_dec_ref(v_a_1334_);
return v_b_1336_;
}
else
{
lean_object* v___x_1345_; lean_object* v___x_1346_; lean_object* v___x_1347_; uint64_t v___x_1348_; uint64_t v___x_1349_; uint64_t v___x_1350_; uint64_t v___x_1351_; uint8_t v___x_1352_; 
lean_inc_ref(v_b_1336_);
v___x_1345_ = l_SecpCt_Fe_mul(v_b_1336_, v_b_1336_);
lean_dec_ref(v_b_1336_);
v___x_1346_ = lean_unsigned_to_nat(63u);
v___x_1347_ = lean_nat_sub(v___x_1346_, v_i_1337_);
v___x_1348_ = lean_uint64_of_nat(v___x_1347_);
lean_dec(v___x_1347_);
v___x_1349_ = lean_uint64_shift_right(v_a_1333_, v___x_1348_);
v___x_1350_ = 1ULL;
v___x_1351_ = lean_uint64_land(v___x_1349_, v___x_1350_);
v___x_1352_ = lean_uint64_dec_eq(v___x_1351_, v___x_1350_);
if (v___x_1352_ == 0)
{
v_a_1341_ = v___x_1345_;
goto v___jp_1340_;
}
else
{
lean_object* v___x_1353_; 
lean_inc_ref(v_a_1334_);
v___x_1353_ = l_SecpCt_Fe_mul(v___x_1345_, v_a_1334_);
lean_dec_ref(v___x_1345_);
v_a_1341_ = v___x_1353_;
goto v___jp_1340_;
}
}
v___jp_1340_:
{
lean_object* v___x_1342_; 
v___x_1342_ = lean_nat_add(v_i_1337_, v_step_1339_);
lean_dec(v_i_1337_);
v_b_1336_ = v_a_1341_;
v_i_1337_ = v___x_1342_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00SecpCt_Fe_power_spec__0___redArg___boxed(lean_object* v_a_1354_, lean_object* v_a_1355_, lean_object* v_range_1356_, lean_object* v_b_1357_, lean_object* v_i_1358_){
_start:
{
uint64_t v_a_boxed_1359_; lean_object* v_res_1360_; 
v_a_boxed_1359_ = lean_unbox_uint64(v_a_1354_);
lean_dec_ref(v_a_1354_);
v_res_1360_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00SecpCt_Fe_power_spec__0___redArg(v_a_boxed_1359_, v_a_1355_, v_range_1356_, v_b_1357_, v_i_1358_);
lean_dec_ref(v_range_1356_);
return v_res_1360_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00SecpCt_Fe_power_spec__1___redArg(lean_object* v_a_1365_, lean_object* v_as_x27_1366_, lean_object* v_b_1367_){
_start:
{
if (lean_obj_tag(v_as_x27_1366_) == 0)
{
lean_dec_ref(v_a_1365_);
return v_b_1367_;
}
else
{
lean_object* v_head_1368_; lean_object* v_tail_1369_; lean_object* v___x_1370_; lean_object* v___x_1371_; uint64_t v___x_1372_; lean_object* v___x_1373_; 
v_head_1368_ = lean_ctor_get(v_as_x27_1366_, 0);
v_tail_1369_ = lean_ctor_get(v_as_x27_1366_, 1);
v___x_1370_ = lean_unsigned_to_nat(0u);
v___x_1371_ = ((lean_object*)(l_List_forIn_x27_loop___at___00SecpCt_Fe_power_spec__1___redArg___closed__0));
v___x_1372_ = lean_unbox_uint64(v_head_1368_);
lean_inc_ref(v_a_1365_);
v___x_1373_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00SecpCt_Fe_power_spec__0___redArg(v___x_1372_, v_a_1365_, v___x_1371_, v_b_1367_, v___x_1370_);
v_as_x27_1366_ = v_tail_1369_;
v_b_1367_ = v___x_1373_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00SecpCt_Fe_power_spec__1___redArg___boxed(lean_object* v_a_1375_, lean_object* v_as_x27_1376_, lean_object* v_b_1377_){
_start:
{
lean_object* v_res_1378_; 
v_res_1378_ = l_List_forIn_x27_loop___at___00SecpCt_Fe_power_spec__1___redArg(v_a_1375_, v_as_x27_1376_, v_b_1377_);
lean_dec(v_as_x27_1376_);
return v_res_1378_;
}
}
LEAN_EXPORT lean_object* l_SecpCt_Fe_power(lean_object* v_a_1379_, uint64_t v_e0_1380_, uint64_t v_e1_1381_, uint64_t v_e2_1382_, uint64_t v_e3_1383_){
_start:
{
lean_object* v_r_1384_; lean_object* v___x_1385_; lean_object* v___x_1386_; lean_object* v___x_1387_; lean_object* v___x_1388_; lean_object* v___x_1389_; lean_object* v___x_1390_; lean_object* v___x_1391_; lean_object* v___x_1392_; lean_object* v___x_1393_; lean_object* v___x_1394_; 
v_r_1384_ = ((lean_object*)(l_SecpCt_Fe_one));
v___x_1385_ = lean_box(0);
v___x_1386_ = lean_box_uint64(v_e0_1380_);
v___x_1387_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1387_, 0, v___x_1386_);
lean_ctor_set(v___x_1387_, 1, v___x_1385_);
v___x_1388_ = lean_box_uint64(v_e1_1381_);
v___x_1389_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1389_, 0, v___x_1388_);
lean_ctor_set(v___x_1389_, 1, v___x_1387_);
v___x_1390_ = lean_box_uint64(v_e2_1382_);
v___x_1391_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1391_, 0, v___x_1390_);
lean_ctor_set(v___x_1391_, 1, v___x_1389_);
v___x_1392_ = lean_box_uint64(v_e3_1383_);
v___x_1393_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1393_, 0, v___x_1392_);
lean_ctor_set(v___x_1393_, 1, v___x_1391_);
v___x_1394_ = l_List_forIn_x27_loop___at___00SecpCt_Fe_power_spec__1___redArg(v_a_1379_, v___x_1393_, v_r_1384_);
lean_dec_ref_known(v___x_1393_, 2);
return v___x_1394_;
}
}
LEAN_EXPORT lean_object* l_SecpCt_Fe_power___boxed(lean_object* v_a_1395_, lean_object* v_e0_1396_, lean_object* v_e1_1397_, lean_object* v_e2_1398_, lean_object* v_e3_1399_){
_start:
{
uint64_t v_e0_boxed_1400_; uint64_t v_e1_boxed_1401_; uint64_t v_e2_boxed_1402_; uint64_t v_e3_boxed_1403_; lean_object* v_res_1404_; 
v_e0_boxed_1400_ = lean_unbox_uint64(v_e0_1396_);
lean_dec_ref(v_e0_1396_);
v_e1_boxed_1401_ = lean_unbox_uint64(v_e1_1397_);
lean_dec_ref(v_e1_1397_);
v_e2_boxed_1402_ = lean_unbox_uint64(v_e2_1398_);
lean_dec_ref(v_e2_1398_);
v_e3_boxed_1403_ = lean_unbox_uint64(v_e3_1399_);
lean_dec_ref(v_e3_1399_);
v_res_1404_ = l_SecpCt_Fe_power(v_a_1395_, v_e0_boxed_1400_, v_e1_boxed_1401_, v_e2_boxed_1402_, v_e3_boxed_1403_);
return v_res_1404_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00SecpCt_Fe_power_spec__0(uint64_t v_a_1405_, lean_object* v_a_1406_, lean_object* v_range_1407_, lean_object* v_b_1408_, lean_object* v_i_1409_, lean_object* v_hs_1410_, lean_object* v_hl_1411_){
_start:
{
lean_object* v___x_1412_; 
v___x_1412_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00SecpCt_Fe_power_spec__0___redArg(v_a_1405_, v_a_1406_, v_range_1407_, v_b_1408_, v_i_1409_);
return v___x_1412_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00SecpCt_Fe_power_spec__0___boxed(lean_object* v_a_1413_, lean_object* v_a_1414_, lean_object* v_range_1415_, lean_object* v_b_1416_, lean_object* v_i_1417_, lean_object* v_hs_1418_, lean_object* v_hl_1419_){
_start:
{
uint64_t v_a_boxed_1420_; lean_object* v_res_1421_; 
v_a_boxed_1420_ = lean_unbox_uint64(v_a_1413_);
lean_dec_ref(v_a_1413_);
v_res_1421_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00SecpCt_Fe_power_spec__0(v_a_boxed_1420_, v_a_1414_, v_range_1415_, v_b_1416_, v_i_1417_, v_hs_1418_, v_hl_1419_);
lean_dec_ref(v_range_1415_);
return v_res_1421_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00SecpCt_Fe_power_spec__1(lean_object* v_a_1422_, lean_object* v_as_1423_, lean_object* v_as_x27_1424_, lean_object* v_b_1425_, lean_object* v_a_1426_){
_start:
{
lean_object* v___x_1427_; 
v___x_1427_ = l_List_forIn_x27_loop___at___00SecpCt_Fe_power_spec__1___redArg(v_a_1422_, v_as_x27_1424_, v_b_1425_);
return v___x_1427_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00SecpCt_Fe_power_spec__1___boxed(lean_object* v_a_1428_, lean_object* v_as_1429_, lean_object* v_as_x27_1430_, lean_object* v_b_1431_, lean_object* v_a_1432_){
_start:
{
lean_object* v_res_1433_; 
v_res_1433_ = l_List_forIn_x27_loop___at___00SecpCt_Fe_power_spec__1(v_a_1428_, v_as_1429_, v_as_x27_1430_, v_b_1431_, v_a_1432_);
lean_dec(v_as_x27_1430_);
lean_dec(v_as_1429_);
return v_res_1433_;
}
}
LEAN_EXPORT lean_object* l_SecpCt_Fe_inv(lean_object* v_a_1434_){
_start:
{
uint64_t v___x_1435_; uint64_t v___x_1436_; lean_object* v___x_1437_; 
v___x_1435_ = 18446744069414583341ULL;
v___x_1436_ = 18446744073709551615ULL;
v___x_1437_ = l_SecpCt_Fe_power(v_a_1434_, v___x_1435_, v___x_1436_, v___x_1436_, v___x_1436_);
return v___x_1437_;
}
}
LEAN_EXPORT uint8_t l_SecpCt_Fe_ofBytes___lam__0(lean_object* v_xs_1438_, lean_object* v_i_1439_){
_start:
{
lean_object* v___x_1440_; uint8_t v___x_1441_; 
v___x_1440_ = lean_byte_array_size(v_xs_1438_);
v___x_1441_ = lean_nat_dec_lt(v_i_1439_, v___x_1440_);
return v___x_1441_;
}
}
LEAN_EXPORT lean_object* l_SecpCt_Fe_ofBytes___lam__0___boxed(lean_object* v_xs_1442_, lean_object* v_i_1443_){
_start:
{
uint8_t v_res_1444_; lean_object* v_r_1445_; 
v_res_1444_ = l_SecpCt_Fe_ofBytes___lam__0(v_xs_1442_, v_i_1443_);
lean_dec(v_i_1443_);
lean_dec_ref(v_xs_1442_);
v_r_1445_ = lean_box(v_res_1444_);
return v_r_1445_;
}
}
LEAN_EXPORT lean_object* l_SecpCt_Fe_ofBytes(lean_object* v_b_1446_){
_start:
{
uint64_t v___y_1448_; uint64_t v___y_1449_; uint64_t v___y_1450_; uint64_t v___y_1451_; uint8_t v___y_1452_; lean_object* v___x_1492_; uint8_t v___x_1493_; uint64_t v___y_1495_; uint64_t v___y_1496_; uint64_t v___y_1497_; uint64_t v___y_1498_; uint64_t v___y_1499_; uint8_t v___y_1500_; uint64_t v___y_1511_; uint64_t v___y_1512_; uint64_t v___y_1513_; uint64_t v___y_1514_; uint64_t v___y_1515_; uint64_t v___y_1516_; uint8_t v___y_1517_; uint64_t v___y_1528_; uint64_t v___y_1529_; uint64_t v___y_1530_; uint64_t v___y_1531_; uint64_t v___y_1532_; uint64_t v___y_1533_; uint64_t v___y_1534_; uint8_t v___y_1535_; uint64_t v___y_1546_; uint64_t v___y_1547_; uint64_t v___y_1548_; uint64_t v___y_1549_; uint64_t v___y_1550_; uint64_t v___y_1551_; uint64_t v___y_1552_; uint64_t v___y_1553_; uint8_t v___y_1554_; uint64_t v___y_1565_; uint64_t v___y_1566_; uint64_t v___y_1567_; uint64_t v___y_1568_; uint64_t v___y_1569_; uint64_t v___y_1570_; uint64_t v___y_1571_; uint64_t v___y_1572_; uint64_t v___y_1573_; uint8_t v___y_1574_; uint64_t v___y_1585_; uint64_t v___y_1586_; uint64_t v___y_1587_; uint64_t v___y_1588_; uint64_t v___y_1589_; uint64_t v___y_1590_; uint64_t v___y_1591_; uint64_t v___y_1592_; uint64_t v___y_1593_; uint64_t v___y_1594_; uint8_t v___y_1595_; uint64_t v___y_1606_; uint64_t v___y_1607_; uint64_t v___y_1608_; uint64_t v___y_1609_; uint64_t v___y_1610_; uint64_t v___y_1611_; uint64_t v___y_1612_; uint64_t v___y_1613_; uint64_t v___y_1614_; uint64_t v___y_1615_; uint8_t v___y_1616_; uint64_t v___y_1626_; uint64_t v___y_1627_; uint64_t v___y_1628_; uint64_t v___y_1629_; uint64_t v___y_1630_; uint64_t v___y_1631_; uint64_t v___y_1632_; uint64_t v___y_1633_; uint64_t v___y_1634_; uint64_t v___y_1635_; uint8_t v___y_1636_; uint64_t v___y_1646_; uint64_t v___y_1647_; uint64_t v___y_1648_; uint64_t v___y_1649_; uint64_t v___y_1650_; uint64_t v___y_1651_; uint64_t v___y_1652_; uint64_t v___y_1653_; uint64_t v___y_1654_; uint64_t v___y_1655_; uint8_t v___y_1656_; uint64_t v___y_1667_; uint64_t v___y_1668_; uint64_t v___y_1669_; uint64_t v___y_1670_; uint64_t v___y_1671_; uint64_t v___y_1672_; uint64_t v___y_1673_; uint64_t v___y_1674_; uint64_t v___y_1675_; uint64_t v___y_1676_; uint8_t v___y_1677_; uint64_t v___y_1688_; uint64_t v___y_1689_; uint64_t v___y_1690_; uint64_t v___y_1691_; uint64_t v___y_1692_; uint64_t v___y_1693_; uint64_t v___y_1694_; uint64_t v___y_1695_; uint64_t v___y_1696_; uint64_t v___y_1697_; uint8_t v___y_1698_; uint64_t v___y_1709_; uint64_t v___y_1710_; uint64_t v___y_1711_; uint64_t v___y_1712_; uint64_t v___y_1713_; uint64_t v___y_1714_; uint64_t v___y_1715_; uint64_t v___y_1716_; uint64_t v___y_1717_; uint64_t v___y_1718_; uint8_t v___y_1719_; uint64_t v___y_1730_; uint64_t v___y_1731_; uint64_t v___y_1732_; uint64_t v___y_1733_; uint64_t v___y_1734_; uint64_t v___y_1735_; uint64_t v___y_1736_; uint64_t v___y_1737_; uint64_t v___y_1738_; uint64_t v___y_1739_; uint8_t v___y_1740_; uint64_t v___y_1751_; uint64_t v___y_1752_; uint64_t v___y_1753_; uint64_t v___y_1754_; uint64_t v___y_1755_; uint64_t v___y_1756_; uint64_t v___y_1757_; uint64_t v___y_1758_; uint64_t v___y_1759_; uint64_t v___y_1760_; uint8_t v___y_1761_; uint64_t v___y_1772_; uint64_t v___y_1773_; uint64_t v___y_1774_; uint64_t v___y_1775_; uint64_t v___y_1776_; uint64_t v___y_1777_; uint64_t v___y_1778_; uint64_t v___y_1779_; uint64_t v___y_1780_; uint8_t v___y_1781_; uint64_t v___y_1791_; uint64_t v___y_1792_; uint64_t v___y_1793_; uint64_t v___y_1794_; uint64_t v___y_1795_; uint64_t v___y_1796_; uint64_t v___y_1797_; uint64_t v___y_1798_; uint64_t v___y_1799_; uint8_t v___y_1800_; uint64_t v___y_1810_; uint64_t v___y_1811_; uint64_t v___y_1812_; uint64_t v___y_1813_; uint64_t v___y_1814_; uint64_t v___y_1815_; uint64_t v___y_1816_; uint64_t v___y_1817_; uint64_t v___y_1818_; uint8_t v___y_1819_; uint64_t v___y_1830_; uint64_t v___y_1831_; uint64_t v___y_1832_; uint64_t v___y_1833_; uint64_t v___y_1834_; uint64_t v___y_1835_; uint64_t v___y_1836_; uint64_t v___y_1837_; uint64_t v___y_1838_; uint8_t v___y_1839_; uint64_t v___y_1850_; uint64_t v___y_1851_; uint64_t v___y_1852_; uint64_t v___y_1853_; uint64_t v___y_1854_; uint64_t v___y_1855_; uint64_t v___y_1856_; uint64_t v___y_1857_; uint64_t v___y_1858_; uint8_t v___y_1859_; uint64_t v___y_1870_; uint64_t v___y_1871_; uint64_t v___y_1872_; uint64_t v___y_1873_; uint64_t v___y_1874_; uint64_t v___y_1875_; uint64_t v___y_1876_; uint64_t v___y_1877_; uint64_t v___y_1878_; uint8_t v___y_1879_; uint64_t v___y_1890_; uint64_t v___y_1891_; uint64_t v___y_1892_; uint64_t v___y_1893_; uint64_t v___y_1894_; uint64_t v___y_1895_; uint64_t v___y_1896_; uint64_t v___y_1897_; uint64_t v___y_1898_; uint8_t v___y_1899_; uint64_t v___y_1910_; uint64_t v___y_1911_; uint64_t v___y_1912_; uint64_t v___y_1913_; uint64_t v___y_1914_; uint64_t v___y_1915_; uint64_t v___y_1916_; uint64_t v___y_1917_; uint64_t v___y_1918_; uint8_t v___y_1919_; uint64_t v___y_1930_; uint64_t v___y_1931_; uint64_t v___y_1932_; uint64_t v___y_1933_; uint64_t v___y_1934_; uint64_t v___y_1935_; uint64_t v___y_1936_; uint64_t v___y_1937_; uint8_t v___y_1938_; uint64_t v___y_1948_; uint64_t v___y_1949_; uint64_t v___y_1950_; uint64_t v___y_1951_; uint64_t v___y_1952_; uint64_t v___y_1953_; uint64_t v___y_1954_; uint64_t v___y_1955_; uint8_t v___y_1956_; uint64_t v___y_1966_; uint64_t v___y_1967_; uint64_t v___y_1968_; uint64_t v___y_1969_; uint64_t v___y_1970_; uint64_t v___y_1971_; uint64_t v___y_1972_; uint8_t v___y_1973_; uint64_t v___y_1985_; uint64_t v___y_1986_; uint64_t v___y_1987_; uint64_t v___y_1988_; uint64_t v___y_1989_; uint64_t v___y_1990_; uint8_t v___y_1991_; uint64_t v___y_2003_; uint64_t v___y_2004_; uint64_t v___y_2005_; uint64_t v___y_2006_; uint64_t v___y_2007_; uint8_t v___y_2008_; uint64_t v___y_2020_; uint64_t v___y_2021_; uint64_t v___y_2022_; uint64_t v___y_2023_; uint8_t v___y_2024_; uint64_t v___y_2036_; uint64_t v___y_2037_; uint64_t v___y_2038_; uint8_t v___y_2039_; uint64_t v___y_2051_; uint64_t v___y_2052_; uint8_t v___y_2053_; uint8_t v___y_2065_; uint8_t v___x_2075_; 
v___x_1492_ = lean_unsigned_to_nat(24u);
v___x_1493_ = 0;
v___x_2075_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_1446_, v___x_1492_);
if (v___x_2075_ == 0)
{
lean_object* v___x_2076_; lean_object* v___x_2077_; uint8_t v___x_2078_; 
v___x_2076_ = lean_box(v___x_1493_);
v___x_2077_ = l_outOfBounds___redArg(v___x_2076_);
lean_dec(v___x_2076_);
v___x_2078_ = lean_unbox(v___x_2077_);
lean_dec(v___x_2077_);
v___y_2065_ = v___x_2078_;
goto v___jp_2064_;
}
else
{
uint8_t v___x_2079_; 
v___x_2079_ = lean_byte_array_fget(v_b_1446_, v___x_1492_);
v___y_2065_ = v___x_2079_;
goto v___jp_2064_;
}
v___jp_1447_:
{
uint64_t v___x_1453_; uint64_t v___x_1454_; uint64_t v___x_1455_; uint64_t v_s_1456_; uint64_t v___x_1457_; uint64_t v___x_1458_; uint64_t v___x_1459_; uint64_t v___x_1460_; uint64_t v___x_1461_; uint64_t v___x_1462_; uint64_t v___x_1463_; uint64_t v_s_1464_; uint64_t v___x_1465_; uint64_t v___x_1466_; uint64_t v___x_1467_; uint64_t v_s_1468_; uint64_t v___x_1469_; uint64_t v___x_1470_; uint64_t v___x_1471_; uint64_t v_s_1472_; uint64_t v___x_1473_; uint64_t v___x_1474_; uint64_t v___x_1475_; uint64_t v___x_1476_; uint64_t v_m_1477_; uint64_t v___x_1478_; uint64_t v___x_1479_; uint64_t v___x_1480_; uint64_t v___x_1481_; uint64_t v___x_1482_; uint64_t v___x_1483_; uint64_t v___x_1484_; uint64_t v___x_1485_; uint64_t v___x_1486_; uint64_t v___x_1487_; uint64_t v___x_1488_; uint64_t v___x_1489_; uint64_t v___x_1490_; lean_object* v___x_1491_; 
v___x_1453_ = lean_uint8_to_uint64(v___y_1452_);
v___x_1454_ = lean_uint64_lor(v___y_1451_, v___x_1453_);
v___x_1455_ = 4294968273ULL;
v_s_1456_ = lean_uint64_add(v___y_1450_, v___x_1455_);
v___x_1457_ = lean_uint64_land(v___y_1450_, v___x_1455_);
v___x_1458_ = lean_uint64_lor(v___y_1450_, v___x_1455_);
v___x_1459_ = lean_uint64_complement(v_s_1456_);
v___x_1460_ = lean_uint64_land(v___x_1458_, v___x_1459_);
v___x_1461_ = lean_uint64_lor(v___x_1457_, v___x_1460_);
v___x_1462_ = 63ULL;
v___x_1463_ = lean_uint64_shift_right(v___x_1461_, v___x_1462_);
v_s_1464_ = lean_uint64_add(v___y_1448_, v___x_1463_);
v___x_1465_ = lean_uint64_complement(v_s_1464_);
v___x_1466_ = lean_uint64_land(v___y_1448_, v___x_1465_);
v___x_1467_ = lean_uint64_shift_right(v___x_1466_, v___x_1462_);
v_s_1468_ = lean_uint64_add(v___y_1449_, v___x_1467_);
v___x_1469_ = lean_uint64_complement(v_s_1468_);
v___x_1470_ = lean_uint64_land(v___y_1449_, v___x_1469_);
v___x_1471_ = lean_uint64_shift_right(v___x_1470_, v___x_1462_);
v_s_1472_ = lean_uint64_add(v___x_1454_, v___x_1471_);
v___x_1473_ = lean_uint64_complement(v_s_1472_);
v___x_1474_ = lean_uint64_land(v___x_1454_, v___x_1473_);
v___x_1475_ = lean_uint64_shift_right(v___x_1474_, v___x_1462_);
v___x_1476_ = 0ULL;
v_m_1477_ = lean_uint64_sub(v___x_1476_, v___x_1475_);
v___x_1478_ = lean_uint64_land(v_s_1456_, v_m_1477_);
v___x_1479_ = lean_uint64_complement(v_m_1477_);
v___x_1480_ = lean_uint64_land(v___y_1450_, v___x_1479_);
v___x_1481_ = lean_uint64_lor(v___x_1478_, v___x_1480_);
v___x_1482_ = lean_uint64_land(v_s_1464_, v_m_1477_);
v___x_1483_ = lean_uint64_land(v___y_1448_, v___x_1479_);
v___x_1484_ = lean_uint64_lor(v___x_1482_, v___x_1483_);
v___x_1485_ = lean_uint64_land(v_s_1468_, v_m_1477_);
v___x_1486_ = lean_uint64_land(v___y_1449_, v___x_1479_);
v___x_1487_ = lean_uint64_lor(v___x_1485_, v___x_1486_);
v___x_1488_ = lean_uint64_land(v_s_1472_, v_m_1477_);
v___x_1489_ = lean_uint64_land(v___x_1454_, v___x_1479_);
v___x_1490_ = lean_uint64_lor(v___x_1488_, v___x_1489_);
v___x_1491_ = lean_alloc_ctor(0, 0, 32);
lean_ctor_set_uint64(v___x_1491_, 0, v___x_1481_);
lean_ctor_set_uint64(v___x_1491_, 8, v___x_1484_);
lean_ctor_set_uint64(v___x_1491_, 16, v___x_1487_);
lean_ctor_set_uint64(v___x_1491_, 24, v___x_1490_);
return v___x_1491_;
}
v___jp_1494_:
{
uint64_t v___x_1501_; uint64_t v___x_1502_; uint64_t v___x_1503_; lean_object* v___x_1504_; uint8_t v___x_1505_; 
v___x_1501_ = lean_uint8_to_uint64(v___y_1500_);
v___x_1502_ = lean_uint64_shift_left(v___x_1501_, v___y_1497_);
v___x_1503_ = lean_uint64_lor(v___y_1498_, v___x_1502_);
v___x_1504_ = lean_unsigned_to_nat(7u);
v___x_1505_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_1446_, v___x_1504_);
if (v___x_1505_ == 0)
{
lean_object* v___x_1506_; lean_object* v___x_1507_; uint8_t v___x_1508_; 
v___x_1506_ = lean_box(v___x_1493_);
v___x_1507_ = l_outOfBounds___redArg(v___x_1506_);
lean_dec(v___x_1506_);
v___x_1508_ = lean_unbox(v___x_1507_);
lean_dec(v___x_1507_);
v___y_1448_ = v___y_1495_;
v___y_1449_ = v___y_1496_;
v___y_1450_ = v___y_1499_;
v___y_1451_ = v___x_1503_;
v___y_1452_ = v___x_1508_;
goto v___jp_1447_;
}
else
{
uint8_t v___x_1509_; 
v___x_1509_ = lean_byte_array_fget(v_b_1446_, v___x_1504_);
v___y_1448_ = v___y_1495_;
v___y_1449_ = v___y_1496_;
v___y_1450_ = v___y_1499_;
v___y_1451_ = v___x_1503_;
v___y_1452_ = v___x_1509_;
goto v___jp_1447_;
}
}
v___jp_1510_:
{
uint64_t v___x_1518_; uint64_t v___x_1519_; uint64_t v___x_1520_; lean_object* v___x_1521_; uint8_t v___x_1522_; 
v___x_1518_ = lean_uint8_to_uint64(v___y_1517_);
v___x_1519_ = lean_uint64_shift_left(v___x_1518_, v___y_1512_);
v___x_1520_ = lean_uint64_lor(v___y_1511_, v___x_1519_);
v___x_1521_ = lean_unsigned_to_nat(6u);
v___x_1522_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_1446_, v___x_1521_);
if (v___x_1522_ == 0)
{
lean_object* v___x_1523_; lean_object* v___x_1524_; uint8_t v___x_1525_; 
v___x_1523_ = lean_box(v___x_1493_);
v___x_1524_ = l_outOfBounds___redArg(v___x_1523_);
lean_dec(v___x_1523_);
v___x_1525_ = lean_unbox(v___x_1524_);
lean_dec(v___x_1524_);
v___y_1495_ = v___y_1513_;
v___y_1496_ = v___y_1515_;
v___y_1497_ = v___y_1514_;
v___y_1498_ = v___x_1520_;
v___y_1499_ = v___y_1516_;
v___y_1500_ = v___x_1525_;
goto v___jp_1494_;
}
else
{
uint8_t v___x_1526_; 
v___x_1526_ = lean_byte_array_fget(v_b_1446_, v___x_1521_);
v___y_1495_ = v___y_1513_;
v___y_1496_ = v___y_1515_;
v___y_1497_ = v___y_1514_;
v___y_1498_ = v___x_1520_;
v___y_1499_ = v___y_1516_;
v___y_1500_ = v___x_1526_;
goto v___jp_1494_;
}
}
v___jp_1527_:
{
uint64_t v___x_1536_; uint64_t v___x_1537_; uint64_t v___x_1538_; lean_object* v___x_1539_; uint8_t v___x_1540_; 
v___x_1536_ = lean_uint8_to_uint64(v___y_1535_);
v___x_1537_ = lean_uint64_shift_left(v___x_1536_, v___y_1534_);
v___x_1538_ = lean_uint64_lor(v___y_1533_, v___x_1537_);
v___x_1539_ = lean_unsigned_to_nat(5u);
v___x_1540_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_1446_, v___x_1539_);
if (v___x_1540_ == 0)
{
lean_object* v___x_1541_; lean_object* v___x_1542_; uint8_t v___x_1543_; 
v___x_1541_ = lean_box(v___x_1493_);
v___x_1542_ = l_outOfBounds___redArg(v___x_1541_);
lean_dec(v___x_1541_);
v___x_1543_ = lean_unbox(v___x_1542_);
lean_dec(v___x_1542_);
v___y_1511_ = v___x_1538_;
v___y_1512_ = v___y_1528_;
v___y_1513_ = v___y_1529_;
v___y_1514_ = v___y_1531_;
v___y_1515_ = v___y_1530_;
v___y_1516_ = v___y_1532_;
v___y_1517_ = v___x_1543_;
goto v___jp_1510_;
}
else
{
uint8_t v___x_1544_; 
v___x_1544_ = lean_byte_array_fget(v_b_1446_, v___x_1539_);
v___y_1511_ = v___x_1538_;
v___y_1512_ = v___y_1528_;
v___y_1513_ = v___y_1529_;
v___y_1514_ = v___y_1531_;
v___y_1515_ = v___y_1530_;
v___y_1516_ = v___y_1532_;
v___y_1517_ = v___x_1544_;
goto v___jp_1510_;
}
}
v___jp_1545_:
{
uint64_t v___x_1555_; uint64_t v___x_1556_; uint64_t v___x_1557_; lean_object* v___x_1558_; uint8_t v___x_1559_; 
v___x_1555_ = lean_uint8_to_uint64(v___y_1554_);
v___x_1556_ = lean_uint64_shift_left(v___x_1555_, v___y_1552_);
v___x_1557_ = lean_uint64_lor(v___y_1551_, v___x_1556_);
v___x_1558_ = lean_unsigned_to_nat(4u);
v___x_1559_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_1446_, v___x_1558_);
if (v___x_1559_ == 0)
{
lean_object* v___x_1560_; lean_object* v___x_1561_; uint8_t v___x_1562_; 
v___x_1560_ = lean_box(v___x_1493_);
v___x_1561_ = l_outOfBounds___redArg(v___x_1560_);
lean_dec(v___x_1560_);
v___x_1562_ = lean_unbox(v___x_1561_);
lean_dec(v___x_1561_);
v___y_1528_ = v___y_1546_;
v___y_1529_ = v___y_1547_;
v___y_1530_ = v___y_1549_;
v___y_1531_ = v___y_1548_;
v___y_1532_ = v___y_1550_;
v___y_1533_ = v___x_1557_;
v___y_1534_ = v___y_1553_;
v___y_1535_ = v___x_1562_;
goto v___jp_1527_;
}
else
{
uint8_t v___x_1563_; 
v___x_1563_ = lean_byte_array_fget(v_b_1446_, v___x_1558_);
v___y_1528_ = v___y_1546_;
v___y_1529_ = v___y_1547_;
v___y_1530_ = v___y_1549_;
v___y_1531_ = v___y_1548_;
v___y_1532_ = v___y_1550_;
v___y_1533_ = v___x_1557_;
v___y_1534_ = v___y_1553_;
v___y_1535_ = v___x_1563_;
goto v___jp_1527_;
}
}
v___jp_1564_:
{
uint64_t v___x_1575_; uint64_t v___x_1576_; uint64_t v___x_1577_; lean_object* v___x_1578_; uint8_t v___x_1579_; 
v___x_1575_ = lean_uint8_to_uint64(v___y_1574_);
v___x_1576_ = lean_uint64_shift_left(v___x_1575_, v___y_1573_);
v___x_1577_ = lean_uint64_lor(v___y_1570_, v___x_1576_);
v___x_1578_ = lean_unsigned_to_nat(3u);
v___x_1579_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_1446_, v___x_1578_);
if (v___x_1579_ == 0)
{
lean_object* v___x_1580_; lean_object* v___x_1581_; uint8_t v___x_1582_; 
v___x_1580_ = lean_box(v___x_1493_);
v___x_1581_ = l_outOfBounds___redArg(v___x_1580_);
lean_dec(v___x_1580_);
v___x_1582_ = lean_unbox(v___x_1581_);
lean_dec(v___x_1581_);
v___y_1546_ = v___y_1565_;
v___y_1547_ = v___y_1566_;
v___y_1548_ = v___y_1568_;
v___y_1549_ = v___y_1567_;
v___y_1550_ = v___y_1569_;
v___y_1551_ = v___x_1577_;
v___y_1552_ = v___y_1571_;
v___y_1553_ = v___y_1572_;
v___y_1554_ = v___x_1582_;
goto v___jp_1545_;
}
else
{
uint8_t v___x_1583_; 
v___x_1583_ = lean_byte_array_fget(v_b_1446_, v___x_1578_);
v___y_1546_ = v___y_1565_;
v___y_1547_ = v___y_1566_;
v___y_1548_ = v___y_1568_;
v___y_1549_ = v___y_1567_;
v___y_1550_ = v___y_1569_;
v___y_1551_ = v___x_1577_;
v___y_1552_ = v___y_1571_;
v___y_1553_ = v___y_1572_;
v___y_1554_ = v___x_1583_;
goto v___jp_1545_;
}
}
v___jp_1584_:
{
uint64_t v___x_1596_; uint64_t v___x_1597_; uint64_t v___x_1598_; lean_object* v___x_1599_; uint8_t v___x_1600_; 
v___x_1596_ = lean_uint8_to_uint64(v___y_1595_);
v___x_1597_ = lean_uint64_shift_left(v___x_1596_, v___y_1590_);
v___x_1598_ = lean_uint64_lor(v___y_1592_, v___x_1597_);
v___x_1599_ = lean_unsigned_to_nat(2u);
v___x_1600_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_1446_, v___x_1599_);
if (v___x_1600_ == 0)
{
lean_object* v___x_1601_; lean_object* v___x_1602_; uint8_t v___x_1603_; 
v___x_1601_ = lean_box(v___x_1493_);
v___x_1602_ = l_outOfBounds___redArg(v___x_1601_);
lean_dec(v___x_1601_);
v___x_1603_ = lean_unbox(v___x_1602_);
lean_dec(v___x_1602_);
v___y_1565_ = v___y_1585_;
v___y_1566_ = v___y_1586_;
v___y_1567_ = v___y_1588_;
v___y_1568_ = v___y_1587_;
v___y_1569_ = v___y_1589_;
v___y_1570_ = v___x_1598_;
v___y_1571_ = v___y_1591_;
v___y_1572_ = v___y_1594_;
v___y_1573_ = v___y_1593_;
v___y_1574_ = v___x_1603_;
goto v___jp_1564_;
}
else
{
uint8_t v___x_1604_; 
v___x_1604_ = lean_byte_array_fget(v_b_1446_, v___x_1599_);
v___y_1565_ = v___y_1585_;
v___y_1566_ = v___y_1586_;
v___y_1567_ = v___y_1588_;
v___y_1568_ = v___y_1587_;
v___y_1569_ = v___y_1589_;
v___y_1570_ = v___x_1598_;
v___y_1571_ = v___y_1591_;
v___y_1572_ = v___y_1594_;
v___y_1573_ = v___y_1593_;
v___y_1574_ = v___x_1604_;
goto v___jp_1564_;
}
}
v___jp_1605_:
{
uint64_t v___x_1617_; uint64_t v___x_1618_; lean_object* v___x_1619_; uint8_t v___x_1620_; 
v___x_1617_ = lean_uint8_to_uint64(v___y_1616_);
v___x_1618_ = lean_uint64_shift_left(v___x_1617_, v___y_1611_);
v___x_1619_ = lean_unsigned_to_nat(1u);
v___x_1620_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_1446_, v___x_1619_);
if (v___x_1620_ == 0)
{
lean_object* v___x_1621_; lean_object* v___x_1622_; uint8_t v___x_1623_; 
v___x_1621_ = lean_box(v___x_1493_);
v___x_1622_ = l_outOfBounds___redArg(v___x_1621_);
lean_dec(v___x_1621_);
v___x_1623_ = lean_unbox(v___x_1622_);
lean_dec(v___x_1622_);
v___y_1585_ = v___y_1606_;
v___y_1586_ = v___y_1607_;
v___y_1587_ = v___y_1609_;
v___y_1588_ = v___y_1608_;
v___y_1589_ = v___y_1610_;
v___y_1590_ = v___y_1612_;
v___y_1591_ = v___y_1613_;
v___y_1592_ = v___x_1618_;
v___y_1593_ = v___y_1615_;
v___y_1594_ = v___y_1614_;
v___y_1595_ = v___x_1623_;
goto v___jp_1584_;
}
else
{
uint8_t v___x_1624_; 
v___x_1624_ = lean_byte_array_fget(v_b_1446_, v___x_1619_);
v___y_1585_ = v___y_1606_;
v___y_1586_ = v___y_1607_;
v___y_1587_ = v___y_1609_;
v___y_1588_ = v___y_1608_;
v___y_1589_ = v___y_1610_;
v___y_1590_ = v___y_1612_;
v___y_1591_ = v___y_1613_;
v___y_1592_ = v___x_1618_;
v___y_1593_ = v___y_1615_;
v___y_1594_ = v___y_1614_;
v___y_1595_ = v___x_1624_;
goto v___jp_1584_;
}
}
v___jp_1625_:
{
uint64_t v___x_1637_; uint64_t v___x_1638_; lean_object* v___x_1639_; uint8_t v___x_1640_; 
v___x_1637_ = lean_uint8_to_uint64(v___y_1636_);
v___x_1638_ = lean_uint64_lor(v___y_1635_, v___x_1637_);
v___x_1639_ = lean_unsigned_to_nat(0u);
v___x_1640_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_1446_, v___x_1639_);
if (v___x_1640_ == 0)
{
lean_object* v___x_1641_; lean_object* v___x_1642_; uint8_t v___x_1643_; 
v___x_1641_ = lean_box(v___x_1493_);
v___x_1642_ = l_outOfBounds___redArg(v___x_1641_);
lean_dec(v___x_1641_);
v___x_1643_ = lean_unbox(v___x_1642_);
lean_dec(v___x_1642_);
v___y_1606_ = v___y_1626_;
v___y_1607_ = v___y_1627_;
v___y_1608_ = v___x_1638_;
v___y_1609_ = v___y_1628_;
v___y_1610_ = v___y_1629_;
v___y_1611_ = v___y_1630_;
v___y_1612_ = v___y_1631_;
v___y_1613_ = v___y_1632_;
v___y_1614_ = v___y_1634_;
v___y_1615_ = v___y_1633_;
v___y_1616_ = v___x_1643_;
goto v___jp_1605_;
}
else
{
uint8_t v___x_1644_; 
v___x_1644_ = lean_byte_array_fget(v_b_1446_, v___x_1639_);
v___y_1606_ = v___y_1626_;
v___y_1607_ = v___y_1627_;
v___y_1608_ = v___x_1638_;
v___y_1609_ = v___y_1628_;
v___y_1610_ = v___y_1629_;
v___y_1611_ = v___y_1630_;
v___y_1612_ = v___y_1631_;
v___y_1613_ = v___y_1632_;
v___y_1614_ = v___y_1634_;
v___y_1615_ = v___y_1633_;
v___y_1616_ = v___x_1644_;
goto v___jp_1605_;
}
}
v___jp_1645_:
{
uint64_t v___x_1657_; uint64_t v___x_1658_; uint64_t v___x_1659_; lean_object* v___x_1660_; uint8_t v___x_1661_; 
v___x_1657_ = lean_uint8_to_uint64(v___y_1656_);
v___x_1658_ = lean_uint64_shift_left(v___x_1657_, v___y_1649_);
v___x_1659_ = lean_uint64_lor(v___y_1647_, v___x_1658_);
v___x_1660_ = lean_unsigned_to_nat(15u);
v___x_1661_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_1446_, v___x_1660_);
if (v___x_1661_ == 0)
{
lean_object* v___x_1662_; lean_object* v___x_1663_; uint8_t v___x_1664_; 
v___x_1662_ = lean_box(v___x_1493_);
v___x_1663_ = l_outOfBounds___redArg(v___x_1662_);
lean_dec(v___x_1662_);
v___x_1664_ = lean_unbox(v___x_1663_);
lean_dec(v___x_1663_);
v___y_1626_ = v___y_1646_;
v___y_1627_ = v___y_1648_;
v___y_1628_ = v___y_1649_;
v___y_1629_ = v___y_1650_;
v___y_1630_ = v___y_1651_;
v___y_1631_ = v___y_1652_;
v___y_1632_ = v___y_1653_;
v___y_1633_ = v___y_1655_;
v___y_1634_ = v___y_1654_;
v___y_1635_ = v___x_1659_;
v___y_1636_ = v___x_1664_;
goto v___jp_1625_;
}
else
{
uint8_t v___x_1665_; 
v___x_1665_ = lean_byte_array_fget(v_b_1446_, v___x_1660_);
v___y_1626_ = v___y_1646_;
v___y_1627_ = v___y_1648_;
v___y_1628_ = v___y_1649_;
v___y_1629_ = v___y_1650_;
v___y_1630_ = v___y_1651_;
v___y_1631_ = v___y_1652_;
v___y_1632_ = v___y_1653_;
v___y_1633_ = v___y_1655_;
v___y_1634_ = v___y_1654_;
v___y_1635_ = v___x_1659_;
v___y_1636_ = v___x_1665_;
goto v___jp_1625_;
}
}
v___jp_1666_:
{
uint64_t v___x_1678_; uint64_t v___x_1679_; uint64_t v___x_1680_; lean_object* v___x_1681_; uint8_t v___x_1682_; 
v___x_1678_ = lean_uint8_to_uint64(v___y_1677_);
v___x_1679_ = lean_uint64_shift_left(v___x_1678_, v___y_1667_);
v___x_1680_ = lean_uint64_lor(v___y_1670_, v___x_1679_);
v___x_1681_ = lean_unsigned_to_nat(14u);
v___x_1682_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_1446_, v___x_1681_);
if (v___x_1682_ == 0)
{
lean_object* v___x_1683_; lean_object* v___x_1684_; uint8_t v___x_1685_; 
v___x_1683_ = lean_box(v___x_1493_);
v___x_1684_ = l_outOfBounds___redArg(v___x_1683_);
lean_dec(v___x_1683_);
v___x_1685_ = lean_unbox(v___x_1684_);
lean_dec(v___x_1684_);
v___y_1646_ = v___y_1667_;
v___y_1647_ = v___x_1680_;
v___y_1648_ = v___y_1668_;
v___y_1649_ = v___y_1669_;
v___y_1650_ = v___y_1671_;
v___y_1651_ = v___y_1672_;
v___y_1652_ = v___y_1673_;
v___y_1653_ = v___y_1674_;
v___y_1654_ = v___y_1676_;
v___y_1655_ = v___y_1675_;
v___y_1656_ = v___x_1685_;
goto v___jp_1645_;
}
else
{
uint8_t v___x_1686_; 
v___x_1686_ = lean_byte_array_fget(v_b_1446_, v___x_1681_);
v___y_1646_ = v___y_1667_;
v___y_1647_ = v___x_1680_;
v___y_1648_ = v___y_1668_;
v___y_1649_ = v___y_1669_;
v___y_1650_ = v___y_1671_;
v___y_1651_ = v___y_1672_;
v___y_1652_ = v___y_1673_;
v___y_1653_ = v___y_1674_;
v___y_1654_ = v___y_1676_;
v___y_1655_ = v___y_1675_;
v___y_1656_ = v___x_1686_;
goto v___jp_1645_;
}
}
v___jp_1687_:
{
uint64_t v___x_1699_; uint64_t v___x_1700_; uint64_t v___x_1701_; lean_object* v___x_1702_; uint8_t v___x_1703_; 
v___x_1699_ = lean_uint8_to_uint64(v___y_1698_);
v___x_1700_ = lean_uint64_shift_left(v___x_1699_, v___y_1697_);
v___x_1701_ = lean_uint64_lor(v___y_1689_, v___x_1700_);
v___x_1702_ = lean_unsigned_to_nat(13u);
v___x_1703_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_1446_, v___x_1702_);
if (v___x_1703_ == 0)
{
lean_object* v___x_1704_; lean_object* v___x_1705_; uint8_t v___x_1706_; 
v___x_1704_ = lean_box(v___x_1493_);
v___x_1705_ = l_outOfBounds___redArg(v___x_1704_);
lean_dec(v___x_1704_);
v___x_1706_ = lean_unbox(v___x_1705_);
lean_dec(v___x_1705_);
v___y_1667_ = v___y_1688_;
v___y_1668_ = v___y_1690_;
v___y_1669_ = v___y_1691_;
v___y_1670_ = v___x_1701_;
v___y_1671_ = v___y_1692_;
v___y_1672_ = v___y_1693_;
v___y_1673_ = v___y_1694_;
v___y_1674_ = v___y_1695_;
v___y_1675_ = v___y_1696_;
v___y_1676_ = v___y_1697_;
v___y_1677_ = v___x_1706_;
goto v___jp_1666_;
}
else
{
uint8_t v___x_1707_; 
v___x_1707_ = lean_byte_array_fget(v_b_1446_, v___x_1702_);
v___y_1667_ = v___y_1688_;
v___y_1668_ = v___y_1690_;
v___y_1669_ = v___y_1691_;
v___y_1670_ = v___x_1701_;
v___y_1671_ = v___y_1692_;
v___y_1672_ = v___y_1693_;
v___y_1673_ = v___y_1694_;
v___y_1674_ = v___y_1695_;
v___y_1675_ = v___y_1696_;
v___y_1676_ = v___y_1697_;
v___y_1677_ = v___x_1707_;
goto v___jp_1666_;
}
}
v___jp_1708_:
{
uint64_t v___x_1720_; uint64_t v___x_1721_; uint64_t v___x_1722_; lean_object* v___x_1723_; uint8_t v___x_1724_; 
v___x_1720_ = lean_uint8_to_uint64(v___y_1719_);
v___x_1721_ = lean_uint64_shift_left(v___x_1720_, v___y_1715_);
v___x_1722_ = lean_uint64_lor(v___y_1718_, v___x_1721_);
v___x_1723_ = lean_unsigned_to_nat(12u);
v___x_1724_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_1446_, v___x_1723_);
if (v___x_1724_ == 0)
{
lean_object* v___x_1725_; lean_object* v___x_1726_; uint8_t v___x_1727_; 
v___x_1725_ = lean_box(v___x_1493_);
v___x_1726_ = l_outOfBounds___redArg(v___x_1725_);
lean_dec(v___x_1725_);
v___x_1727_ = lean_unbox(v___x_1726_);
lean_dec(v___x_1726_);
v___y_1688_ = v___y_1709_;
v___y_1689_ = v___x_1722_;
v___y_1690_ = v___y_1710_;
v___y_1691_ = v___y_1711_;
v___y_1692_ = v___y_1712_;
v___y_1693_ = v___y_1713_;
v___y_1694_ = v___y_1714_;
v___y_1695_ = v___y_1715_;
v___y_1696_ = v___y_1717_;
v___y_1697_ = v___y_1716_;
v___y_1698_ = v___x_1727_;
goto v___jp_1687_;
}
else
{
uint8_t v___x_1728_; 
v___x_1728_ = lean_byte_array_fget(v_b_1446_, v___x_1723_);
v___y_1688_ = v___y_1709_;
v___y_1689_ = v___x_1722_;
v___y_1690_ = v___y_1710_;
v___y_1691_ = v___y_1711_;
v___y_1692_ = v___y_1712_;
v___y_1693_ = v___y_1713_;
v___y_1694_ = v___y_1714_;
v___y_1695_ = v___y_1715_;
v___y_1696_ = v___y_1717_;
v___y_1697_ = v___y_1716_;
v___y_1698_ = v___x_1728_;
goto v___jp_1687_;
}
}
v___jp_1729_:
{
uint64_t v___x_1741_; uint64_t v___x_1742_; uint64_t v___x_1743_; lean_object* v___x_1744_; uint8_t v___x_1745_; 
v___x_1741_ = lean_uint8_to_uint64(v___y_1740_);
v___x_1742_ = lean_uint64_shift_left(v___x_1741_, v___y_1739_);
v___x_1743_ = lean_uint64_lor(v___y_1735_, v___x_1742_);
v___x_1744_ = lean_unsigned_to_nat(11u);
v___x_1745_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_1446_, v___x_1744_);
if (v___x_1745_ == 0)
{
lean_object* v___x_1746_; lean_object* v___x_1747_; uint8_t v___x_1748_; 
v___x_1746_ = lean_box(v___x_1493_);
v___x_1747_ = l_outOfBounds___redArg(v___x_1746_);
lean_dec(v___x_1746_);
v___x_1748_ = lean_unbox(v___x_1747_);
lean_dec(v___x_1747_);
v___y_1709_ = v___y_1730_;
v___y_1710_ = v___y_1731_;
v___y_1711_ = v___y_1732_;
v___y_1712_ = v___y_1733_;
v___y_1713_ = v___y_1734_;
v___y_1714_ = v___y_1736_;
v___y_1715_ = v___y_1737_;
v___y_1716_ = v___y_1738_;
v___y_1717_ = v___y_1739_;
v___y_1718_ = v___x_1743_;
v___y_1719_ = v___x_1748_;
goto v___jp_1708_;
}
else
{
uint8_t v___x_1749_; 
v___x_1749_ = lean_byte_array_fget(v_b_1446_, v___x_1744_);
v___y_1709_ = v___y_1730_;
v___y_1710_ = v___y_1731_;
v___y_1711_ = v___y_1732_;
v___y_1712_ = v___y_1733_;
v___y_1713_ = v___y_1734_;
v___y_1714_ = v___y_1736_;
v___y_1715_ = v___y_1737_;
v___y_1716_ = v___y_1738_;
v___y_1717_ = v___y_1739_;
v___y_1718_ = v___x_1743_;
v___y_1719_ = v___x_1749_;
goto v___jp_1708_;
}
}
v___jp_1750_:
{
uint64_t v___x_1762_; uint64_t v___x_1763_; uint64_t v___x_1764_; lean_object* v___x_1765_; uint8_t v___x_1766_; 
v___x_1762_ = lean_uint8_to_uint64(v___y_1761_);
v___x_1763_ = lean_uint64_shift_left(v___x_1762_, v___y_1756_);
v___x_1764_ = lean_uint64_lor(v___y_1758_, v___x_1763_);
v___x_1765_ = lean_unsigned_to_nat(10u);
v___x_1766_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_1446_, v___x_1765_);
if (v___x_1766_ == 0)
{
lean_object* v___x_1767_; lean_object* v___x_1768_; uint8_t v___x_1769_; 
v___x_1767_ = lean_box(v___x_1493_);
v___x_1768_ = l_outOfBounds___redArg(v___x_1767_);
lean_dec(v___x_1767_);
v___x_1769_ = lean_unbox(v___x_1768_);
lean_dec(v___x_1768_);
v___y_1730_ = v___y_1751_;
v___y_1731_ = v___y_1752_;
v___y_1732_ = v___y_1753_;
v___y_1733_ = v___y_1754_;
v___y_1734_ = v___y_1755_;
v___y_1735_ = v___x_1764_;
v___y_1736_ = v___y_1756_;
v___y_1737_ = v___y_1757_;
v___y_1738_ = v___y_1760_;
v___y_1739_ = v___y_1759_;
v___y_1740_ = v___x_1769_;
goto v___jp_1729_;
}
else
{
uint8_t v___x_1770_; 
v___x_1770_ = lean_byte_array_fget(v_b_1446_, v___x_1765_);
v___y_1730_ = v___y_1751_;
v___y_1731_ = v___y_1752_;
v___y_1732_ = v___y_1753_;
v___y_1733_ = v___y_1754_;
v___y_1734_ = v___y_1755_;
v___y_1735_ = v___x_1764_;
v___y_1736_ = v___y_1756_;
v___y_1737_ = v___y_1757_;
v___y_1738_ = v___y_1760_;
v___y_1739_ = v___y_1759_;
v___y_1740_ = v___x_1770_;
goto v___jp_1729_;
}
}
v___jp_1771_:
{
uint64_t v___x_1782_; uint64_t v___x_1783_; lean_object* v___x_1784_; uint8_t v___x_1785_; 
v___x_1782_ = lean_uint8_to_uint64(v___y_1781_);
v___x_1783_ = lean_uint64_shift_left(v___x_1782_, v___y_1776_);
v___x_1784_ = lean_unsigned_to_nat(9u);
v___x_1785_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_1446_, v___x_1784_);
if (v___x_1785_ == 0)
{
lean_object* v___x_1786_; lean_object* v___x_1787_; uint8_t v___x_1788_; 
v___x_1786_ = lean_box(v___x_1493_);
v___x_1787_ = l_outOfBounds___redArg(v___x_1786_);
lean_dec(v___x_1786_);
v___x_1788_ = lean_unbox(v___x_1787_);
lean_dec(v___x_1787_);
v___y_1751_ = v___y_1772_;
v___y_1752_ = v___y_1773_;
v___y_1753_ = v___y_1774_;
v___y_1754_ = v___y_1775_;
v___y_1755_ = v___y_1776_;
v___y_1756_ = v___y_1777_;
v___y_1757_ = v___y_1778_;
v___y_1758_ = v___x_1783_;
v___y_1759_ = v___y_1780_;
v___y_1760_ = v___y_1779_;
v___y_1761_ = v___x_1788_;
goto v___jp_1750_;
}
else
{
uint8_t v___x_1789_; 
v___x_1789_ = lean_byte_array_fget(v_b_1446_, v___x_1784_);
v___y_1751_ = v___y_1772_;
v___y_1752_ = v___y_1773_;
v___y_1753_ = v___y_1774_;
v___y_1754_ = v___y_1775_;
v___y_1755_ = v___y_1776_;
v___y_1756_ = v___y_1777_;
v___y_1757_ = v___y_1778_;
v___y_1758_ = v___x_1783_;
v___y_1759_ = v___y_1780_;
v___y_1760_ = v___y_1779_;
v___y_1761_ = v___x_1789_;
goto v___jp_1750_;
}
}
v___jp_1790_:
{
uint64_t v___x_1801_; uint64_t v___x_1802_; lean_object* v___x_1803_; uint8_t v___x_1804_; 
v___x_1801_ = lean_uint8_to_uint64(v___y_1800_);
v___x_1802_ = lean_uint64_lor(v___y_1793_, v___x_1801_);
v___x_1803_ = lean_unsigned_to_nat(8u);
v___x_1804_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_1446_, v___x_1803_);
if (v___x_1804_ == 0)
{
lean_object* v___x_1805_; lean_object* v___x_1806_; uint8_t v___x_1807_; 
v___x_1805_ = lean_box(v___x_1493_);
v___x_1806_ = l_outOfBounds___redArg(v___x_1805_);
lean_dec(v___x_1805_);
v___x_1807_ = lean_unbox(v___x_1806_);
lean_dec(v___x_1806_);
v___y_1772_ = v___y_1791_;
v___y_1773_ = v___x_1802_;
v___y_1774_ = v___y_1792_;
v___y_1775_ = v___y_1794_;
v___y_1776_ = v___y_1795_;
v___y_1777_ = v___y_1796_;
v___y_1778_ = v___y_1797_;
v___y_1779_ = v___y_1799_;
v___y_1780_ = v___y_1798_;
v___y_1781_ = v___x_1807_;
goto v___jp_1771_;
}
else
{
uint8_t v___x_1808_; 
v___x_1808_ = lean_byte_array_fget(v_b_1446_, v___x_1803_);
v___y_1772_ = v___y_1791_;
v___y_1773_ = v___x_1802_;
v___y_1774_ = v___y_1792_;
v___y_1775_ = v___y_1794_;
v___y_1776_ = v___y_1795_;
v___y_1777_ = v___y_1796_;
v___y_1778_ = v___y_1797_;
v___y_1779_ = v___y_1799_;
v___y_1780_ = v___y_1798_;
v___y_1781_ = v___x_1808_;
goto v___jp_1771_;
}
}
v___jp_1809_:
{
uint64_t v___x_1820_; uint64_t v___x_1821_; uint64_t v___x_1822_; lean_object* v___x_1823_; uint8_t v___x_1824_; 
v___x_1820_ = lean_uint8_to_uint64(v___y_1819_);
v___x_1821_ = lean_uint64_shift_left(v___x_1820_, v___y_1811_);
v___x_1822_ = lean_uint64_lor(v___y_1816_, v___x_1821_);
v___x_1823_ = lean_unsigned_to_nat(23u);
v___x_1824_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_1446_, v___x_1823_);
if (v___x_1824_ == 0)
{
lean_object* v___x_1825_; lean_object* v___x_1826_; uint8_t v___x_1827_; 
v___x_1825_ = lean_box(v___x_1493_);
v___x_1826_ = l_outOfBounds___redArg(v___x_1825_);
lean_dec(v___x_1825_);
v___x_1827_ = lean_unbox(v___x_1826_);
lean_dec(v___x_1826_);
v___y_1791_ = v___y_1810_;
v___y_1792_ = v___y_1811_;
v___y_1793_ = v___x_1822_;
v___y_1794_ = v___y_1812_;
v___y_1795_ = v___y_1813_;
v___y_1796_ = v___y_1814_;
v___y_1797_ = v___y_1815_;
v___y_1798_ = v___y_1818_;
v___y_1799_ = v___y_1817_;
v___y_1800_ = v___x_1827_;
goto v___jp_1790_;
}
else
{
uint8_t v___x_1828_; 
v___x_1828_ = lean_byte_array_fget(v_b_1446_, v___x_1823_);
v___y_1791_ = v___y_1810_;
v___y_1792_ = v___y_1811_;
v___y_1793_ = v___x_1822_;
v___y_1794_ = v___y_1812_;
v___y_1795_ = v___y_1813_;
v___y_1796_ = v___y_1814_;
v___y_1797_ = v___y_1815_;
v___y_1798_ = v___y_1818_;
v___y_1799_ = v___y_1817_;
v___y_1800_ = v___x_1828_;
goto v___jp_1790_;
}
}
v___jp_1829_:
{
uint64_t v___x_1840_; uint64_t v___x_1841_; uint64_t v___x_1842_; lean_object* v___x_1843_; uint8_t v___x_1844_; 
v___x_1840_ = lean_uint8_to_uint64(v___y_1839_);
v___x_1841_ = lean_uint64_shift_left(v___x_1840_, v___y_1830_);
v___x_1842_ = lean_uint64_lor(v___y_1835_, v___x_1841_);
v___x_1843_ = lean_unsigned_to_nat(22u);
v___x_1844_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_1446_, v___x_1843_);
if (v___x_1844_ == 0)
{
lean_object* v___x_1845_; lean_object* v___x_1846_; uint8_t v___x_1847_; 
v___x_1845_ = lean_box(v___x_1493_);
v___x_1846_ = l_outOfBounds___redArg(v___x_1845_);
lean_dec(v___x_1845_);
v___x_1847_ = lean_unbox(v___x_1846_);
lean_dec(v___x_1846_);
v___y_1810_ = v___y_1830_;
v___y_1811_ = v___y_1831_;
v___y_1812_ = v___y_1832_;
v___y_1813_ = v___y_1833_;
v___y_1814_ = v___y_1834_;
v___y_1815_ = v___y_1836_;
v___y_1816_ = v___x_1842_;
v___y_1817_ = v___y_1838_;
v___y_1818_ = v___y_1837_;
v___y_1819_ = v___x_1847_;
goto v___jp_1809_;
}
else
{
uint8_t v___x_1848_; 
v___x_1848_ = lean_byte_array_fget(v_b_1446_, v___x_1843_);
v___y_1810_ = v___y_1830_;
v___y_1811_ = v___y_1831_;
v___y_1812_ = v___y_1832_;
v___y_1813_ = v___y_1833_;
v___y_1814_ = v___y_1834_;
v___y_1815_ = v___y_1836_;
v___y_1816_ = v___x_1842_;
v___y_1817_ = v___y_1838_;
v___y_1818_ = v___y_1837_;
v___y_1819_ = v___x_1848_;
goto v___jp_1809_;
}
}
v___jp_1849_:
{
uint64_t v___x_1860_; uint64_t v___x_1861_; uint64_t v___x_1862_; lean_object* v___x_1863_; uint8_t v___x_1864_; 
v___x_1860_ = lean_uint8_to_uint64(v___y_1859_);
v___x_1861_ = lean_uint64_shift_left(v___x_1860_, v___y_1858_);
v___x_1862_ = lean_uint64_lor(v___y_1854_, v___x_1861_);
v___x_1863_ = lean_unsigned_to_nat(21u);
v___x_1864_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_1446_, v___x_1863_);
if (v___x_1864_ == 0)
{
lean_object* v___x_1865_; lean_object* v___x_1866_; uint8_t v___x_1867_; 
v___x_1865_ = lean_box(v___x_1493_);
v___x_1866_ = l_outOfBounds___redArg(v___x_1865_);
lean_dec(v___x_1865_);
v___x_1867_ = lean_unbox(v___x_1866_);
lean_dec(v___x_1866_);
v___y_1830_ = v___y_1850_;
v___y_1831_ = v___y_1851_;
v___y_1832_ = v___y_1852_;
v___y_1833_ = v___y_1853_;
v___y_1834_ = v___y_1855_;
v___y_1835_ = v___x_1862_;
v___y_1836_ = v___y_1856_;
v___y_1837_ = v___y_1857_;
v___y_1838_ = v___y_1858_;
v___y_1839_ = v___x_1867_;
goto v___jp_1829_;
}
else
{
uint8_t v___x_1868_; 
v___x_1868_ = lean_byte_array_fget(v_b_1446_, v___x_1863_);
v___y_1830_ = v___y_1850_;
v___y_1831_ = v___y_1851_;
v___y_1832_ = v___y_1852_;
v___y_1833_ = v___y_1853_;
v___y_1834_ = v___y_1855_;
v___y_1835_ = v___x_1862_;
v___y_1836_ = v___y_1856_;
v___y_1837_ = v___y_1857_;
v___y_1838_ = v___y_1858_;
v___y_1839_ = v___x_1868_;
goto v___jp_1829_;
}
}
v___jp_1869_:
{
uint64_t v___x_1880_; uint64_t v___x_1881_; uint64_t v___x_1882_; lean_object* v___x_1883_; uint8_t v___x_1884_; 
v___x_1880_ = lean_uint8_to_uint64(v___y_1879_);
v___x_1881_ = lean_uint64_shift_left(v___x_1880_, v___y_1876_);
v___x_1882_ = lean_uint64_lor(v___y_1871_, v___x_1881_);
v___x_1883_ = lean_unsigned_to_nat(20u);
v___x_1884_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_1446_, v___x_1883_);
if (v___x_1884_ == 0)
{
lean_object* v___x_1885_; lean_object* v___x_1886_; uint8_t v___x_1887_; 
v___x_1885_ = lean_box(v___x_1493_);
v___x_1886_ = l_outOfBounds___redArg(v___x_1885_);
lean_dec(v___x_1885_);
v___x_1887_ = lean_unbox(v___x_1886_);
lean_dec(v___x_1886_);
v___y_1850_ = v___y_1870_;
v___y_1851_ = v___y_1872_;
v___y_1852_ = v___y_1873_;
v___y_1853_ = v___y_1874_;
v___y_1854_ = v___x_1882_;
v___y_1855_ = v___y_1875_;
v___y_1856_ = v___y_1876_;
v___y_1857_ = v___y_1878_;
v___y_1858_ = v___y_1877_;
v___y_1859_ = v___x_1887_;
goto v___jp_1849_;
}
else
{
uint8_t v___x_1888_; 
v___x_1888_ = lean_byte_array_fget(v_b_1446_, v___x_1883_);
v___y_1850_ = v___y_1870_;
v___y_1851_ = v___y_1872_;
v___y_1852_ = v___y_1873_;
v___y_1853_ = v___y_1874_;
v___y_1854_ = v___x_1882_;
v___y_1855_ = v___y_1875_;
v___y_1856_ = v___y_1876_;
v___y_1857_ = v___y_1878_;
v___y_1858_ = v___y_1877_;
v___y_1859_ = v___x_1888_;
goto v___jp_1849_;
}
}
v___jp_1889_:
{
uint64_t v___x_1900_; uint64_t v___x_1901_; uint64_t v___x_1902_; lean_object* v___x_1903_; uint8_t v___x_1904_; 
v___x_1900_ = lean_uint8_to_uint64(v___y_1899_);
v___x_1901_ = lean_uint64_shift_left(v___x_1900_, v___y_1898_);
v___x_1902_ = lean_uint64_lor(v___y_1896_, v___x_1901_);
v___x_1903_ = lean_unsigned_to_nat(19u);
v___x_1904_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_1446_, v___x_1903_);
if (v___x_1904_ == 0)
{
lean_object* v___x_1905_; lean_object* v___x_1906_; uint8_t v___x_1907_; 
v___x_1905_ = lean_box(v___x_1493_);
v___x_1906_ = l_outOfBounds___redArg(v___x_1905_);
lean_dec(v___x_1905_);
v___x_1907_ = lean_unbox(v___x_1906_);
lean_dec(v___x_1906_);
v___y_1870_ = v___y_1890_;
v___y_1871_ = v___x_1902_;
v___y_1872_ = v___y_1891_;
v___y_1873_ = v___y_1892_;
v___y_1874_ = v___y_1893_;
v___y_1875_ = v___y_1894_;
v___y_1876_ = v___y_1895_;
v___y_1877_ = v___y_1897_;
v___y_1878_ = v___y_1898_;
v___y_1879_ = v___x_1907_;
goto v___jp_1869_;
}
else
{
uint8_t v___x_1908_; 
v___x_1908_ = lean_byte_array_fget(v_b_1446_, v___x_1903_);
v___y_1870_ = v___y_1890_;
v___y_1871_ = v___x_1902_;
v___y_1872_ = v___y_1891_;
v___y_1873_ = v___y_1892_;
v___y_1874_ = v___y_1893_;
v___y_1875_ = v___y_1894_;
v___y_1876_ = v___y_1895_;
v___y_1877_ = v___y_1897_;
v___y_1878_ = v___y_1898_;
v___y_1879_ = v___x_1908_;
goto v___jp_1869_;
}
}
v___jp_1909_:
{
uint64_t v___x_1920_; uint64_t v___x_1921_; uint64_t v___x_1922_; lean_object* v___x_1923_; uint8_t v___x_1924_; 
v___x_1920_ = lean_uint8_to_uint64(v___y_1919_);
v___x_1921_ = lean_uint64_shift_left(v___x_1920_, v___y_1915_);
v___x_1922_ = lean_uint64_lor(v___y_1912_, v___x_1921_);
v___x_1923_ = lean_unsigned_to_nat(18u);
v___x_1924_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_1446_, v___x_1923_);
if (v___x_1924_ == 0)
{
lean_object* v___x_1925_; lean_object* v___x_1926_; uint8_t v___x_1927_; 
v___x_1925_ = lean_box(v___x_1493_);
v___x_1926_ = l_outOfBounds___redArg(v___x_1925_);
lean_dec(v___x_1925_);
v___x_1927_ = lean_unbox(v___x_1926_);
lean_dec(v___x_1926_);
v___y_1890_ = v___y_1910_;
v___y_1891_ = v___y_1911_;
v___y_1892_ = v___y_1913_;
v___y_1893_ = v___y_1914_;
v___y_1894_ = v___y_1915_;
v___y_1895_ = v___y_1916_;
v___y_1896_ = v___x_1922_;
v___y_1897_ = v___y_1918_;
v___y_1898_ = v___y_1917_;
v___y_1899_ = v___x_1927_;
goto v___jp_1889_;
}
else
{
uint8_t v___x_1928_; 
v___x_1928_ = lean_byte_array_fget(v_b_1446_, v___x_1923_);
v___y_1890_ = v___y_1910_;
v___y_1891_ = v___y_1911_;
v___y_1892_ = v___y_1913_;
v___y_1893_ = v___y_1914_;
v___y_1894_ = v___y_1915_;
v___y_1895_ = v___y_1916_;
v___y_1896_ = v___x_1922_;
v___y_1897_ = v___y_1918_;
v___y_1898_ = v___y_1917_;
v___y_1899_ = v___x_1928_;
goto v___jp_1889_;
}
}
v___jp_1929_:
{
uint64_t v___x_1939_; uint64_t v___x_1940_; lean_object* v___x_1941_; uint8_t v___x_1942_; 
v___x_1939_ = lean_uint8_to_uint64(v___y_1938_);
v___x_1940_ = lean_uint64_shift_left(v___x_1939_, v___y_1933_);
v___x_1941_ = lean_unsigned_to_nat(17u);
v___x_1942_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_1446_, v___x_1941_);
if (v___x_1942_ == 0)
{
lean_object* v___x_1943_; lean_object* v___x_1944_; uint8_t v___x_1945_; 
v___x_1943_ = lean_box(v___x_1493_);
v___x_1944_ = l_outOfBounds___redArg(v___x_1943_);
lean_dec(v___x_1943_);
v___x_1945_ = lean_unbox(v___x_1944_);
lean_dec(v___x_1944_);
v___y_1910_ = v___y_1930_;
v___y_1911_ = v___y_1931_;
v___y_1912_ = v___x_1940_;
v___y_1913_ = v___y_1932_;
v___y_1914_ = v___y_1933_;
v___y_1915_ = v___y_1934_;
v___y_1916_ = v___y_1935_;
v___y_1917_ = v___y_1937_;
v___y_1918_ = v___y_1936_;
v___y_1919_ = v___x_1945_;
goto v___jp_1909_;
}
else
{
uint8_t v___x_1946_; 
v___x_1946_ = lean_byte_array_fget(v_b_1446_, v___x_1941_);
v___y_1910_ = v___y_1930_;
v___y_1911_ = v___y_1931_;
v___y_1912_ = v___x_1940_;
v___y_1913_ = v___y_1932_;
v___y_1914_ = v___y_1933_;
v___y_1915_ = v___y_1934_;
v___y_1916_ = v___y_1935_;
v___y_1917_ = v___y_1937_;
v___y_1918_ = v___y_1936_;
v___y_1919_ = v___x_1946_;
goto v___jp_1909_;
}
}
v___jp_1947_:
{
uint64_t v___x_1957_; uint64_t v___x_1958_; lean_object* v___x_1959_; uint8_t v___x_1960_; 
v___x_1957_ = lean_uint8_to_uint64(v___y_1956_);
v___x_1958_ = lean_uint64_lor(v___y_1949_, v___x_1957_);
v___x_1959_ = lean_unsigned_to_nat(16u);
v___x_1960_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_1446_, v___x_1959_);
if (v___x_1960_ == 0)
{
lean_object* v___x_1961_; lean_object* v___x_1962_; uint8_t v___x_1963_; 
v___x_1961_ = lean_box(v___x_1493_);
v___x_1962_ = l_outOfBounds___redArg(v___x_1961_);
lean_dec(v___x_1961_);
v___x_1963_ = lean_unbox(v___x_1962_);
lean_dec(v___x_1962_);
v___y_1930_ = v___y_1948_;
v___y_1931_ = v___y_1950_;
v___y_1932_ = v___x_1958_;
v___y_1933_ = v___y_1951_;
v___y_1934_ = v___y_1952_;
v___y_1935_ = v___y_1953_;
v___y_1936_ = v___y_1955_;
v___y_1937_ = v___y_1954_;
v___y_1938_ = v___x_1963_;
goto v___jp_1929_;
}
else
{
uint8_t v___x_1964_; 
v___x_1964_ = lean_byte_array_fget(v_b_1446_, v___x_1959_);
v___y_1930_ = v___y_1948_;
v___y_1931_ = v___y_1950_;
v___y_1932_ = v___x_1958_;
v___y_1933_ = v___y_1951_;
v___y_1934_ = v___y_1952_;
v___y_1935_ = v___y_1953_;
v___y_1936_ = v___y_1955_;
v___y_1937_ = v___y_1954_;
v___y_1938_ = v___x_1964_;
goto v___jp_1929_;
}
}
v___jp_1965_:
{
uint64_t v___x_1974_; uint64_t v___x_1975_; uint64_t v___x_1976_; uint64_t v___x_1977_; lean_object* v___x_1978_; uint8_t v___x_1979_; 
v___x_1974_ = lean_uint8_to_uint64(v___y_1973_);
v___x_1975_ = 8ULL;
v___x_1976_ = lean_uint64_shift_left(v___x_1974_, v___x_1975_);
v___x_1977_ = lean_uint64_lor(v___y_1968_, v___x_1976_);
v___x_1978_ = lean_unsigned_to_nat(31u);
v___x_1979_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_1446_, v___x_1978_);
if (v___x_1979_ == 0)
{
lean_object* v___x_1980_; lean_object* v___x_1981_; uint8_t v___x_1982_; 
v___x_1980_ = lean_box(v___x_1493_);
v___x_1981_ = l_outOfBounds___redArg(v___x_1980_);
lean_dec(v___x_1980_);
v___x_1982_ = lean_unbox(v___x_1981_);
lean_dec(v___x_1981_);
v___y_1948_ = v___y_1966_;
v___y_1949_ = v___x_1977_;
v___y_1950_ = v___x_1975_;
v___y_1951_ = v___y_1967_;
v___y_1952_ = v___y_1969_;
v___y_1953_ = v___y_1970_;
v___y_1954_ = v___y_1972_;
v___y_1955_ = v___y_1971_;
v___y_1956_ = v___x_1982_;
goto v___jp_1947_;
}
else
{
uint8_t v___x_1983_; 
v___x_1983_ = lean_byte_array_fget(v_b_1446_, v___x_1978_);
v___y_1948_ = v___y_1966_;
v___y_1949_ = v___x_1977_;
v___y_1950_ = v___x_1975_;
v___y_1951_ = v___y_1967_;
v___y_1952_ = v___y_1969_;
v___y_1953_ = v___y_1970_;
v___y_1954_ = v___y_1972_;
v___y_1955_ = v___y_1971_;
v___y_1956_ = v___x_1983_;
goto v___jp_1947_;
}
}
v___jp_1984_:
{
uint64_t v___x_1992_; uint64_t v___x_1993_; uint64_t v___x_1994_; uint64_t v___x_1995_; lean_object* v___x_1996_; uint8_t v___x_1997_; 
v___x_1992_ = lean_uint8_to_uint64(v___y_1991_);
v___x_1993_ = 16ULL;
v___x_1994_ = lean_uint64_shift_left(v___x_1992_, v___x_1993_);
v___x_1995_ = lean_uint64_lor(v___y_1985_, v___x_1994_);
v___x_1996_ = lean_unsigned_to_nat(30u);
v___x_1997_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_1446_, v___x_1996_);
if (v___x_1997_ == 0)
{
lean_object* v___x_1998_; lean_object* v___x_1999_; uint8_t v___x_2000_; 
v___x_1998_ = lean_box(v___x_1493_);
v___x_1999_ = l_outOfBounds___redArg(v___x_1998_);
lean_dec(v___x_1998_);
v___x_2000_ = lean_unbox(v___x_1999_);
lean_dec(v___x_1999_);
v___y_1966_ = v___x_1993_;
v___y_1967_ = v___y_1986_;
v___y_1968_ = v___x_1995_;
v___y_1969_ = v___y_1987_;
v___y_1970_ = v___y_1988_;
v___y_1971_ = v___y_1990_;
v___y_1972_ = v___y_1989_;
v___y_1973_ = v___x_2000_;
goto v___jp_1965_;
}
else
{
uint8_t v___x_2001_; 
v___x_2001_ = lean_byte_array_fget(v_b_1446_, v___x_1996_);
v___y_1966_ = v___x_1993_;
v___y_1967_ = v___y_1986_;
v___y_1968_ = v___x_1995_;
v___y_1969_ = v___y_1987_;
v___y_1970_ = v___y_1988_;
v___y_1971_ = v___y_1990_;
v___y_1972_ = v___y_1989_;
v___y_1973_ = v___x_2001_;
goto v___jp_1965_;
}
}
v___jp_2002_:
{
uint64_t v___x_2009_; uint64_t v___x_2010_; uint64_t v___x_2011_; uint64_t v___x_2012_; lean_object* v___x_2013_; uint8_t v___x_2014_; 
v___x_2009_ = lean_uint8_to_uint64(v___y_2008_);
v___x_2010_ = 24ULL;
v___x_2011_ = lean_uint64_shift_left(v___x_2009_, v___x_2010_);
v___x_2012_ = lean_uint64_lor(v___y_2007_, v___x_2011_);
v___x_2013_ = lean_unsigned_to_nat(29u);
v___x_2014_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_1446_, v___x_2013_);
if (v___x_2014_ == 0)
{
lean_object* v___x_2015_; lean_object* v___x_2016_; uint8_t v___x_2017_; 
v___x_2015_ = lean_box(v___x_1493_);
v___x_2016_ = l_outOfBounds___redArg(v___x_2015_);
lean_dec(v___x_2015_);
v___x_2017_ = lean_unbox(v___x_2016_);
lean_dec(v___x_2016_);
v___y_1985_ = v___x_2012_;
v___y_1986_ = v___y_2003_;
v___y_1987_ = v___y_2004_;
v___y_1988_ = v___y_2005_;
v___y_1989_ = v___y_2006_;
v___y_1990_ = v___x_2010_;
v___y_1991_ = v___x_2017_;
goto v___jp_1984_;
}
else
{
uint8_t v___x_2018_; 
v___x_2018_ = lean_byte_array_fget(v_b_1446_, v___x_2013_);
v___y_1985_ = v___x_2012_;
v___y_1986_ = v___y_2003_;
v___y_1987_ = v___y_2004_;
v___y_1988_ = v___y_2005_;
v___y_1989_ = v___y_2006_;
v___y_1990_ = v___x_2010_;
v___y_1991_ = v___x_2018_;
goto v___jp_1984_;
}
}
v___jp_2019_:
{
uint64_t v___x_2025_; uint64_t v___x_2026_; uint64_t v___x_2027_; uint64_t v___x_2028_; lean_object* v___x_2029_; uint8_t v___x_2030_; 
v___x_2025_ = lean_uint8_to_uint64(v___y_2024_);
v___x_2026_ = 32ULL;
v___x_2027_ = lean_uint64_shift_left(v___x_2025_, v___x_2026_);
v___x_2028_ = lean_uint64_lor(v___y_2022_, v___x_2027_);
v___x_2029_ = lean_unsigned_to_nat(28u);
v___x_2030_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_1446_, v___x_2029_);
if (v___x_2030_ == 0)
{
lean_object* v___x_2031_; lean_object* v___x_2032_; uint8_t v___x_2033_; 
v___x_2031_ = lean_box(v___x_1493_);
v___x_2032_ = l_outOfBounds___redArg(v___x_2031_);
lean_dec(v___x_2031_);
v___x_2033_ = lean_unbox(v___x_2032_);
lean_dec(v___x_2032_);
v___y_2003_ = v___y_2020_;
v___y_2004_ = v___y_2021_;
v___y_2005_ = v___x_2026_;
v___y_2006_ = v___y_2023_;
v___y_2007_ = v___x_2028_;
v___y_2008_ = v___x_2033_;
goto v___jp_2002_;
}
else
{
uint8_t v___x_2034_; 
v___x_2034_ = lean_byte_array_fget(v_b_1446_, v___x_2029_);
v___y_2003_ = v___y_2020_;
v___y_2004_ = v___y_2021_;
v___y_2005_ = v___x_2026_;
v___y_2006_ = v___y_2023_;
v___y_2007_ = v___x_2028_;
v___y_2008_ = v___x_2034_;
goto v___jp_2002_;
}
}
v___jp_2035_:
{
uint64_t v___x_2040_; uint64_t v___x_2041_; uint64_t v___x_2042_; uint64_t v___x_2043_; lean_object* v___x_2044_; uint8_t v___x_2045_; 
v___x_2040_ = lean_uint8_to_uint64(v___y_2039_);
v___x_2041_ = 40ULL;
v___x_2042_ = lean_uint64_shift_left(v___x_2040_, v___x_2041_);
v___x_2043_ = lean_uint64_lor(v___y_2037_, v___x_2042_);
v___x_2044_ = lean_unsigned_to_nat(27u);
v___x_2045_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_1446_, v___x_2044_);
if (v___x_2045_ == 0)
{
lean_object* v___x_2046_; lean_object* v___x_2047_; uint8_t v___x_2048_; 
v___x_2046_ = lean_box(v___x_1493_);
v___x_2047_ = l_outOfBounds___redArg(v___x_2046_);
lean_dec(v___x_2046_);
v___x_2048_ = lean_unbox(v___x_2047_);
lean_dec(v___x_2047_);
v___y_2020_ = v___y_2036_;
v___y_2021_ = v___y_2038_;
v___y_2022_ = v___x_2043_;
v___y_2023_ = v___x_2041_;
v___y_2024_ = v___x_2048_;
goto v___jp_2019_;
}
else
{
uint8_t v___x_2049_; 
v___x_2049_ = lean_byte_array_fget(v_b_1446_, v___x_2044_);
v___y_2020_ = v___y_2036_;
v___y_2021_ = v___y_2038_;
v___y_2022_ = v___x_2043_;
v___y_2023_ = v___x_2041_;
v___y_2024_ = v___x_2049_;
goto v___jp_2019_;
}
}
v___jp_2050_:
{
uint64_t v___x_2054_; uint64_t v___x_2055_; uint64_t v___x_2056_; uint64_t v___x_2057_; lean_object* v___x_2058_; uint8_t v___x_2059_; 
v___x_2054_ = lean_uint8_to_uint64(v___y_2053_);
v___x_2055_ = 48ULL;
v___x_2056_ = lean_uint64_shift_left(v___x_2054_, v___x_2055_);
v___x_2057_ = lean_uint64_lor(v___y_2051_, v___x_2056_);
v___x_2058_ = lean_unsigned_to_nat(26u);
v___x_2059_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_1446_, v___x_2058_);
if (v___x_2059_ == 0)
{
lean_object* v___x_2060_; lean_object* v___x_2061_; uint8_t v___x_2062_; 
v___x_2060_ = lean_box(v___x_1493_);
v___x_2061_ = l_outOfBounds___redArg(v___x_2060_);
lean_dec(v___x_2060_);
v___x_2062_ = lean_unbox(v___x_2061_);
lean_dec(v___x_2061_);
v___y_2036_ = v___y_2052_;
v___y_2037_ = v___x_2057_;
v___y_2038_ = v___x_2055_;
v___y_2039_ = v___x_2062_;
goto v___jp_2035_;
}
else
{
uint8_t v___x_2063_; 
v___x_2063_ = lean_byte_array_fget(v_b_1446_, v___x_2058_);
v___y_2036_ = v___y_2052_;
v___y_2037_ = v___x_2057_;
v___y_2038_ = v___x_2055_;
v___y_2039_ = v___x_2063_;
goto v___jp_2035_;
}
}
v___jp_2064_:
{
uint64_t v___x_2066_; uint64_t v___x_2067_; uint64_t v___x_2068_; lean_object* v___x_2069_; uint8_t v___x_2070_; 
v___x_2066_ = lean_uint8_to_uint64(v___y_2065_);
v___x_2067_ = 56ULL;
v___x_2068_ = lean_uint64_shift_left(v___x_2066_, v___x_2067_);
v___x_2069_ = lean_unsigned_to_nat(25u);
v___x_2070_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_1446_, v___x_2069_);
if (v___x_2070_ == 0)
{
lean_object* v___x_2071_; lean_object* v___x_2072_; uint8_t v___x_2073_; 
v___x_2071_ = lean_box(v___x_1493_);
v___x_2072_ = l_outOfBounds___redArg(v___x_2071_);
lean_dec(v___x_2071_);
v___x_2073_ = lean_unbox(v___x_2072_);
lean_dec(v___x_2072_);
v___y_2051_ = v___x_2068_;
v___y_2052_ = v___x_2067_;
v___y_2053_ = v___x_2073_;
goto v___jp_2050_;
}
else
{
uint8_t v___x_2074_; 
v___x_2074_ = lean_byte_array_fget(v_b_1446_, v___x_2069_);
v___y_2051_ = v___x_2068_;
v___y_2052_ = v___x_2067_;
v___y_2053_ = v___x_2074_;
goto v___jp_2050_;
}
}
}
}
LEAN_EXPORT lean_object* l_SecpCt_Fe_ofBytes___boxed(lean_object* v_b_2080_){
_start:
{
lean_object* v_res_2081_; 
v_res_2081_ = l_SecpCt_Fe_ofBytes(v_b_2080_);
lean_dec_ref(v_b_2080_);
return v_res_2081_;
}
}
LEAN_EXPORT uint8_t l_SecpCt_Fe_same(lean_object* v_a_2082_, lean_object* v_b_2083_){
_start:
{
uint64_t v_a0_2084_; uint64_t v_a1_2085_; uint64_t v_a2_2086_; uint64_t v_a3_2087_; uint64_t v_a0_2088_; uint64_t v_a1_2089_; uint64_t v_a2_2090_; uint64_t v_a3_2091_; uint8_t v___x_2092_; 
v_a0_2084_ = lean_ctor_get_uint64(v_a_2082_, 0);
v_a1_2085_ = lean_ctor_get_uint64(v_a_2082_, 8);
v_a2_2086_ = lean_ctor_get_uint64(v_a_2082_, 16);
v_a3_2087_ = lean_ctor_get_uint64(v_a_2082_, 24);
v_a0_2088_ = lean_ctor_get_uint64(v_b_2083_, 0);
v_a1_2089_ = lean_ctor_get_uint64(v_b_2083_, 8);
v_a2_2090_ = lean_ctor_get_uint64(v_b_2083_, 16);
v_a3_2091_ = lean_ctor_get_uint64(v_b_2083_, 24);
v___x_2092_ = lean_uint64_dec_eq(v_a0_2084_, v_a0_2088_);
if (v___x_2092_ == 0)
{
return v___x_2092_;
}
else
{
uint8_t v___x_2093_; 
v___x_2093_ = lean_uint64_dec_eq(v_a1_2085_, v_a1_2089_);
if (v___x_2093_ == 0)
{
return v___x_2093_;
}
else
{
uint8_t v___x_2094_; 
v___x_2094_ = lean_uint64_dec_eq(v_a2_2086_, v_a2_2090_);
if (v___x_2094_ == 0)
{
return v___x_2094_;
}
else
{
uint8_t v___x_2095_; 
v___x_2095_ = lean_uint64_dec_eq(v_a3_2087_, v_a3_2091_);
return v___x_2095_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_SecpCt_Fe_same___boxed(lean_object* v_a_2096_, lean_object* v_b_2097_){
_start:
{
uint8_t v_res_2098_; lean_object* v_r_2099_; 
v_res_2098_ = l_SecpCt_Fe_same(v_a_2096_, v_b_2097_);
lean_dec_ref(v_b_2097_);
lean_dec_ref(v_a_2096_);
v_r_2099_ = lean_box(v_res_2098_);
return v_r_2099_;
}
}
LEAN_EXPORT lean_object* l_SecpCt_Fe_ofBytes_x3f(lean_object* v_b_2100_){
_start:
{
lean_object* v___x_2101_; lean_object* v___x_2102_; uint8_t v___x_2103_; 
v___x_2101_ = lean_byte_array_size(v_b_2100_);
v___x_2102_ = lean_unsigned_to_nat(32u);
v___x_2103_ = lean_nat_dec_eq(v___x_2101_, v___x_2102_);
if (v___x_2103_ == 0)
{
lean_object* v___x_2104_; 
v___x_2104_ = lean_box(0);
return v___x_2104_;
}
else
{
lean_object* v_reduced_2105_; uint64_t v___y_2107_; uint64_t v___y_2108_; uint64_t v___y_2109_; uint64_t v___y_2110_; uint8_t v___y_2111_; lean_object* v___x_2118_; uint8_t v___x_2119_; uint64_t v___y_2121_; uint64_t v___y_2122_; uint64_t v___y_2123_; uint64_t v___y_2124_; uint64_t v___y_2125_; uint8_t v___y_2126_; uint64_t v___y_2137_; uint64_t v___y_2138_; uint64_t v___y_2139_; uint64_t v___y_2140_; uint64_t v___y_2141_; uint64_t v___y_2142_; uint8_t v___y_2143_; uint64_t v___y_2154_; uint64_t v___y_2155_; uint64_t v___y_2156_; uint64_t v___y_2157_; uint64_t v___y_2158_; uint64_t v___y_2159_; uint64_t v___y_2160_; uint8_t v___y_2161_; uint64_t v___y_2172_; uint64_t v___y_2173_; uint64_t v___y_2174_; uint64_t v___y_2175_; uint64_t v___y_2176_; uint64_t v___y_2177_; uint64_t v___y_2178_; uint64_t v___y_2179_; uint8_t v___y_2180_; uint64_t v___y_2191_; uint64_t v___y_2192_; uint64_t v___y_2193_; uint64_t v___y_2194_; uint64_t v___y_2195_; uint64_t v___y_2196_; uint64_t v___y_2197_; uint64_t v___y_2198_; uint64_t v___y_2199_; uint8_t v___y_2200_; uint64_t v___y_2211_; uint64_t v___y_2212_; uint64_t v___y_2213_; uint64_t v___y_2214_; uint64_t v___y_2215_; uint64_t v___y_2216_; uint64_t v___y_2217_; uint64_t v___y_2218_; uint64_t v___y_2219_; uint64_t v___y_2220_; uint8_t v___y_2221_; uint64_t v___y_2232_; uint64_t v___y_2233_; uint64_t v___y_2234_; uint64_t v___y_2235_; uint64_t v___y_2236_; uint64_t v___y_2237_; uint64_t v___y_2238_; uint64_t v___y_2239_; uint64_t v___y_2240_; uint64_t v___y_2241_; uint8_t v___y_2242_; uint64_t v___y_2252_; uint64_t v___y_2253_; uint64_t v___y_2254_; uint64_t v___y_2255_; uint64_t v___y_2256_; uint64_t v___y_2257_; uint64_t v___y_2258_; uint64_t v___y_2259_; uint64_t v___y_2260_; uint64_t v___y_2261_; uint8_t v___y_2262_; uint64_t v___y_2272_; uint64_t v___y_2273_; uint64_t v___y_2274_; uint64_t v___y_2275_; uint64_t v___y_2276_; uint64_t v___y_2277_; uint64_t v___y_2278_; uint64_t v___y_2279_; uint64_t v___y_2280_; uint64_t v___y_2281_; uint8_t v___y_2282_; uint64_t v___y_2293_; uint64_t v___y_2294_; uint64_t v___y_2295_; uint64_t v___y_2296_; uint64_t v___y_2297_; uint64_t v___y_2298_; uint64_t v___y_2299_; uint64_t v___y_2300_; uint64_t v___y_2301_; uint64_t v___y_2302_; uint8_t v___y_2303_; uint64_t v___y_2314_; uint64_t v___y_2315_; uint64_t v___y_2316_; uint64_t v___y_2317_; uint64_t v___y_2318_; uint64_t v___y_2319_; uint64_t v___y_2320_; uint64_t v___y_2321_; uint64_t v___y_2322_; uint64_t v___y_2323_; uint8_t v___y_2324_; uint64_t v___y_2335_; uint64_t v___y_2336_; uint64_t v___y_2337_; uint64_t v___y_2338_; uint64_t v___y_2339_; uint64_t v___y_2340_; uint64_t v___y_2341_; uint64_t v___y_2342_; uint64_t v___y_2343_; uint64_t v___y_2344_; uint8_t v___y_2345_; uint64_t v___y_2356_; uint64_t v___y_2357_; uint64_t v___y_2358_; uint64_t v___y_2359_; uint64_t v___y_2360_; uint64_t v___y_2361_; uint64_t v___y_2362_; uint64_t v___y_2363_; uint64_t v___y_2364_; uint64_t v___y_2365_; uint8_t v___y_2366_; uint64_t v___y_2377_; uint64_t v___y_2378_; uint64_t v___y_2379_; uint64_t v___y_2380_; uint64_t v___y_2381_; uint64_t v___y_2382_; uint64_t v___y_2383_; uint64_t v___y_2384_; uint64_t v___y_2385_; uint64_t v___y_2386_; uint8_t v___y_2387_; uint64_t v___y_2398_; uint64_t v___y_2399_; uint64_t v___y_2400_; uint64_t v___y_2401_; uint64_t v___y_2402_; uint64_t v___y_2403_; uint64_t v___y_2404_; uint64_t v___y_2405_; uint64_t v___y_2406_; uint8_t v___y_2407_; uint64_t v___y_2417_; uint64_t v___y_2418_; uint64_t v___y_2419_; uint64_t v___y_2420_; uint64_t v___y_2421_; uint64_t v___y_2422_; uint64_t v___y_2423_; uint64_t v___y_2424_; uint64_t v___y_2425_; uint8_t v___y_2426_; uint64_t v___y_2436_; uint64_t v___y_2437_; uint64_t v___y_2438_; uint64_t v___y_2439_; uint64_t v___y_2440_; uint64_t v___y_2441_; uint64_t v___y_2442_; uint64_t v___y_2443_; uint64_t v___y_2444_; uint8_t v___y_2445_; uint64_t v___y_2456_; uint64_t v___y_2457_; uint64_t v___y_2458_; uint64_t v___y_2459_; uint64_t v___y_2460_; uint64_t v___y_2461_; uint64_t v___y_2462_; uint64_t v___y_2463_; uint64_t v___y_2464_; uint8_t v___y_2465_; uint64_t v___y_2476_; uint64_t v___y_2477_; uint64_t v___y_2478_; uint64_t v___y_2479_; uint64_t v___y_2480_; uint64_t v___y_2481_; uint64_t v___y_2482_; uint64_t v___y_2483_; uint64_t v___y_2484_; uint8_t v___y_2485_; uint64_t v___y_2496_; uint64_t v___y_2497_; uint64_t v___y_2498_; uint64_t v___y_2499_; uint64_t v___y_2500_; uint64_t v___y_2501_; uint64_t v___y_2502_; uint64_t v___y_2503_; uint64_t v___y_2504_; uint8_t v___y_2505_; uint64_t v___y_2516_; uint64_t v___y_2517_; uint64_t v___y_2518_; uint64_t v___y_2519_; uint64_t v___y_2520_; uint64_t v___y_2521_; uint64_t v___y_2522_; uint64_t v___y_2523_; uint64_t v___y_2524_; uint8_t v___y_2525_; uint64_t v___y_2536_; uint64_t v___y_2537_; uint64_t v___y_2538_; uint64_t v___y_2539_; uint64_t v___y_2540_; uint64_t v___y_2541_; uint64_t v___y_2542_; uint64_t v___y_2543_; uint64_t v___y_2544_; uint8_t v___y_2545_; uint64_t v___y_2556_; uint64_t v___y_2557_; uint64_t v___y_2558_; uint64_t v___y_2559_; uint64_t v___y_2560_; uint64_t v___y_2561_; uint64_t v___y_2562_; uint64_t v___y_2563_; uint8_t v___y_2564_; uint64_t v___y_2574_; uint64_t v___y_2575_; uint64_t v___y_2576_; uint64_t v___y_2577_; uint64_t v___y_2578_; uint64_t v___y_2579_; uint64_t v___y_2580_; uint64_t v___y_2581_; uint8_t v___y_2582_; uint64_t v___y_2592_; uint64_t v___y_2593_; uint64_t v___y_2594_; uint64_t v___y_2595_; uint64_t v___y_2596_; uint64_t v___y_2597_; uint64_t v___y_2598_; uint8_t v___y_2599_; uint64_t v___y_2611_; uint64_t v___y_2612_; uint64_t v___y_2613_; uint64_t v___y_2614_; uint64_t v___y_2615_; uint64_t v___y_2616_; uint8_t v___y_2617_; uint64_t v___y_2629_; uint64_t v___y_2630_; uint64_t v___y_2631_; uint64_t v___y_2632_; uint64_t v___y_2633_; uint8_t v___y_2634_; uint64_t v___y_2646_; uint64_t v___y_2647_; uint64_t v___y_2648_; uint64_t v___y_2649_; uint8_t v___y_2650_; uint64_t v___y_2662_; uint64_t v___y_2663_; uint64_t v___y_2664_; uint8_t v___y_2665_; uint64_t v___y_2677_; uint64_t v___y_2678_; uint8_t v___y_2679_; uint8_t v___y_2691_; uint8_t v___x_2701_; 
v_reduced_2105_ = l_SecpCt_Fe_ofBytes(v_b_2100_);
v___x_2118_ = lean_unsigned_to_nat(24u);
v___x_2119_ = 0;
v___x_2701_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_2100_, v___x_2118_);
if (v___x_2701_ == 0)
{
lean_object* v___x_2702_; lean_object* v___x_2703_; uint8_t v___x_2704_; 
v___x_2702_ = lean_box(v___x_2119_);
v___x_2703_ = l_outOfBounds___redArg(v___x_2702_);
lean_dec(v___x_2702_);
v___x_2704_ = lean_unbox(v___x_2703_);
lean_dec(v___x_2703_);
v___y_2691_ = v___x_2704_;
goto v___jp_2690_;
}
else
{
uint8_t v___x_2705_; 
v___x_2705_ = lean_byte_array_fget(v_b_2100_, v___x_2118_);
v___y_2691_ = v___x_2705_;
goto v___jp_2690_;
}
v___jp_2106_:
{
uint64_t v___x_2112_; uint64_t v___x_2113_; lean_object* v___x_2114_; uint8_t v___x_2115_; 
v___x_2112_ = lean_uint8_to_uint64(v___y_2111_);
v___x_2113_ = lean_uint64_lor(v___y_2109_, v___x_2112_);
v___x_2114_ = lean_alloc_ctor(0, 0, 32);
lean_ctor_set_uint64(v___x_2114_, 0, v___y_2110_);
lean_ctor_set_uint64(v___x_2114_, 8, v___y_2108_);
lean_ctor_set_uint64(v___x_2114_, 16, v___y_2107_);
lean_ctor_set_uint64(v___x_2114_, 24, v___x_2113_);
v___x_2115_ = l_SecpCt_Fe_same(v_reduced_2105_, v___x_2114_);
lean_dec_ref_known(v___x_2114_, 0);
if (v___x_2115_ == 0)
{
lean_object* v___x_2116_; 
lean_dec_ref(v_reduced_2105_);
v___x_2116_ = lean_box(0);
return v___x_2116_;
}
else
{
lean_object* v___x_2117_; 
v___x_2117_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2117_, 0, v_reduced_2105_);
return v___x_2117_;
}
}
v___jp_2120_:
{
uint64_t v___x_2127_; uint64_t v___x_2128_; uint64_t v___x_2129_; lean_object* v___x_2130_; uint8_t v___x_2131_; 
v___x_2127_ = lean_uint8_to_uint64(v___y_2126_);
v___x_2128_ = lean_uint64_shift_left(v___x_2127_, v___y_2125_);
v___x_2129_ = lean_uint64_lor(v___y_2121_, v___x_2128_);
v___x_2130_ = lean_unsigned_to_nat(7u);
v___x_2131_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_2100_, v___x_2130_);
if (v___x_2131_ == 0)
{
lean_object* v___x_2132_; lean_object* v___x_2133_; uint8_t v___x_2134_; 
v___x_2132_ = lean_box(v___x_2119_);
v___x_2133_ = l_outOfBounds___redArg(v___x_2132_);
lean_dec(v___x_2132_);
v___x_2134_ = lean_unbox(v___x_2133_);
lean_dec(v___x_2133_);
v___y_2107_ = v___y_2122_;
v___y_2108_ = v___y_2123_;
v___y_2109_ = v___x_2129_;
v___y_2110_ = v___y_2124_;
v___y_2111_ = v___x_2134_;
goto v___jp_2106_;
}
else
{
uint8_t v___x_2135_; 
v___x_2135_ = lean_byte_array_fget(v_b_2100_, v___x_2130_);
v___y_2107_ = v___y_2122_;
v___y_2108_ = v___y_2123_;
v___y_2109_ = v___x_2129_;
v___y_2110_ = v___y_2124_;
v___y_2111_ = v___x_2135_;
goto v___jp_2106_;
}
}
v___jp_2136_:
{
uint64_t v___x_2144_; uint64_t v___x_2145_; uint64_t v___x_2146_; lean_object* v___x_2147_; uint8_t v___x_2148_; 
v___x_2144_ = lean_uint8_to_uint64(v___y_2143_);
v___x_2145_ = lean_uint64_shift_left(v___x_2144_, v___y_2141_);
v___x_2146_ = lean_uint64_lor(v___y_2138_, v___x_2145_);
v___x_2147_ = lean_unsigned_to_nat(6u);
v___x_2148_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_2100_, v___x_2147_);
if (v___x_2148_ == 0)
{
lean_object* v___x_2149_; lean_object* v___x_2150_; uint8_t v___x_2151_; 
v___x_2149_ = lean_box(v___x_2119_);
v___x_2150_ = l_outOfBounds___redArg(v___x_2149_);
lean_dec(v___x_2149_);
v___x_2151_ = lean_unbox(v___x_2150_);
lean_dec(v___x_2150_);
v___y_2121_ = v___x_2146_;
v___y_2122_ = v___y_2137_;
v___y_2123_ = v___y_2139_;
v___y_2124_ = v___y_2140_;
v___y_2125_ = v___y_2142_;
v___y_2126_ = v___x_2151_;
goto v___jp_2120_;
}
else
{
uint8_t v___x_2152_; 
v___x_2152_ = lean_byte_array_fget(v_b_2100_, v___x_2147_);
v___y_2121_ = v___x_2146_;
v___y_2122_ = v___y_2137_;
v___y_2123_ = v___y_2139_;
v___y_2124_ = v___y_2140_;
v___y_2125_ = v___y_2142_;
v___y_2126_ = v___x_2152_;
goto v___jp_2120_;
}
}
v___jp_2153_:
{
uint64_t v___x_2162_; uint64_t v___x_2163_; uint64_t v___x_2164_; lean_object* v___x_2165_; uint8_t v___x_2166_; 
v___x_2162_ = lean_uint8_to_uint64(v___y_2161_);
v___x_2163_ = lean_uint64_shift_left(v___x_2162_, v___y_2157_);
v___x_2164_ = lean_uint64_lor(v___y_2154_, v___x_2163_);
v___x_2165_ = lean_unsigned_to_nat(5u);
v___x_2166_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_2100_, v___x_2165_);
if (v___x_2166_ == 0)
{
lean_object* v___x_2167_; lean_object* v___x_2168_; uint8_t v___x_2169_; 
v___x_2167_ = lean_box(v___x_2119_);
v___x_2168_ = l_outOfBounds___redArg(v___x_2167_);
lean_dec(v___x_2167_);
v___x_2169_ = lean_unbox(v___x_2168_);
lean_dec(v___x_2168_);
v___y_2137_ = v___y_2155_;
v___y_2138_ = v___x_2164_;
v___y_2139_ = v___y_2156_;
v___y_2140_ = v___y_2158_;
v___y_2141_ = v___y_2159_;
v___y_2142_ = v___y_2160_;
v___y_2143_ = v___x_2169_;
goto v___jp_2136_;
}
else
{
uint8_t v___x_2170_; 
v___x_2170_ = lean_byte_array_fget(v_b_2100_, v___x_2165_);
v___y_2137_ = v___y_2155_;
v___y_2138_ = v___x_2164_;
v___y_2139_ = v___y_2156_;
v___y_2140_ = v___y_2158_;
v___y_2141_ = v___y_2159_;
v___y_2142_ = v___y_2160_;
v___y_2143_ = v___x_2170_;
goto v___jp_2136_;
}
}
v___jp_2171_:
{
uint64_t v___x_2181_; uint64_t v___x_2182_; uint64_t v___x_2183_; lean_object* v___x_2184_; uint8_t v___x_2185_; 
v___x_2181_ = lean_uint8_to_uint64(v___y_2180_);
v___x_2182_ = lean_uint64_shift_left(v___x_2181_, v___y_2172_);
v___x_2183_ = lean_uint64_lor(v___y_2179_, v___x_2182_);
v___x_2184_ = lean_unsigned_to_nat(4u);
v___x_2185_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_2100_, v___x_2184_);
if (v___x_2185_ == 0)
{
lean_object* v___x_2186_; lean_object* v___x_2187_; uint8_t v___x_2188_; 
v___x_2186_ = lean_box(v___x_2119_);
v___x_2187_ = l_outOfBounds___redArg(v___x_2186_);
lean_dec(v___x_2186_);
v___x_2188_ = lean_unbox(v___x_2187_);
lean_dec(v___x_2187_);
v___y_2154_ = v___x_2183_;
v___y_2155_ = v___y_2173_;
v___y_2156_ = v___y_2175_;
v___y_2157_ = v___y_2174_;
v___y_2158_ = v___y_2176_;
v___y_2159_ = v___y_2177_;
v___y_2160_ = v___y_2178_;
v___y_2161_ = v___x_2188_;
goto v___jp_2153_;
}
else
{
uint8_t v___x_2189_; 
v___x_2189_ = lean_byte_array_fget(v_b_2100_, v___x_2184_);
v___y_2154_ = v___x_2183_;
v___y_2155_ = v___y_2173_;
v___y_2156_ = v___y_2175_;
v___y_2157_ = v___y_2174_;
v___y_2158_ = v___y_2176_;
v___y_2159_ = v___y_2177_;
v___y_2160_ = v___y_2178_;
v___y_2161_ = v___x_2189_;
goto v___jp_2153_;
}
}
v___jp_2190_:
{
uint64_t v___x_2201_; uint64_t v___x_2202_; uint64_t v___x_2203_; lean_object* v___x_2204_; uint8_t v___x_2205_; 
v___x_2201_ = lean_uint8_to_uint64(v___y_2200_);
v___x_2202_ = lean_uint64_shift_left(v___x_2201_, v___y_2196_);
v___x_2203_ = lean_uint64_lor(v___y_2198_, v___x_2202_);
v___x_2204_ = lean_unsigned_to_nat(3u);
v___x_2205_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_2100_, v___x_2204_);
if (v___x_2205_ == 0)
{
lean_object* v___x_2206_; lean_object* v___x_2207_; uint8_t v___x_2208_; 
v___x_2206_ = lean_box(v___x_2119_);
v___x_2207_ = l_outOfBounds___redArg(v___x_2206_);
lean_dec(v___x_2206_);
v___x_2208_ = lean_unbox(v___x_2207_);
lean_dec(v___x_2207_);
v___y_2172_ = v___y_2191_;
v___y_2173_ = v___y_2192_;
v___y_2174_ = v___y_2194_;
v___y_2175_ = v___y_2193_;
v___y_2176_ = v___y_2195_;
v___y_2177_ = v___y_2197_;
v___y_2178_ = v___y_2199_;
v___y_2179_ = v___x_2203_;
v___y_2180_ = v___x_2208_;
goto v___jp_2171_;
}
else
{
uint8_t v___x_2209_; 
v___x_2209_ = lean_byte_array_fget(v_b_2100_, v___x_2204_);
v___y_2172_ = v___y_2191_;
v___y_2173_ = v___y_2192_;
v___y_2174_ = v___y_2194_;
v___y_2175_ = v___y_2193_;
v___y_2176_ = v___y_2195_;
v___y_2177_ = v___y_2197_;
v___y_2178_ = v___y_2199_;
v___y_2179_ = v___x_2203_;
v___y_2180_ = v___x_2209_;
goto v___jp_2171_;
}
}
v___jp_2210_:
{
uint64_t v___x_2222_; uint64_t v___x_2223_; uint64_t v___x_2224_; lean_object* v___x_2225_; uint8_t v___x_2226_; 
v___x_2222_ = lean_uint8_to_uint64(v___y_2221_);
v___x_2223_ = lean_uint64_shift_left(v___x_2222_, v___y_2213_);
v___x_2224_ = lean_uint64_lor(v___y_2218_, v___x_2223_);
v___x_2225_ = lean_unsigned_to_nat(2u);
v___x_2226_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_2100_, v___x_2225_);
if (v___x_2226_ == 0)
{
lean_object* v___x_2227_; lean_object* v___x_2228_; uint8_t v___x_2229_; 
v___x_2227_ = lean_box(v___x_2119_);
v___x_2228_ = l_outOfBounds___redArg(v___x_2227_);
lean_dec(v___x_2227_);
v___x_2229_ = lean_unbox(v___x_2228_);
lean_dec(v___x_2228_);
v___y_2191_ = v___y_2211_;
v___y_2192_ = v___y_2212_;
v___y_2193_ = v___y_2215_;
v___y_2194_ = v___y_2214_;
v___y_2195_ = v___y_2217_;
v___y_2196_ = v___y_2216_;
v___y_2197_ = v___y_2219_;
v___y_2198_ = v___x_2224_;
v___y_2199_ = v___y_2220_;
v___y_2200_ = v___x_2229_;
goto v___jp_2190_;
}
else
{
uint8_t v___x_2230_; 
v___x_2230_ = lean_byte_array_fget(v_b_2100_, v___x_2225_);
v___y_2191_ = v___y_2211_;
v___y_2192_ = v___y_2212_;
v___y_2193_ = v___y_2215_;
v___y_2194_ = v___y_2214_;
v___y_2195_ = v___y_2217_;
v___y_2196_ = v___y_2216_;
v___y_2197_ = v___y_2219_;
v___y_2198_ = v___x_2224_;
v___y_2199_ = v___y_2220_;
v___y_2200_ = v___x_2230_;
goto v___jp_2190_;
}
}
v___jp_2231_:
{
uint64_t v___x_2243_; uint64_t v___x_2244_; lean_object* v___x_2245_; uint8_t v___x_2246_; 
v___x_2243_ = lean_uint8_to_uint64(v___y_2242_);
v___x_2244_ = lean_uint64_shift_left(v___x_2243_, v___y_2233_);
v___x_2245_ = lean_unsigned_to_nat(1u);
v___x_2246_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_2100_, v___x_2245_);
if (v___x_2246_ == 0)
{
lean_object* v___x_2247_; lean_object* v___x_2248_; uint8_t v___x_2249_; 
v___x_2247_ = lean_box(v___x_2119_);
v___x_2248_ = l_outOfBounds___redArg(v___x_2247_);
lean_dec(v___x_2247_);
v___x_2249_ = lean_unbox(v___x_2248_);
lean_dec(v___x_2248_);
v___y_2211_ = v___y_2232_;
v___y_2212_ = v___y_2234_;
v___y_2213_ = v___y_2235_;
v___y_2214_ = v___y_2237_;
v___y_2215_ = v___y_2236_;
v___y_2216_ = v___y_2239_;
v___y_2217_ = v___y_2238_;
v___y_2218_ = v___x_2244_;
v___y_2219_ = v___y_2240_;
v___y_2220_ = v___y_2241_;
v___y_2221_ = v___x_2249_;
goto v___jp_2210_;
}
else
{
uint8_t v___x_2250_; 
v___x_2250_ = lean_byte_array_fget(v_b_2100_, v___x_2245_);
v___y_2211_ = v___y_2232_;
v___y_2212_ = v___y_2234_;
v___y_2213_ = v___y_2235_;
v___y_2214_ = v___y_2237_;
v___y_2215_ = v___y_2236_;
v___y_2216_ = v___y_2239_;
v___y_2217_ = v___y_2238_;
v___y_2218_ = v___x_2244_;
v___y_2219_ = v___y_2240_;
v___y_2220_ = v___y_2241_;
v___y_2221_ = v___x_2250_;
goto v___jp_2210_;
}
}
v___jp_2251_:
{
uint64_t v___x_2263_; uint64_t v___x_2264_; lean_object* v___x_2265_; uint8_t v___x_2266_; 
v___x_2263_ = lean_uint8_to_uint64(v___y_2262_);
v___x_2264_ = lean_uint64_lor(v___y_2260_, v___x_2263_);
v___x_2265_ = lean_unsigned_to_nat(0u);
v___x_2266_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_2100_, v___x_2265_);
if (v___x_2266_ == 0)
{
lean_object* v___x_2267_; lean_object* v___x_2268_; uint8_t v___x_2269_; 
v___x_2267_ = lean_box(v___x_2119_);
v___x_2268_ = l_outOfBounds___redArg(v___x_2267_);
lean_dec(v___x_2267_);
v___x_2269_ = lean_unbox(v___x_2268_);
lean_dec(v___x_2268_);
v___y_2232_ = v___y_2252_;
v___y_2233_ = v___y_2253_;
v___y_2234_ = v___x_2264_;
v___y_2235_ = v___y_2254_;
v___y_2236_ = v___y_2256_;
v___y_2237_ = v___y_2255_;
v___y_2238_ = v___y_2258_;
v___y_2239_ = v___y_2257_;
v___y_2240_ = v___y_2259_;
v___y_2241_ = v___y_2261_;
v___y_2242_ = v___x_2269_;
goto v___jp_2231_;
}
else
{
uint8_t v___x_2270_; 
v___x_2270_ = lean_byte_array_fget(v_b_2100_, v___x_2265_);
v___y_2232_ = v___y_2252_;
v___y_2233_ = v___y_2253_;
v___y_2234_ = v___x_2264_;
v___y_2235_ = v___y_2254_;
v___y_2236_ = v___y_2256_;
v___y_2237_ = v___y_2255_;
v___y_2238_ = v___y_2258_;
v___y_2239_ = v___y_2257_;
v___y_2240_ = v___y_2259_;
v___y_2241_ = v___y_2261_;
v___y_2242_ = v___x_2270_;
goto v___jp_2231_;
}
}
v___jp_2271_:
{
uint64_t v___x_2283_; uint64_t v___x_2284_; uint64_t v___x_2285_; lean_object* v___x_2286_; uint8_t v___x_2287_; 
v___x_2283_ = lean_uint8_to_uint64(v___y_2282_);
v___x_2284_ = lean_uint64_shift_left(v___x_2283_, v___y_2280_);
v___x_2285_ = lean_uint64_lor(v___y_2281_, v___x_2284_);
v___x_2286_ = lean_unsigned_to_nat(15u);
v___x_2287_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_2100_, v___x_2286_);
if (v___x_2287_ == 0)
{
lean_object* v___x_2288_; lean_object* v___x_2289_; uint8_t v___x_2290_; 
v___x_2288_ = lean_box(v___x_2119_);
v___x_2289_ = l_outOfBounds___redArg(v___x_2288_);
lean_dec(v___x_2288_);
v___x_2290_ = lean_unbox(v___x_2289_);
lean_dec(v___x_2289_);
v___y_2252_ = v___y_2272_;
v___y_2253_ = v___y_2273_;
v___y_2254_ = v___y_2274_;
v___y_2255_ = v___y_2276_;
v___y_2256_ = v___y_2275_;
v___y_2257_ = v___y_2278_;
v___y_2258_ = v___y_2277_;
v___y_2259_ = v___y_2279_;
v___y_2260_ = v___x_2285_;
v___y_2261_ = v___y_2280_;
v___y_2262_ = v___x_2290_;
goto v___jp_2251_;
}
else
{
uint8_t v___x_2291_; 
v___x_2291_ = lean_byte_array_fget(v_b_2100_, v___x_2286_);
v___y_2252_ = v___y_2272_;
v___y_2253_ = v___y_2273_;
v___y_2254_ = v___y_2274_;
v___y_2255_ = v___y_2276_;
v___y_2256_ = v___y_2275_;
v___y_2257_ = v___y_2278_;
v___y_2258_ = v___y_2277_;
v___y_2259_ = v___y_2279_;
v___y_2260_ = v___x_2285_;
v___y_2261_ = v___y_2280_;
v___y_2262_ = v___x_2291_;
goto v___jp_2251_;
}
}
v___jp_2292_:
{
uint64_t v___x_2304_; uint64_t v___x_2305_; uint64_t v___x_2306_; lean_object* v___x_2307_; uint8_t v___x_2308_; 
v___x_2304_ = lean_uint8_to_uint64(v___y_2303_);
v___x_2305_ = lean_uint64_shift_left(v___x_2304_, v___y_2301_);
v___x_2306_ = lean_uint64_lor(v___y_2298_, v___x_2305_);
v___x_2307_ = lean_unsigned_to_nat(14u);
v___x_2308_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_2100_, v___x_2307_);
if (v___x_2308_ == 0)
{
lean_object* v___x_2309_; lean_object* v___x_2310_; uint8_t v___x_2311_; 
v___x_2309_ = lean_box(v___x_2119_);
v___x_2310_ = l_outOfBounds___redArg(v___x_2309_);
lean_dec(v___x_2309_);
v___x_2311_ = lean_unbox(v___x_2310_);
lean_dec(v___x_2310_);
v___y_2272_ = v___y_2293_;
v___y_2273_ = v___y_2294_;
v___y_2274_ = v___y_2295_;
v___y_2275_ = v___y_2297_;
v___y_2276_ = v___y_2296_;
v___y_2277_ = v___y_2300_;
v___y_2278_ = v___y_2299_;
v___y_2279_ = v___y_2301_;
v___y_2280_ = v___y_2302_;
v___y_2281_ = v___x_2306_;
v___y_2282_ = v___x_2311_;
goto v___jp_2271_;
}
else
{
uint8_t v___x_2312_; 
v___x_2312_ = lean_byte_array_fget(v_b_2100_, v___x_2307_);
v___y_2272_ = v___y_2293_;
v___y_2273_ = v___y_2294_;
v___y_2274_ = v___y_2295_;
v___y_2275_ = v___y_2297_;
v___y_2276_ = v___y_2296_;
v___y_2277_ = v___y_2300_;
v___y_2278_ = v___y_2299_;
v___y_2279_ = v___y_2301_;
v___y_2280_ = v___y_2302_;
v___y_2281_ = v___x_2306_;
v___y_2282_ = v___x_2312_;
goto v___jp_2271_;
}
}
v___jp_2313_:
{
uint64_t v___x_2325_; uint64_t v___x_2326_; uint64_t v___x_2327_; lean_object* v___x_2328_; uint8_t v___x_2329_; 
v___x_2325_ = lean_uint8_to_uint64(v___y_2324_);
v___x_2326_ = lean_uint64_shift_left(v___x_2325_, v___y_2318_);
v___x_2327_ = lean_uint64_lor(v___y_2322_, v___x_2326_);
v___x_2328_ = lean_unsigned_to_nat(13u);
v___x_2329_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_2100_, v___x_2328_);
if (v___x_2329_ == 0)
{
lean_object* v___x_2330_; lean_object* v___x_2331_; uint8_t v___x_2332_; 
v___x_2330_ = lean_box(v___x_2119_);
v___x_2331_ = l_outOfBounds___redArg(v___x_2330_);
lean_dec(v___x_2330_);
v___x_2332_ = lean_unbox(v___x_2331_);
lean_dec(v___x_2331_);
v___y_2293_ = v___y_2314_;
v___y_2294_ = v___y_2315_;
v___y_2295_ = v___y_2316_;
v___y_2296_ = v___y_2318_;
v___y_2297_ = v___y_2317_;
v___y_2298_ = v___x_2327_;
v___y_2299_ = v___y_2320_;
v___y_2300_ = v___y_2319_;
v___y_2301_ = v___y_2321_;
v___y_2302_ = v___y_2323_;
v___y_2303_ = v___x_2332_;
goto v___jp_2292_;
}
else
{
uint8_t v___x_2333_; 
v___x_2333_ = lean_byte_array_fget(v_b_2100_, v___x_2328_);
v___y_2293_ = v___y_2314_;
v___y_2294_ = v___y_2315_;
v___y_2295_ = v___y_2316_;
v___y_2296_ = v___y_2318_;
v___y_2297_ = v___y_2317_;
v___y_2298_ = v___x_2327_;
v___y_2299_ = v___y_2320_;
v___y_2300_ = v___y_2319_;
v___y_2301_ = v___y_2321_;
v___y_2302_ = v___y_2323_;
v___y_2303_ = v___x_2333_;
goto v___jp_2292_;
}
}
v___jp_2334_:
{
uint64_t v___x_2346_; uint64_t v___x_2347_; uint64_t v___x_2348_; lean_object* v___x_2349_; uint8_t v___x_2350_; 
v___x_2346_ = lean_uint8_to_uint64(v___y_2345_);
v___x_2347_ = lean_uint64_shift_left(v___x_2346_, v___y_2335_);
v___x_2348_ = lean_uint64_lor(v___y_2343_, v___x_2347_);
v___x_2349_ = lean_unsigned_to_nat(12u);
v___x_2350_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_2100_, v___x_2349_);
if (v___x_2350_ == 0)
{
lean_object* v___x_2351_; lean_object* v___x_2352_; uint8_t v___x_2353_; 
v___x_2351_ = lean_box(v___x_2119_);
v___x_2352_ = l_outOfBounds___redArg(v___x_2351_);
lean_dec(v___x_2351_);
v___x_2353_ = lean_unbox(v___x_2352_);
lean_dec(v___x_2352_);
v___y_2314_ = v___y_2335_;
v___y_2315_ = v___y_2336_;
v___y_2316_ = v___y_2337_;
v___y_2317_ = v___y_2339_;
v___y_2318_ = v___y_2338_;
v___y_2319_ = v___y_2341_;
v___y_2320_ = v___y_2340_;
v___y_2321_ = v___y_2342_;
v___y_2322_ = v___x_2348_;
v___y_2323_ = v___y_2344_;
v___y_2324_ = v___x_2353_;
goto v___jp_2313_;
}
else
{
uint8_t v___x_2354_; 
v___x_2354_ = lean_byte_array_fget(v_b_2100_, v___x_2349_);
v___y_2314_ = v___y_2335_;
v___y_2315_ = v___y_2336_;
v___y_2316_ = v___y_2337_;
v___y_2317_ = v___y_2339_;
v___y_2318_ = v___y_2338_;
v___y_2319_ = v___y_2341_;
v___y_2320_ = v___y_2340_;
v___y_2321_ = v___y_2342_;
v___y_2322_ = v___x_2348_;
v___y_2323_ = v___y_2344_;
v___y_2324_ = v___x_2354_;
goto v___jp_2313_;
}
}
v___jp_2355_:
{
uint64_t v___x_2367_; uint64_t v___x_2368_; uint64_t v___x_2369_; lean_object* v___x_2370_; uint8_t v___x_2371_; 
v___x_2367_ = lean_uint8_to_uint64(v___y_2366_);
v___x_2368_ = lean_uint64_shift_left(v___x_2367_, v___y_2363_);
v___x_2369_ = lean_uint64_lor(v___y_2358_, v___x_2368_);
v___x_2370_ = lean_unsigned_to_nat(11u);
v___x_2371_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_2100_, v___x_2370_);
if (v___x_2371_ == 0)
{
lean_object* v___x_2372_; lean_object* v___x_2373_; uint8_t v___x_2374_; 
v___x_2372_ = lean_box(v___x_2119_);
v___x_2373_ = l_outOfBounds___redArg(v___x_2372_);
lean_dec(v___x_2372_);
v___x_2374_ = lean_unbox(v___x_2373_);
lean_dec(v___x_2373_);
v___y_2335_ = v___y_2356_;
v___y_2336_ = v___y_2357_;
v___y_2337_ = v___y_2359_;
v___y_2338_ = v___y_2361_;
v___y_2339_ = v___y_2360_;
v___y_2340_ = v___y_2363_;
v___y_2341_ = v___y_2362_;
v___y_2342_ = v___y_2364_;
v___y_2343_ = v___x_2369_;
v___y_2344_ = v___y_2365_;
v___y_2345_ = v___x_2374_;
goto v___jp_2334_;
}
else
{
uint8_t v___x_2375_; 
v___x_2375_ = lean_byte_array_fget(v_b_2100_, v___x_2370_);
v___y_2335_ = v___y_2356_;
v___y_2336_ = v___y_2357_;
v___y_2337_ = v___y_2359_;
v___y_2338_ = v___y_2361_;
v___y_2339_ = v___y_2360_;
v___y_2340_ = v___y_2363_;
v___y_2341_ = v___y_2362_;
v___y_2342_ = v___y_2364_;
v___y_2343_ = v___x_2369_;
v___y_2344_ = v___y_2365_;
v___y_2345_ = v___x_2375_;
goto v___jp_2334_;
}
}
v___jp_2376_:
{
uint64_t v___x_2388_; uint64_t v___x_2389_; uint64_t v___x_2390_; lean_object* v___x_2391_; uint8_t v___x_2392_; 
v___x_2388_ = lean_uint8_to_uint64(v___y_2387_);
v___x_2389_ = lean_uint64_shift_left(v___x_2388_, v___y_2379_);
v___x_2390_ = lean_uint64_lor(v___y_2385_, v___x_2389_);
v___x_2391_ = lean_unsigned_to_nat(10u);
v___x_2392_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_2100_, v___x_2391_);
if (v___x_2392_ == 0)
{
lean_object* v___x_2393_; lean_object* v___x_2394_; uint8_t v___x_2395_; 
v___x_2393_ = lean_box(v___x_2119_);
v___x_2394_ = l_outOfBounds___redArg(v___x_2393_);
lean_dec(v___x_2393_);
v___x_2395_ = lean_unbox(v___x_2394_);
lean_dec(v___x_2394_);
v___y_2356_ = v___y_2377_;
v___y_2357_ = v___y_2378_;
v___y_2358_ = v___x_2390_;
v___y_2359_ = v___y_2379_;
v___y_2360_ = v___y_2381_;
v___y_2361_ = v___y_2380_;
v___y_2362_ = v___y_2383_;
v___y_2363_ = v___y_2382_;
v___y_2364_ = v___y_2384_;
v___y_2365_ = v___y_2386_;
v___y_2366_ = v___x_2395_;
goto v___jp_2355_;
}
else
{
uint8_t v___x_2396_; 
v___x_2396_ = lean_byte_array_fget(v_b_2100_, v___x_2391_);
v___y_2356_ = v___y_2377_;
v___y_2357_ = v___y_2378_;
v___y_2358_ = v___x_2390_;
v___y_2359_ = v___y_2379_;
v___y_2360_ = v___y_2381_;
v___y_2361_ = v___y_2380_;
v___y_2362_ = v___y_2383_;
v___y_2363_ = v___y_2382_;
v___y_2364_ = v___y_2384_;
v___y_2365_ = v___y_2386_;
v___y_2366_ = v___x_2396_;
goto v___jp_2355_;
}
}
v___jp_2397_:
{
uint64_t v___x_2408_; uint64_t v___x_2409_; lean_object* v___x_2410_; uint8_t v___x_2411_; 
v___x_2408_ = lean_uint8_to_uint64(v___y_2407_);
v___x_2409_ = lean_uint64_shift_left(v___x_2408_, v___y_2399_);
v___x_2410_ = lean_unsigned_to_nat(9u);
v___x_2411_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_2100_, v___x_2410_);
if (v___x_2411_ == 0)
{
lean_object* v___x_2412_; lean_object* v___x_2413_; uint8_t v___x_2414_; 
v___x_2412_ = lean_box(v___x_2119_);
v___x_2413_ = l_outOfBounds___redArg(v___x_2412_);
lean_dec(v___x_2412_);
v___x_2414_ = lean_unbox(v___x_2413_);
lean_dec(v___x_2413_);
v___y_2377_ = v___y_2398_;
v___y_2378_ = v___y_2399_;
v___y_2379_ = v___y_2400_;
v___y_2380_ = v___y_2402_;
v___y_2381_ = v___y_2401_;
v___y_2382_ = v___y_2404_;
v___y_2383_ = v___y_2403_;
v___y_2384_ = v___y_2405_;
v___y_2385_ = v___x_2409_;
v___y_2386_ = v___y_2406_;
v___y_2387_ = v___x_2414_;
goto v___jp_2376_;
}
else
{
uint8_t v___x_2415_; 
v___x_2415_ = lean_byte_array_fget(v_b_2100_, v___x_2410_);
v___y_2377_ = v___y_2398_;
v___y_2378_ = v___y_2399_;
v___y_2379_ = v___y_2400_;
v___y_2380_ = v___y_2402_;
v___y_2381_ = v___y_2401_;
v___y_2382_ = v___y_2404_;
v___y_2383_ = v___y_2403_;
v___y_2384_ = v___y_2405_;
v___y_2385_ = v___x_2409_;
v___y_2386_ = v___y_2406_;
v___y_2387_ = v___x_2415_;
goto v___jp_2376_;
}
}
v___jp_2416_:
{
uint64_t v___x_2427_; uint64_t v___x_2428_; lean_object* v___x_2429_; uint8_t v___x_2430_; 
v___x_2427_ = lean_uint8_to_uint64(v___y_2426_);
v___x_2428_ = lean_uint64_lor(v___y_2421_, v___x_2427_);
v___x_2429_ = lean_unsigned_to_nat(8u);
v___x_2430_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_2100_, v___x_2429_);
if (v___x_2430_ == 0)
{
lean_object* v___x_2431_; lean_object* v___x_2432_; uint8_t v___x_2433_; 
v___x_2431_ = lean_box(v___x_2119_);
v___x_2432_ = l_outOfBounds___redArg(v___x_2431_);
lean_dec(v___x_2431_);
v___x_2433_ = lean_unbox(v___x_2432_);
lean_dec(v___x_2432_);
v___y_2398_ = v___y_2417_;
v___y_2399_ = v___y_2418_;
v___y_2400_ = v___y_2419_;
v___y_2401_ = v___x_2428_;
v___y_2402_ = v___y_2420_;
v___y_2403_ = v___y_2423_;
v___y_2404_ = v___y_2422_;
v___y_2405_ = v___y_2424_;
v___y_2406_ = v___y_2425_;
v___y_2407_ = v___x_2433_;
goto v___jp_2397_;
}
else
{
uint8_t v___x_2434_; 
v___x_2434_ = lean_byte_array_fget(v_b_2100_, v___x_2429_);
v___y_2398_ = v___y_2417_;
v___y_2399_ = v___y_2418_;
v___y_2400_ = v___y_2419_;
v___y_2401_ = v___x_2428_;
v___y_2402_ = v___y_2420_;
v___y_2403_ = v___y_2423_;
v___y_2404_ = v___y_2422_;
v___y_2405_ = v___y_2424_;
v___y_2406_ = v___y_2425_;
v___y_2407_ = v___x_2434_;
goto v___jp_2397_;
}
}
v___jp_2435_:
{
uint64_t v___x_2446_; uint64_t v___x_2447_; uint64_t v___x_2448_; lean_object* v___x_2449_; uint8_t v___x_2450_; 
v___x_2446_ = lean_uint8_to_uint64(v___y_2445_);
v___x_2447_ = lean_uint64_shift_left(v___x_2446_, v___y_2444_);
v___x_2448_ = lean_uint64_lor(v___y_2437_, v___x_2447_);
v___x_2449_ = lean_unsigned_to_nat(23u);
v___x_2450_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_2100_, v___x_2449_);
if (v___x_2450_ == 0)
{
lean_object* v___x_2451_; lean_object* v___x_2452_; uint8_t v___x_2453_; 
v___x_2451_ = lean_box(v___x_2119_);
v___x_2452_ = l_outOfBounds___redArg(v___x_2451_);
lean_dec(v___x_2451_);
v___x_2453_ = lean_unbox(v___x_2452_);
lean_dec(v___x_2452_);
v___y_2417_ = v___y_2436_;
v___y_2418_ = v___y_2438_;
v___y_2419_ = v___y_2439_;
v___y_2420_ = v___y_2440_;
v___y_2421_ = v___x_2448_;
v___y_2422_ = v___y_2442_;
v___y_2423_ = v___y_2441_;
v___y_2424_ = v___y_2443_;
v___y_2425_ = v___y_2444_;
v___y_2426_ = v___x_2453_;
goto v___jp_2416_;
}
else
{
uint8_t v___x_2454_; 
v___x_2454_ = lean_byte_array_fget(v_b_2100_, v___x_2449_);
v___y_2417_ = v___y_2436_;
v___y_2418_ = v___y_2438_;
v___y_2419_ = v___y_2439_;
v___y_2420_ = v___y_2440_;
v___y_2421_ = v___x_2448_;
v___y_2422_ = v___y_2442_;
v___y_2423_ = v___y_2441_;
v___y_2424_ = v___y_2443_;
v___y_2425_ = v___y_2444_;
v___y_2426_ = v___x_2454_;
goto v___jp_2416_;
}
}
v___jp_2455_:
{
uint64_t v___x_2466_; uint64_t v___x_2467_; uint64_t v___x_2468_; lean_object* v___x_2469_; uint8_t v___x_2470_; 
v___x_2466_ = lean_uint8_to_uint64(v___y_2465_);
v___x_2467_ = lean_uint64_shift_left(v___x_2466_, v___y_2463_);
v___x_2468_ = lean_uint64_lor(v___y_2462_, v___x_2467_);
v___x_2469_ = lean_unsigned_to_nat(22u);
v___x_2470_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_2100_, v___x_2469_);
if (v___x_2470_ == 0)
{
lean_object* v___x_2471_; lean_object* v___x_2472_; uint8_t v___x_2473_; 
v___x_2471_ = lean_box(v___x_2119_);
v___x_2472_ = l_outOfBounds___redArg(v___x_2471_);
lean_dec(v___x_2471_);
v___x_2473_ = lean_unbox(v___x_2472_);
lean_dec(v___x_2472_);
v___y_2436_ = v___y_2456_;
v___y_2437_ = v___x_2468_;
v___y_2438_ = v___y_2457_;
v___y_2439_ = v___y_2458_;
v___y_2440_ = v___y_2459_;
v___y_2441_ = v___y_2461_;
v___y_2442_ = v___y_2460_;
v___y_2443_ = v___y_2463_;
v___y_2444_ = v___y_2464_;
v___y_2445_ = v___x_2473_;
goto v___jp_2435_;
}
else
{
uint8_t v___x_2474_; 
v___x_2474_ = lean_byte_array_fget(v_b_2100_, v___x_2469_);
v___y_2436_ = v___y_2456_;
v___y_2437_ = v___x_2468_;
v___y_2438_ = v___y_2457_;
v___y_2439_ = v___y_2458_;
v___y_2440_ = v___y_2459_;
v___y_2441_ = v___y_2461_;
v___y_2442_ = v___y_2460_;
v___y_2443_ = v___y_2463_;
v___y_2444_ = v___y_2464_;
v___y_2445_ = v___x_2474_;
goto v___jp_2435_;
}
}
v___jp_2475_:
{
uint64_t v___x_2486_; uint64_t v___x_2487_; uint64_t v___x_2488_; lean_object* v___x_2489_; uint8_t v___x_2490_; 
v___x_2486_ = lean_uint8_to_uint64(v___y_2485_);
v___x_2487_ = lean_uint64_shift_left(v___x_2486_, v___y_2480_);
v___x_2488_ = lean_uint64_lor(v___y_2479_, v___x_2487_);
v___x_2489_ = lean_unsigned_to_nat(21u);
v___x_2490_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_2100_, v___x_2489_);
if (v___x_2490_ == 0)
{
lean_object* v___x_2491_; lean_object* v___x_2492_; uint8_t v___x_2493_; 
v___x_2491_ = lean_box(v___x_2119_);
v___x_2492_ = l_outOfBounds___redArg(v___x_2491_);
lean_dec(v___x_2491_);
v___x_2493_ = lean_unbox(v___x_2492_);
lean_dec(v___x_2492_);
v___y_2456_ = v___y_2476_;
v___y_2457_ = v___y_2477_;
v___y_2458_ = v___y_2478_;
v___y_2459_ = v___y_2480_;
v___y_2460_ = v___y_2482_;
v___y_2461_ = v___y_2481_;
v___y_2462_ = v___x_2488_;
v___y_2463_ = v___y_2483_;
v___y_2464_ = v___y_2484_;
v___y_2465_ = v___x_2493_;
goto v___jp_2455_;
}
else
{
uint8_t v___x_2494_; 
v___x_2494_ = lean_byte_array_fget(v_b_2100_, v___x_2489_);
v___y_2456_ = v___y_2476_;
v___y_2457_ = v___y_2477_;
v___y_2458_ = v___y_2478_;
v___y_2459_ = v___y_2480_;
v___y_2460_ = v___y_2482_;
v___y_2461_ = v___y_2481_;
v___y_2462_ = v___x_2488_;
v___y_2463_ = v___y_2483_;
v___y_2464_ = v___y_2484_;
v___y_2465_ = v___x_2494_;
goto v___jp_2455_;
}
}
v___jp_2495_:
{
uint64_t v___x_2506_; uint64_t v___x_2507_; uint64_t v___x_2508_; lean_object* v___x_2509_; uint8_t v___x_2510_; 
v___x_2506_ = lean_uint8_to_uint64(v___y_2505_);
v___x_2507_ = lean_uint64_shift_left(v___x_2506_, v___y_2496_);
v___x_2508_ = lean_uint64_lor(v___y_2502_, v___x_2507_);
v___x_2509_ = lean_unsigned_to_nat(20u);
v___x_2510_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_2100_, v___x_2509_);
if (v___x_2510_ == 0)
{
lean_object* v___x_2511_; lean_object* v___x_2512_; uint8_t v___x_2513_; 
v___x_2511_ = lean_box(v___x_2119_);
v___x_2512_ = l_outOfBounds___redArg(v___x_2511_);
lean_dec(v___x_2511_);
v___x_2513_ = lean_unbox(v___x_2512_);
lean_dec(v___x_2512_);
v___y_2476_ = v___y_2496_;
v___y_2477_ = v___y_2497_;
v___y_2478_ = v___y_2498_;
v___y_2479_ = v___x_2508_;
v___y_2480_ = v___y_2499_;
v___y_2481_ = v___y_2501_;
v___y_2482_ = v___y_2500_;
v___y_2483_ = v___y_2503_;
v___y_2484_ = v___y_2504_;
v___y_2485_ = v___x_2513_;
goto v___jp_2475_;
}
else
{
uint8_t v___x_2514_; 
v___x_2514_ = lean_byte_array_fget(v_b_2100_, v___x_2509_);
v___y_2476_ = v___y_2496_;
v___y_2477_ = v___y_2497_;
v___y_2478_ = v___y_2498_;
v___y_2479_ = v___x_2508_;
v___y_2480_ = v___y_2499_;
v___y_2481_ = v___y_2501_;
v___y_2482_ = v___y_2500_;
v___y_2483_ = v___y_2503_;
v___y_2484_ = v___y_2504_;
v___y_2485_ = v___x_2514_;
goto v___jp_2475_;
}
}
v___jp_2515_:
{
uint64_t v___x_2526_; uint64_t v___x_2527_; uint64_t v___x_2528_; lean_object* v___x_2529_; uint8_t v___x_2530_; 
v___x_2526_ = lean_uint8_to_uint64(v___y_2525_);
v___x_2527_ = lean_uint64_shift_left(v___x_2526_, v___y_2522_);
v___x_2528_ = lean_uint64_lor(v___y_2521_, v___x_2527_);
v___x_2529_ = lean_unsigned_to_nat(19u);
v___x_2530_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_2100_, v___x_2529_);
if (v___x_2530_ == 0)
{
lean_object* v___x_2531_; lean_object* v___x_2532_; uint8_t v___x_2533_; 
v___x_2531_ = lean_box(v___x_2119_);
v___x_2532_ = l_outOfBounds___redArg(v___x_2531_);
lean_dec(v___x_2531_);
v___x_2533_ = lean_unbox(v___x_2532_);
lean_dec(v___x_2532_);
v___y_2496_ = v___y_2516_;
v___y_2497_ = v___y_2517_;
v___y_2498_ = v___y_2518_;
v___y_2499_ = v___y_2519_;
v___y_2500_ = v___y_2522_;
v___y_2501_ = v___y_2520_;
v___y_2502_ = v___x_2528_;
v___y_2503_ = v___y_2523_;
v___y_2504_ = v___y_2524_;
v___y_2505_ = v___x_2533_;
goto v___jp_2495_;
}
else
{
uint8_t v___x_2534_; 
v___x_2534_ = lean_byte_array_fget(v_b_2100_, v___x_2529_);
v___y_2496_ = v___y_2516_;
v___y_2497_ = v___y_2517_;
v___y_2498_ = v___y_2518_;
v___y_2499_ = v___y_2519_;
v___y_2500_ = v___y_2522_;
v___y_2501_ = v___y_2520_;
v___y_2502_ = v___x_2528_;
v___y_2503_ = v___y_2523_;
v___y_2504_ = v___y_2524_;
v___y_2505_ = v___x_2534_;
goto v___jp_2495_;
}
}
v___jp_2535_:
{
uint64_t v___x_2546_; uint64_t v___x_2547_; uint64_t v___x_2548_; lean_object* v___x_2549_; uint8_t v___x_2550_; 
v___x_2546_ = lean_uint8_to_uint64(v___y_2545_);
v___x_2547_ = lean_uint64_shift_left(v___x_2546_, v___y_2538_);
v___x_2548_ = lean_uint64_lor(v___y_2544_, v___x_2547_);
v___x_2549_ = lean_unsigned_to_nat(18u);
v___x_2550_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_2100_, v___x_2549_);
if (v___x_2550_ == 0)
{
lean_object* v___x_2551_; lean_object* v___x_2552_; uint8_t v___x_2553_; 
v___x_2551_ = lean_box(v___x_2119_);
v___x_2552_ = l_outOfBounds___redArg(v___x_2551_);
lean_dec(v___x_2551_);
v___x_2553_ = lean_unbox(v___x_2552_);
lean_dec(v___x_2552_);
v___y_2516_ = v___y_2536_;
v___y_2517_ = v___y_2537_;
v___y_2518_ = v___y_2538_;
v___y_2519_ = v___y_2539_;
v___y_2520_ = v___y_2541_;
v___y_2521_ = v___x_2548_;
v___y_2522_ = v___y_2540_;
v___y_2523_ = v___y_2542_;
v___y_2524_ = v___y_2543_;
v___y_2525_ = v___x_2553_;
goto v___jp_2515_;
}
else
{
uint8_t v___x_2554_; 
v___x_2554_ = lean_byte_array_fget(v_b_2100_, v___x_2549_);
v___y_2516_ = v___y_2536_;
v___y_2517_ = v___y_2537_;
v___y_2518_ = v___y_2538_;
v___y_2519_ = v___y_2539_;
v___y_2520_ = v___y_2541_;
v___y_2521_ = v___x_2548_;
v___y_2522_ = v___y_2540_;
v___y_2523_ = v___y_2542_;
v___y_2524_ = v___y_2543_;
v___y_2525_ = v___x_2554_;
goto v___jp_2515_;
}
}
v___jp_2555_:
{
uint64_t v___x_2565_; uint64_t v___x_2566_; lean_object* v___x_2567_; uint8_t v___x_2568_; 
v___x_2565_ = lean_uint8_to_uint64(v___y_2564_);
v___x_2566_ = lean_uint64_shift_left(v___x_2565_, v___y_2557_);
v___x_2567_ = lean_unsigned_to_nat(17u);
v___x_2568_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_2100_, v___x_2567_);
if (v___x_2568_ == 0)
{
lean_object* v___x_2569_; lean_object* v___x_2570_; uint8_t v___x_2571_; 
v___x_2569_ = lean_box(v___x_2119_);
v___x_2570_ = l_outOfBounds___redArg(v___x_2569_);
lean_dec(v___x_2569_);
v___x_2571_ = lean_unbox(v___x_2570_);
lean_dec(v___x_2570_);
v___y_2536_ = v___y_2556_;
v___y_2537_ = v___y_2557_;
v___y_2538_ = v___y_2558_;
v___y_2539_ = v___y_2559_;
v___y_2540_ = v___y_2561_;
v___y_2541_ = v___y_2560_;
v___y_2542_ = v___y_2562_;
v___y_2543_ = v___y_2563_;
v___y_2544_ = v___x_2566_;
v___y_2545_ = v___x_2571_;
goto v___jp_2535_;
}
else
{
uint8_t v___x_2572_; 
v___x_2572_ = lean_byte_array_fget(v_b_2100_, v___x_2567_);
v___y_2536_ = v___y_2556_;
v___y_2537_ = v___y_2557_;
v___y_2538_ = v___y_2558_;
v___y_2539_ = v___y_2559_;
v___y_2540_ = v___y_2561_;
v___y_2541_ = v___y_2560_;
v___y_2542_ = v___y_2562_;
v___y_2543_ = v___y_2563_;
v___y_2544_ = v___x_2566_;
v___y_2545_ = v___x_2572_;
goto v___jp_2535_;
}
}
v___jp_2573_:
{
uint64_t v___x_2583_; uint64_t v___x_2584_; lean_object* v___x_2585_; uint8_t v___x_2586_; 
v___x_2583_ = lean_uint8_to_uint64(v___y_2582_);
v___x_2584_ = lean_uint64_lor(v___y_2578_, v___x_2583_);
v___x_2585_ = lean_unsigned_to_nat(16u);
v___x_2586_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_2100_, v___x_2585_);
if (v___x_2586_ == 0)
{
lean_object* v___x_2587_; lean_object* v___x_2588_; uint8_t v___x_2589_; 
v___x_2587_ = lean_box(v___x_2119_);
v___x_2588_ = l_outOfBounds___redArg(v___x_2587_);
lean_dec(v___x_2587_);
v___x_2589_ = lean_unbox(v___x_2588_);
lean_dec(v___x_2588_);
v___y_2556_ = v___y_2574_;
v___y_2557_ = v___y_2575_;
v___y_2558_ = v___y_2576_;
v___y_2559_ = v___y_2577_;
v___y_2560_ = v___x_2584_;
v___y_2561_ = v___y_2579_;
v___y_2562_ = v___y_2580_;
v___y_2563_ = v___y_2581_;
v___y_2564_ = v___x_2589_;
goto v___jp_2555_;
}
else
{
uint8_t v___x_2590_; 
v___x_2590_ = lean_byte_array_fget(v_b_2100_, v___x_2585_);
v___y_2556_ = v___y_2574_;
v___y_2557_ = v___y_2575_;
v___y_2558_ = v___y_2576_;
v___y_2559_ = v___y_2577_;
v___y_2560_ = v___x_2584_;
v___y_2561_ = v___y_2579_;
v___y_2562_ = v___y_2580_;
v___y_2563_ = v___y_2581_;
v___y_2564_ = v___x_2590_;
goto v___jp_2555_;
}
}
v___jp_2591_:
{
uint64_t v___x_2600_; uint64_t v___x_2601_; uint64_t v___x_2602_; uint64_t v___x_2603_; lean_object* v___x_2604_; uint8_t v___x_2605_; 
v___x_2600_ = lean_uint8_to_uint64(v___y_2599_);
v___x_2601_ = 8ULL;
v___x_2602_ = lean_uint64_shift_left(v___x_2600_, v___x_2601_);
v___x_2603_ = lean_uint64_lor(v___y_2593_, v___x_2602_);
v___x_2604_ = lean_unsigned_to_nat(31u);
v___x_2605_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_2100_, v___x_2604_);
if (v___x_2605_ == 0)
{
lean_object* v___x_2606_; lean_object* v___x_2607_; uint8_t v___x_2608_; 
v___x_2606_ = lean_box(v___x_2119_);
v___x_2607_ = l_outOfBounds___redArg(v___x_2606_);
lean_dec(v___x_2606_);
v___x_2608_ = lean_unbox(v___x_2607_);
lean_dec(v___x_2607_);
v___y_2574_ = v___y_2592_;
v___y_2575_ = v___y_2594_;
v___y_2576_ = v___y_2595_;
v___y_2577_ = v___y_2596_;
v___y_2578_ = v___x_2603_;
v___y_2579_ = v___y_2597_;
v___y_2580_ = v___y_2598_;
v___y_2581_ = v___x_2601_;
v___y_2582_ = v___x_2608_;
goto v___jp_2573_;
}
else
{
uint8_t v___x_2609_; 
v___x_2609_ = lean_byte_array_fget(v_b_2100_, v___x_2604_);
v___y_2574_ = v___y_2592_;
v___y_2575_ = v___y_2594_;
v___y_2576_ = v___y_2595_;
v___y_2577_ = v___y_2596_;
v___y_2578_ = v___x_2603_;
v___y_2579_ = v___y_2597_;
v___y_2580_ = v___y_2598_;
v___y_2581_ = v___x_2601_;
v___y_2582_ = v___x_2609_;
goto v___jp_2573_;
}
}
v___jp_2610_:
{
uint64_t v___x_2618_; uint64_t v___x_2619_; uint64_t v___x_2620_; uint64_t v___x_2621_; lean_object* v___x_2622_; uint8_t v___x_2623_; 
v___x_2618_ = lean_uint8_to_uint64(v___y_2617_);
v___x_2619_ = 16ULL;
v___x_2620_ = lean_uint64_shift_left(v___x_2618_, v___x_2619_);
v___x_2621_ = lean_uint64_lor(v___y_2614_, v___x_2620_);
v___x_2622_ = lean_unsigned_to_nat(30u);
v___x_2623_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_2100_, v___x_2622_);
if (v___x_2623_ == 0)
{
lean_object* v___x_2624_; lean_object* v___x_2625_; uint8_t v___x_2626_; 
v___x_2624_ = lean_box(v___x_2119_);
v___x_2625_ = l_outOfBounds___redArg(v___x_2624_);
lean_dec(v___x_2624_);
v___x_2626_ = lean_unbox(v___x_2625_);
lean_dec(v___x_2625_);
v___y_2592_ = v___y_2611_;
v___y_2593_ = v___x_2621_;
v___y_2594_ = v___y_2612_;
v___y_2595_ = v___y_2613_;
v___y_2596_ = v___y_2615_;
v___y_2597_ = v___y_2616_;
v___y_2598_ = v___x_2619_;
v___y_2599_ = v___x_2626_;
goto v___jp_2591_;
}
else
{
uint8_t v___x_2627_; 
v___x_2627_ = lean_byte_array_fget(v_b_2100_, v___x_2622_);
v___y_2592_ = v___y_2611_;
v___y_2593_ = v___x_2621_;
v___y_2594_ = v___y_2612_;
v___y_2595_ = v___y_2613_;
v___y_2596_ = v___y_2615_;
v___y_2597_ = v___y_2616_;
v___y_2598_ = v___x_2619_;
v___y_2599_ = v___x_2627_;
goto v___jp_2591_;
}
}
v___jp_2628_:
{
uint64_t v___x_2635_; uint64_t v___x_2636_; uint64_t v___x_2637_; uint64_t v___x_2638_; lean_object* v___x_2639_; uint8_t v___x_2640_; 
v___x_2635_ = lean_uint8_to_uint64(v___y_2634_);
v___x_2636_ = 24ULL;
v___x_2637_ = lean_uint64_shift_left(v___x_2635_, v___x_2636_);
v___x_2638_ = lean_uint64_lor(v___y_2633_, v___x_2637_);
v___x_2639_ = lean_unsigned_to_nat(29u);
v___x_2640_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_2100_, v___x_2639_);
if (v___x_2640_ == 0)
{
lean_object* v___x_2641_; lean_object* v___x_2642_; uint8_t v___x_2643_; 
v___x_2641_ = lean_box(v___x_2119_);
v___x_2642_ = l_outOfBounds___redArg(v___x_2641_);
lean_dec(v___x_2641_);
v___x_2643_ = lean_unbox(v___x_2642_);
lean_dec(v___x_2642_);
v___y_2611_ = v___y_2629_;
v___y_2612_ = v___y_2630_;
v___y_2613_ = v___y_2631_;
v___y_2614_ = v___x_2638_;
v___y_2615_ = v___x_2636_;
v___y_2616_ = v___y_2632_;
v___y_2617_ = v___x_2643_;
goto v___jp_2610_;
}
else
{
uint8_t v___x_2644_; 
v___x_2644_ = lean_byte_array_fget(v_b_2100_, v___x_2639_);
v___y_2611_ = v___y_2629_;
v___y_2612_ = v___y_2630_;
v___y_2613_ = v___y_2631_;
v___y_2614_ = v___x_2638_;
v___y_2615_ = v___x_2636_;
v___y_2616_ = v___y_2632_;
v___y_2617_ = v___x_2644_;
goto v___jp_2610_;
}
}
v___jp_2645_:
{
uint64_t v___x_2651_; uint64_t v___x_2652_; uint64_t v___x_2653_; uint64_t v___x_2654_; lean_object* v___x_2655_; uint8_t v___x_2656_; 
v___x_2651_ = lean_uint8_to_uint64(v___y_2650_);
v___x_2652_ = 32ULL;
v___x_2653_ = lean_uint64_shift_left(v___x_2651_, v___x_2652_);
v___x_2654_ = lean_uint64_lor(v___y_2649_, v___x_2653_);
v___x_2655_ = lean_unsigned_to_nat(28u);
v___x_2656_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_2100_, v___x_2655_);
if (v___x_2656_ == 0)
{
lean_object* v___x_2657_; lean_object* v___x_2658_; uint8_t v___x_2659_; 
v___x_2657_ = lean_box(v___x_2119_);
v___x_2658_ = l_outOfBounds___redArg(v___x_2657_);
lean_dec(v___x_2657_);
v___x_2659_ = lean_unbox(v___x_2658_);
lean_dec(v___x_2658_);
v___y_2629_ = v___x_2652_;
v___y_2630_ = v___y_2646_;
v___y_2631_ = v___y_2647_;
v___y_2632_ = v___y_2648_;
v___y_2633_ = v___x_2654_;
v___y_2634_ = v___x_2659_;
goto v___jp_2628_;
}
else
{
uint8_t v___x_2660_; 
v___x_2660_ = lean_byte_array_fget(v_b_2100_, v___x_2655_);
v___y_2629_ = v___x_2652_;
v___y_2630_ = v___y_2646_;
v___y_2631_ = v___y_2647_;
v___y_2632_ = v___y_2648_;
v___y_2633_ = v___x_2654_;
v___y_2634_ = v___x_2660_;
goto v___jp_2628_;
}
}
v___jp_2661_:
{
uint64_t v___x_2666_; uint64_t v___x_2667_; uint64_t v___x_2668_; uint64_t v___x_2669_; lean_object* v___x_2670_; uint8_t v___x_2671_; 
v___x_2666_ = lean_uint8_to_uint64(v___y_2665_);
v___x_2667_ = 40ULL;
v___x_2668_ = lean_uint64_shift_left(v___x_2666_, v___x_2667_);
v___x_2669_ = lean_uint64_lor(v___y_2664_, v___x_2668_);
v___x_2670_ = lean_unsigned_to_nat(27u);
v___x_2671_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_2100_, v___x_2670_);
if (v___x_2671_ == 0)
{
lean_object* v___x_2672_; lean_object* v___x_2673_; uint8_t v___x_2674_; 
v___x_2672_ = lean_box(v___x_2119_);
v___x_2673_ = l_outOfBounds___redArg(v___x_2672_);
lean_dec(v___x_2672_);
v___x_2674_ = lean_unbox(v___x_2673_);
lean_dec(v___x_2673_);
v___y_2646_ = v___y_2662_;
v___y_2647_ = v___y_2663_;
v___y_2648_ = v___x_2667_;
v___y_2649_ = v___x_2669_;
v___y_2650_ = v___x_2674_;
goto v___jp_2645_;
}
else
{
uint8_t v___x_2675_; 
v___x_2675_ = lean_byte_array_fget(v_b_2100_, v___x_2670_);
v___y_2646_ = v___y_2662_;
v___y_2647_ = v___y_2663_;
v___y_2648_ = v___x_2667_;
v___y_2649_ = v___x_2669_;
v___y_2650_ = v___x_2675_;
goto v___jp_2645_;
}
}
v___jp_2676_:
{
uint64_t v___x_2680_; uint64_t v___x_2681_; uint64_t v___x_2682_; uint64_t v___x_2683_; lean_object* v___x_2684_; uint8_t v___x_2685_; 
v___x_2680_ = lean_uint8_to_uint64(v___y_2679_);
v___x_2681_ = 48ULL;
v___x_2682_ = lean_uint64_shift_left(v___x_2680_, v___x_2681_);
v___x_2683_ = lean_uint64_lor(v___y_2678_, v___x_2682_);
v___x_2684_ = lean_unsigned_to_nat(26u);
v___x_2685_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_2100_, v___x_2684_);
if (v___x_2685_ == 0)
{
lean_object* v___x_2686_; lean_object* v___x_2687_; uint8_t v___x_2688_; 
v___x_2686_ = lean_box(v___x_2119_);
v___x_2687_ = l_outOfBounds___redArg(v___x_2686_);
lean_dec(v___x_2686_);
v___x_2688_ = lean_unbox(v___x_2687_);
lean_dec(v___x_2687_);
v___y_2662_ = v___y_2677_;
v___y_2663_ = v___x_2681_;
v___y_2664_ = v___x_2683_;
v___y_2665_ = v___x_2688_;
goto v___jp_2661_;
}
else
{
uint8_t v___x_2689_; 
v___x_2689_ = lean_byte_array_fget(v_b_2100_, v___x_2684_);
v___y_2662_ = v___y_2677_;
v___y_2663_ = v___x_2681_;
v___y_2664_ = v___x_2683_;
v___y_2665_ = v___x_2689_;
goto v___jp_2661_;
}
}
v___jp_2690_:
{
uint64_t v___x_2692_; uint64_t v___x_2693_; uint64_t v___x_2694_; lean_object* v___x_2695_; uint8_t v___x_2696_; 
v___x_2692_ = lean_uint8_to_uint64(v___y_2691_);
v___x_2693_ = 56ULL;
v___x_2694_ = lean_uint64_shift_left(v___x_2692_, v___x_2693_);
v___x_2695_ = lean_unsigned_to_nat(25u);
v___x_2696_ = l_SecpCt_Fe_ofBytes___lam__0(v_b_2100_, v___x_2695_);
if (v___x_2696_ == 0)
{
lean_object* v___x_2697_; lean_object* v___x_2698_; uint8_t v___x_2699_; 
v___x_2697_ = lean_box(v___x_2119_);
v___x_2698_ = l_outOfBounds___redArg(v___x_2697_);
lean_dec(v___x_2697_);
v___x_2699_ = lean_unbox(v___x_2698_);
lean_dec(v___x_2698_);
v___y_2677_ = v___x_2693_;
v___y_2678_ = v___x_2694_;
v___y_2679_ = v___x_2699_;
goto v___jp_2676_;
}
else
{
uint8_t v___x_2700_; 
v___x_2700_ = lean_byte_array_fget(v_b_2100_, v___x_2695_);
v___y_2677_ = v___x_2693_;
v___y_2678_ = v___x_2694_;
v___y_2679_ = v___x_2700_;
goto v___jp_2676_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_SecpCt_Fe_ofBytes_x3f___boxed(lean_object* v_b_2706_){
_start:
{
lean_object* v_res_2707_; 
v_res_2707_ = l_SecpCt_Fe_ofBytes_x3f(v_b_2706_);
lean_dec_ref(v_b_2706_);
return v_res_2707_;
}
}
LEAN_EXPORT lean_object* l_SecpCt_Fe_sqrt_x3f(lean_object* v_a_2708_){
_start:
{
uint64_t v___x_2709_; uint64_t v___x_2710_; uint64_t v___x_2711_; lean_object* v_root_2712_; lean_object* v___x_2713_; uint8_t v___x_2714_; 
v___x_2709_ = 18446744072635809548ULL;
v___x_2710_ = 18446744073709551615ULL;
v___x_2711_ = 4611686018427387903ULL;
lean_inc_ref(v_a_2708_);
v_root_2712_ = l_SecpCt_Fe_power(v_a_2708_, v___x_2709_, v___x_2710_, v___x_2710_, v___x_2711_);
lean_inc_ref(v_root_2712_);
v___x_2713_ = l_SecpCt_Fe_mul(v_root_2712_, v_root_2712_);
v___x_2714_ = l_SecpCt_Fe_same(v___x_2713_, v_a_2708_);
lean_dec_ref(v_a_2708_);
lean_dec_ref(v___x_2713_);
if (v___x_2714_ == 0)
{
lean_object* v___x_2715_; 
lean_dec_ref(v_root_2712_);
v___x_2715_ = lean_box(0);
return v___x_2715_;
}
else
{
lean_object* v___x_2716_; 
v___x_2716_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2716_, 0, v_root_2712_);
return v___x_2716_;
}
}
}
static lean_object* _init_l_SecpCt_Fe_bytes___closed__0(void){
_start:
{
lean_object* v___x_2717_; lean_object* v___x_2718_; 
v___x_2717_ = lean_unsigned_to_nat(32u);
v___x_2718_ = lean_mk_empty_byte_array(v___x_2717_);
return v___x_2718_;
}
}
LEAN_EXPORT lean_object* l_SecpCt_Fe_bytes(lean_object* v_a_2719_){
_start:
{
uint64_t v_a0_2720_; uint64_t v_a1_2721_; uint64_t v_a2_2722_; uint64_t v_a3_2723_; lean_object* v___x_2724_; uint64_t v___x_2725_; uint64_t v___x_2726_; uint8_t v___x_2727_; lean_object* v___x_2728_; uint64_t v___x_2729_; uint64_t v___x_2730_; uint8_t v___x_2731_; lean_object* v___x_2732_; uint64_t v___x_2733_; uint64_t v___x_2734_; uint8_t v___x_2735_; lean_object* v___x_2736_; uint64_t v___x_2737_; uint64_t v___x_2738_; uint8_t v___x_2739_; lean_object* v___x_2740_; uint64_t v___x_2741_; uint64_t v___x_2742_; uint8_t v___x_2743_; lean_object* v___x_2744_; uint64_t v___x_2745_; uint64_t v___x_2746_; uint8_t v___x_2747_; lean_object* v___x_2748_; uint64_t v___x_2749_; uint64_t v___x_2750_; uint8_t v___x_2751_; lean_object* v___x_2752_; uint8_t v___x_2753_; lean_object* v___x_2754_; uint64_t v___x_2755_; uint8_t v___x_2756_; lean_object* v___x_2757_; uint64_t v___x_2758_; uint8_t v___x_2759_; lean_object* v___x_2760_; uint64_t v___x_2761_; uint8_t v___x_2762_; lean_object* v___x_2763_; uint64_t v___x_2764_; uint8_t v___x_2765_; lean_object* v___x_2766_; uint64_t v___x_2767_; uint8_t v___x_2768_; lean_object* v___x_2769_; uint64_t v___x_2770_; uint8_t v___x_2771_; lean_object* v___x_2772_; uint64_t v___x_2773_; uint8_t v___x_2774_; lean_object* v___x_2775_; uint8_t v___x_2776_; lean_object* v___x_2777_; uint64_t v___x_2778_; uint8_t v___x_2779_; lean_object* v___x_2780_; uint64_t v___x_2781_; uint8_t v___x_2782_; lean_object* v___x_2783_; uint64_t v___x_2784_; uint8_t v___x_2785_; lean_object* v___x_2786_; uint64_t v___x_2787_; uint8_t v___x_2788_; lean_object* v___x_2789_; uint64_t v___x_2790_; uint8_t v___x_2791_; lean_object* v___x_2792_; uint64_t v___x_2793_; uint8_t v___x_2794_; lean_object* v___x_2795_; uint64_t v___x_2796_; uint8_t v___x_2797_; lean_object* v___x_2798_; uint8_t v___x_2799_; lean_object* v___x_2800_; uint64_t v___x_2801_; uint8_t v___x_2802_; lean_object* v___x_2803_; uint64_t v___x_2804_; uint8_t v___x_2805_; lean_object* v___x_2806_; uint64_t v___x_2807_; uint8_t v___x_2808_; lean_object* v___x_2809_; uint64_t v___x_2810_; uint8_t v___x_2811_; lean_object* v___x_2812_; uint64_t v___x_2813_; uint8_t v___x_2814_; lean_object* v___x_2815_; uint64_t v___x_2816_; uint8_t v___x_2817_; lean_object* v___x_2818_; uint64_t v___x_2819_; uint8_t v___x_2820_; lean_object* v___x_2821_; uint8_t v___x_2822_; lean_object* v___x_2823_; 
v_a0_2720_ = lean_ctor_get_uint64(v_a_2719_, 0);
v_a1_2721_ = lean_ctor_get_uint64(v_a_2719_, 8);
v_a2_2722_ = lean_ctor_get_uint64(v_a_2719_, 16);
v_a3_2723_ = lean_ctor_get_uint64(v_a_2719_, 24);
v___x_2724_ = lean_obj_once(&l_SecpCt_Fe_bytes___closed__0, &l_SecpCt_Fe_bytes___closed__0_once, _init_l_SecpCt_Fe_bytes___closed__0);
v___x_2725_ = 56ULL;
v___x_2726_ = lean_uint64_shift_right(v_a3_2723_, v___x_2725_);
v___x_2727_ = lean_uint64_to_uint8(v___x_2726_);
v___x_2728_ = lean_byte_array_push(v___x_2724_, v___x_2727_);
v___x_2729_ = 48ULL;
v___x_2730_ = lean_uint64_shift_right(v_a3_2723_, v___x_2729_);
v___x_2731_ = lean_uint64_to_uint8(v___x_2730_);
v___x_2732_ = lean_byte_array_push(v___x_2728_, v___x_2731_);
v___x_2733_ = 40ULL;
v___x_2734_ = lean_uint64_shift_right(v_a3_2723_, v___x_2733_);
v___x_2735_ = lean_uint64_to_uint8(v___x_2734_);
v___x_2736_ = lean_byte_array_push(v___x_2732_, v___x_2735_);
v___x_2737_ = 32ULL;
v___x_2738_ = lean_uint64_shift_right(v_a3_2723_, v___x_2737_);
v___x_2739_ = lean_uint64_to_uint8(v___x_2738_);
v___x_2740_ = lean_byte_array_push(v___x_2736_, v___x_2739_);
v___x_2741_ = 24ULL;
v___x_2742_ = lean_uint64_shift_right(v_a3_2723_, v___x_2741_);
v___x_2743_ = lean_uint64_to_uint8(v___x_2742_);
v___x_2744_ = lean_byte_array_push(v___x_2740_, v___x_2743_);
v___x_2745_ = 16ULL;
v___x_2746_ = lean_uint64_shift_right(v_a3_2723_, v___x_2745_);
v___x_2747_ = lean_uint64_to_uint8(v___x_2746_);
v___x_2748_ = lean_byte_array_push(v___x_2744_, v___x_2747_);
v___x_2749_ = 8ULL;
v___x_2750_ = lean_uint64_shift_right(v_a3_2723_, v___x_2749_);
v___x_2751_ = lean_uint64_to_uint8(v___x_2750_);
v___x_2752_ = lean_byte_array_push(v___x_2748_, v___x_2751_);
v___x_2753_ = lean_uint64_to_uint8(v_a3_2723_);
v___x_2754_ = lean_byte_array_push(v___x_2752_, v___x_2753_);
v___x_2755_ = lean_uint64_shift_right(v_a2_2722_, v___x_2725_);
v___x_2756_ = lean_uint64_to_uint8(v___x_2755_);
v___x_2757_ = lean_byte_array_push(v___x_2754_, v___x_2756_);
v___x_2758_ = lean_uint64_shift_right(v_a2_2722_, v___x_2729_);
v___x_2759_ = lean_uint64_to_uint8(v___x_2758_);
v___x_2760_ = lean_byte_array_push(v___x_2757_, v___x_2759_);
v___x_2761_ = lean_uint64_shift_right(v_a2_2722_, v___x_2733_);
v___x_2762_ = lean_uint64_to_uint8(v___x_2761_);
v___x_2763_ = lean_byte_array_push(v___x_2760_, v___x_2762_);
v___x_2764_ = lean_uint64_shift_right(v_a2_2722_, v___x_2737_);
v___x_2765_ = lean_uint64_to_uint8(v___x_2764_);
v___x_2766_ = lean_byte_array_push(v___x_2763_, v___x_2765_);
v___x_2767_ = lean_uint64_shift_right(v_a2_2722_, v___x_2741_);
v___x_2768_ = lean_uint64_to_uint8(v___x_2767_);
v___x_2769_ = lean_byte_array_push(v___x_2766_, v___x_2768_);
v___x_2770_ = lean_uint64_shift_right(v_a2_2722_, v___x_2745_);
v___x_2771_ = lean_uint64_to_uint8(v___x_2770_);
v___x_2772_ = lean_byte_array_push(v___x_2769_, v___x_2771_);
v___x_2773_ = lean_uint64_shift_right(v_a2_2722_, v___x_2749_);
v___x_2774_ = lean_uint64_to_uint8(v___x_2773_);
v___x_2775_ = lean_byte_array_push(v___x_2772_, v___x_2774_);
v___x_2776_ = lean_uint64_to_uint8(v_a2_2722_);
v___x_2777_ = lean_byte_array_push(v___x_2775_, v___x_2776_);
v___x_2778_ = lean_uint64_shift_right(v_a1_2721_, v___x_2725_);
v___x_2779_ = lean_uint64_to_uint8(v___x_2778_);
v___x_2780_ = lean_byte_array_push(v___x_2777_, v___x_2779_);
v___x_2781_ = lean_uint64_shift_right(v_a1_2721_, v___x_2729_);
v___x_2782_ = lean_uint64_to_uint8(v___x_2781_);
v___x_2783_ = lean_byte_array_push(v___x_2780_, v___x_2782_);
v___x_2784_ = lean_uint64_shift_right(v_a1_2721_, v___x_2733_);
v___x_2785_ = lean_uint64_to_uint8(v___x_2784_);
v___x_2786_ = lean_byte_array_push(v___x_2783_, v___x_2785_);
v___x_2787_ = lean_uint64_shift_right(v_a1_2721_, v___x_2737_);
v___x_2788_ = lean_uint64_to_uint8(v___x_2787_);
v___x_2789_ = lean_byte_array_push(v___x_2786_, v___x_2788_);
v___x_2790_ = lean_uint64_shift_right(v_a1_2721_, v___x_2741_);
v___x_2791_ = lean_uint64_to_uint8(v___x_2790_);
v___x_2792_ = lean_byte_array_push(v___x_2789_, v___x_2791_);
v___x_2793_ = lean_uint64_shift_right(v_a1_2721_, v___x_2745_);
v___x_2794_ = lean_uint64_to_uint8(v___x_2793_);
v___x_2795_ = lean_byte_array_push(v___x_2792_, v___x_2794_);
v___x_2796_ = lean_uint64_shift_right(v_a1_2721_, v___x_2749_);
v___x_2797_ = lean_uint64_to_uint8(v___x_2796_);
v___x_2798_ = lean_byte_array_push(v___x_2795_, v___x_2797_);
v___x_2799_ = lean_uint64_to_uint8(v_a1_2721_);
v___x_2800_ = lean_byte_array_push(v___x_2798_, v___x_2799_);
v___x_2801_ = lean_uint64_shift_right(v_a0_2720_, v___x_2725_);
v___x_2802_ = lean_uint64_to_uint8(v___x_2801_);
v___x_2803_ = lean_byte_array_push(v___x_2800_, v___x_2802_);
v___x_2804_ = lean_uint64_shift_right(v_a0_2720_, v___x_2729_);
v___x_2805_ = lean_uint64_to_uint8(v___x_2804_);
v___x_2806_ = lean_byte_array_push(v___x_2803_, v___x_2805_);
v___x_2807_ = lean_uint64_shift_right(v_a0_2720_, v___x_2733_);
v___x_2808_ = lean_uint64_to_uint8(v___x_2807_);
v___x_2809_ = lean_byte_array_push(v___x_2806_, v___x_2808_);
v___x_2810_ = lean_uint64_shift_right(v_a0_2720_, v___x_2737_);
v___x_2811_ = lean_uint64_to_uint8(v___x_2810_);
v___x_2812_ = lean_byte_array_push(v___x_2809_, v___x_2811_);
v___x_2813_ = lean_uint64_shift_right(v_a0_2720_, v___x_2741_);
v___x_2814_ = lean_uint64_to_uint8(v___x_2813_);
v___x_2815_ = lean_byte_array_push(v___x_2812_, v___x_2814_);
v___x_2816_ = lean_uint64_shift_right(v_a0_2720_, v___x_2745_);
v___x_2817_ = lean_uint64_to_uint8(v___x_2816_);
v___x_2818_ = lean_byte_array_push(v___x_2815_, v___x_2817_);
v___x_2819_ = lean_uint64_shift_right(v_a0_2720_, v___x_2749_);
v___x_2820_ = lean_uint64_to_uint8(v___x_2819_);
v___x_2821_ = lean_byte_array_push(v___x_2818_, v___x_2820_);
v___x_2822_ = lean_uint64_to_uint8(v_a0_2720_);
v___x_2823_ = lean_byte_array_push(v___x_2821_, v___x_2822_);
return v___x_2823_;
}
}
LEAN_EXPORT lean_object* l_SecpCt_Fe_bytes___boxed(lean_object* v_a_2824_){
_start:
{
lean_object* v_res_2825_; 
v_res_2825_ = l_SecpCt_Fe_bytes(v_a_2824_);
lean_dec_ref(v_a_2824_);
return v_res_2825_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_siloasm_SecpCt_Word(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_SecpCt_Field(uint8_t builtin) {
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
res = initialize_siloasm_SecpCt_Word(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_SecpCt_Fe_c = _init_l_SecpCt_Fe_c();
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
