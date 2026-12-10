// Lean compiler output
// Module: Gen_naive_bitvec_O3_p1
// Imports: public import Init public meta import Init public import SecpCt.Field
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
uint64_t lean_uint64_land(uint64_t, uint64_t);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_sub(uint64_t, uint64_t);
uint64_t lean_uint64_shift_left(uint64_t, uint64_t);
uint64_t lean_uint64_lor(uint64_t, uint64_t);
lean_object* lean_uint64_to_nat(uint64_t);
lean_object* l_BitVec_not(lean_object*, lean_object*);
lean_object* lean_nat_land(lean_object*, lean_object*);
lean_object* lean_nat_lor(lean_object*, lean_object*);
uint64_t lean_uint64_of_nat_mk(lean_object*);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
uint64_t lean_uint64_complement(uint64_t);
lean_object* l_BitVec_ofNat(lean_object*, lean_object*);
uint64_t lean_uint64_mul(uint64_t, uint64_t);
uint64_t lean_uint64_add(uint64_t, uint64_t);
lean_object* l_BitVec_add(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
lean_object* l_BitVec_sshiftRight(lean_object*, lean_object*, lean_object*);
lean_object* l_BitVec_sub(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_lxor(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_rtUlt64(uint64_t, uint64_t);
LEAN_EXPORT lean_object* l_rtUlt64___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_rtSlt64(uint64_t, uint64_t);
LEAN_EXPORT lean_object* l_rtSlt64___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_rtMulh64(uint64_t, uint64_t);
LEAN_EXPORT lean_object* l_rtMulh64___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_rtAshr64(uint64_t, uint64_t);
LEAN_EXPORT lean_object* l_rtAshr64___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_RoundTripX64_naive__bitvec__O3__p1_feAddBvO3P1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_RoundTripX64_naive__bitvec__O3__p1_feAddBvO3P1___closed__0;
static lean_once_cell_t l_RoundTripX64_naive__bitvec__O3__p1_feAddBvO3P1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_RoundTripX64_naive__bitvec__O3__p1_feAddBvO3P1___closed__1;
static lean_once_cell_t l_RoundTripX64_naive__bitvec__O3__p1_feAddBvO3P1___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_RoundTripX64_naive__bitvec__O3__p1_feAddBvO3P1___closed__2;
static lean_once_cell_t l_RoundTripX64_naive__bitvec__O3__p1_feAddBvO3P1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_RoundTripX64_naive__bitvec__O3__p1_feAddBvO3P1___closed__3;
static lean_once_cell_t l_RoundTripX64_naive__bitvec__O3__p1_feAddBvO3P1___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_RoundTripX64_naive__bitvec__O3__p1_feAddBvO3P1___closed__4;
static lean_once_cell_t l_RoundTripX64_naive__bitvec__O3__p1_feAddBvO3P1___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_RoundTripX64_naive__bitvec__O3__p1_feAddBvO3P1___closed__5;
LEAN_EXPORT lean_object* l_RoundTripX64_naive__bitvec__O3__p1_feAddBvO3P1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_RoundTripX64_naive__bitvec__O3__p1_feAddBvO3P1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_RoundTripX64_naive__bitvec__O3__p1_feChooseBvO3P1(uint64_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_RoundTripX64_naive__bitvec__O3__p1_feChooseBvO3P1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_rtUlt64(uint64_t v_a_1_, uint64_t v_b_2_){
_start:
{
uint64_t v___x_3_; uint64_t v___x_4_; uint64_t v___x_5_; uint64_t v___x_6_; uint64_t v___x_7_; uint64_t v___x_8_; uint64_t v___x_9_; uint64_t v___x_10_; 
v___x_3_ = lean_uint64_complement(v_a_1_);
v___x_4_ = lean_uint64_land(v___x_3_, v_b_2_);
v___x_5_ = lean_uint64_lor(v___x_3_, v_b_2_);
v___x_6_ = lean_uint64_sub(v_a_1_, v_b_2_);
v___x_7_ = lean_uint64_land(v___x_5_, v___x_6_);
v___x_8_ = lean_uint64_lor(v___x_4_, v___x_7_);
v___x_9_ = 63ULL;
v___x_10_ = lean_uint64_shift_right(v___x_8_, v___x_9_);
return v___x_10_;
}
}
LEAN_EXPORT lean_object* l_rtUlt64___boxed(lean_object* v_a_11_, lean_object* v_b_12_){
_start:
{
uint64_t v_a_boxed_13_; uint64_t v_b_boxed_14_; uint64_t v_res_15_; lean_object* v_r_16_; 
v_a_boxed_13_ = lean_unbox_uint64(v_a_11_);
lean_dec_ref(v_a_11_);
v_b_boxed_14_ = lean_unbox_uint64(v_b_12_);
lean_dec_ref(v_b_12_);
v_res_15_ = l_rtUlt64(v_a_boxed_13_, v_b_boxed_14_);
v_r_16_ = lean_box_uint64(v_res_15_);
return v_r_16_;
}
}
LEAN_EXPORT uint64_t l_rtSlt64(uint64_t v_a_17_, uint64_t v_b_18_){
_start:
{
uint64_t v___x_19_; uint64_t v___x_20_; uint64_t v___x_21_; uint64_t v___x_22_; uint64_t v___x_23_; uint64_t v___x_24_; uint64_t v___x_25_; uint64_t v___x_26_; uint64_t v___x_27_; uint64_t v___x_28_; uint64_t v___x_29_; 
v___x_19_ = 9223372036854775808ULL;
v___x_20_ = lean_uint64_xor(v_a_17_, v___x_19_);
v___x_21_ = lean_uint64_xor(v_b_18_, v___x_19_);
v___x_22_ = lean_uint64_complement(v___x_20_);
v___x_23_ = lean_uint64_land(v___x_22_, v___x_21_);
v___x_24_ = lean_uint64_lor(v___x_22_, v___x_21_);
v___x_25_ = lean_uint64_sub(v___x_20_, v___x_21_);
v___x_26_ = lean_uint64_land(v___x_24_, v___x_25_);
v___x_27_ = lean_uint64_lor(v___x_23_, v___x_26_);
v___x_28_ = 63ULL;
v___x_29_ = lean_uint64_shift_right(v___x_27_, v___x_28_);
return v___x_29_;
}
}
LEAN_EXPORT lean_object* l_rtSlt64___boxed(lean_object* v_a_30_, lean_object* v_b_31_){
_start:
{
uint64_t v_a_boxed_32_; uint64_t v_b_boxed_33_; uint64_t v_res_34_; lean_object* v_r_35_; 
v_a_boxed_32_ = lean_unbox_uint64(v_a_30_);
lean_dec_ref(v_a_30_);
v_b_boxed_33_ = lean_unbox_uint64(v_b_31_);
lean_dec_ref(v_b_31_);
v_res_34_ = l_rtSlt64(v_a_boxed_32_, v_b_boxed_33_);
v_r_35_ = lean_box_uint64(v_res_34_);
return v_r_35_;
}
}
LEAN_EXPORT uint64_t l_rtMulh64(uint64_t v_a_36_, uint64_t v_b_37_){
_start:
{
uint64_t v___x_38_; uint64_t v_a0_39_; uint64_t v___x_40_; uint64_t v_a1_41_; uint64_t v_b0_42_; uint64_t v_b1_43_; uint64_t v_p00_44_; uint64_t v_p01_45_; uint64_t v_p10_46_; uint64_t v_p11_47_; uint64_t v___x_48_; uint64_t v___x_49_; uint64_t v___x_50_; uint64_t v___x_51_; uint64_t v_mid_52_; uint64_t v___x_53_; uint64_t v___x_54_; uint64_t v___x_55_; uint64_t v___x_56_; uint64_t v___x_57_; uint64_t v___x_58_; uint64_t v___x_59_; uint64_t v___x_60_; uint64_t v___x_61_; uint64_t v___x_62_; uint64_t v___x_63_; uint64_t v___x_64_; uint64_t v___x_65_; uint64_t v___x_66_; uint64_t v___x_67_; uint64_t v___x_68_; 
v___x_38_ = 4294967295ULL;
v_a0_39_ = lean_uint64_land(v_a_36_, v___x_38_);
v___x_40_ = 32ULL;
v_a1_41_ = lean_uint64_shift_right(v_a_36_, v___x_40_);
v_b0_42_ = lean_uint64_land(v_b_37_, v___x_38_);
v_b1_43_ = lean_uint64_shift_right(v_b_37_, v___x_40_);
v_p00_44_ = lean_uint64_mul(v_a0_39_, v_b0_42_);
v_p01_45_ = lean_uint64_mul(v_a0_39_, v_b1_43_);
v_p10_46_ = lean_uint64_mul(v_a1_41_, v_b0_42_);
v_p11_47_ = lean_uint64_mul(v_a1_41_, v_b1_43_);
v___x_48_ = lean_uint64_shift_right(v_p00_44_, v___x_40_);
v___x_49_ = lean_uint64_land(v_p01_45_, v___x_38_);
v___x_50_ = lean_uint64_add(v___x_48_, v___x_49_);
v___x_51_ = lean_uint64_land(v_p10_46_, v___x_38_);
v_mid_52_ = lean_uint64_add(v___x_50_, v___x_51_);
v___x_53_ = lean_uint64_shift_right(v_p01_45_, v___x_40_);
v___x_54_ = lean_uint64_add(v_p11_47_, v___x_53_);
v___x_55_ = lean_uint64_shift_right(v_p10_46_, v___x_40_);
v___x_56_ = lean_uint64_add(v___x_54_, v___x_55_);
v___x_57_ = lean_uint64_shift_right(v_mid_52_, v___x_40_);
v___x_58_ = lean_uint64_add(v___x_56_, v___x_57_);
v___x_59_ = 0ULL;
v___x_60_ = 63ULL;
v___x_61_ = lean_uint64_shift_right(v_a_36_, v___x_60_);
v___x_62_ = lean_uint64_sub(v___x_59_, v___x_61_);
v___x_63_ = lean_uint64_land(v___x_62_, v_b_37_);
v___x_64_ = lean_uint64_sub(v___x_58_, v___x_63_);
v___x_65_ = lean_uint64_shift_right(v_b_37_, v___x_60_);
v___x_66_ = lean_uint64_sub(v___x_59_, v___x_65_);
v___x_67_ = lean_uint64_land(v___x_66_, v_a_36_);
v___x_68_ = lean_uint64_sub(v___x_64_, v___x_67_);
return v___x_68_;
}
}
LEAN_EXPORT lean_object* l_rtMulh64___boxed(lean_object* v_a_69_, lean_object* v_b_70_){
_start:
{
uint64_t v_a_boxed_71_; uint64_t v_b_boxed_72_; uint64_t v_res_73_; lean_object* v_r_74_; 
v_a_boxed_71_ = lean_unbox_uint64(v_a_69_);
lean_dec_ref(v_a_69_);
v_b_boxed_72_ = lean_unbox_uint64(v_b_70_);
lean_dec_ref(v_b_70_);
v_res_73_ = l_rtMulh64(v_a_boxed_71_, v_b_boxed_72_);
v_r_74_ = lean_box_uint64(v_res_73_);
return v_r_74_;
}
}
LEAN_EXPORT uint64_t l_rtAshr64(uint64_t v_a_75_, uint64_t v_b_76_){
_start:
{
uint64_t v___x_77_; uint64_t v_sh_78_; uint64_t v___x_79_; uint64_t v___x_80_; uint64_t v_sgn_81_; uint64_t v___x_82_; uint64_t v___x_83_; uint64_t v___x_84_; uint64_t v___x_85_; uint64_t v___x_86_; uint64_t v___x_87_; 
v___x_77_ = 63ULL;
v_sh_78_ = lean_uint64_land(v_b_76_, v___x_77_);
v___x_79_ = 0ULL;
v___x_80_ = lean_uint64_shift_right(v_a_75_, v___x_77_);
v_sgn_81_ = lean_uint64_sub(v___x_79_, v___x_80_);
v___x_82_ = lean_uint64_shift_right(v_a_75_, v_sh_78_);
v___x_83_ = lean_uint64_sub(v___x_77_, v_sh_78_);
v___x_84_ = lean_uint64_shift_left(v_sgn_81_, v___x_83_);
v___x_85_ = 1ULL;
v___x_86_ = lean_uint64_shift_left(v___x_84_, v___x_85_);
v___x_87_ = lean_uint64_lor(v___x_82_, v___x_86_);
return v___x_87_;
}
}
LEAN_EXPORT lean_object* l_rtAshr64___boxed(lean_object* v_a_88_, lean_object* v_b_89_){
_start:
{
uint64_t v_a_boxed_90_; uint64_t v_b_boxed_91_; uint64_t v_res_92_; lean_object* v_r_93_; 
v_a_boxed_90_ = lean_unbox_uint64(v_a_88_);
lean_dec_ref(v_a_88_);
v_b_boxed_91_ = lean_unbox_uint64(v_b_89_);
lean_dec_ref(v_b_89_);
v_res_92_ = l_rtAshr64(v_a_boxed_90_, v_b_boxed_91_);
v_r_93_ = lean_box_uint64(v_res_92_);
return v_r_93_;
}
}
static lean_object* _init_l_RoundTripX64_naive__bitvec__O3__p1_feAddBvO3P1___closed__0(void){
_start:
{
lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; 
v___x_94_ = lean_unsigned_to_nat(63u);
v___x_95_ = lean_unsigned_to_nat(64u);
v___x_96_ = l_BitVec_ofNat(v___x_95_, v___x_94_);
return v___x_96_;
}
}
static lean_object* _init_l_RoundTripX64_naive__bitvec__O3__p1_feAddBvO3P1___closed__1(void){
_start:
{
lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v___x_99_; 
v___x_97_ = lean_cstr_to_nat("4294968273");
v___x_98_ = lean_unsigned_to_nat(64u);
v___x_99_ = l_BitVec_ofNat(v___x_98_, v___x_97_);
return v___x_99_;
}
}
static lean_object* _init_l_RoundTripX64_naive__bitvec__O3__p1_feAddBvO3P1___closed__2(void){
_start:
{
lean_object* v___x_100_; 
v___x_100_ = lean_cstr_to_nat("18446744069414583342");
return v___x_100_;
}
}
static lean_object* _init_l_RoundTripX64_naive__bitvec__O3__p1_feAddBvO3P1___closed__3(void){
_start:
{
lean_object* v___x_101_; lean_object* v___x_102_; lean_object* v___x_103_; 
v___x_101_ = lean_obj_once(&l_RoundTripX64_naive__bitvec__O3__p1_feAddBvO3P1___closed__2, &l_RoundTripX64_naive__bitvec__O3__p1_feAddBvO3P1___closed__2_once, _init_l_RoundTripX64_naive__bitvec__O3__p1_feAddBvO3P1___closed__2);
v___x_102_ = lean_unsigned_to_nat(64u);
v___x_103_ = l_BitVec_ofNat(v___x_102_, v___x_101_);
return v___x_103_;
}
}
static lean_object* _init_l_RoundTripX64_naive__bitvec__O3__p1_feAddBvO3P1___closed__4(void){
_start:
{
lean_object* v___x_104_; lean_object* v___x_105_; lean_object* v___x_106_; 
v___x_104_ = lean_unsigned_to_nat(1u);
v___x_105_ = lean_unsigned_to_nat(64u);
v___x_106_ = l_BitVec_ofNat(v___x_105_, v___x_104_);
return v___x_106_;
}
}
static lean_object* _init_l_RoundTripX64_naive__bitvec__O3__p1_feAddBvO3P1___closed__5(void){
_start:
{
lean_object* v___x_107_; lean_object* v___x_108_; lean_object* v___x_109_; 
v___x_107_ = lean_unsigned_to_nat(0u);
v___x_108_ = lean_unsigned_to_nat(64u);
v___x_109_ = l_BitVec_ofNat(v___x_108_, v___x_107_);
return v___x_109_;
}
}
LEAN_EXPORT lean_object* l_RoundTripX64_naive__bitvec__O3__p1_feAddBvO3P1(lean_object* v_a_110_, lean_object* v_b_111_){
_start:
{
uint64_t v_a0_112_; uint64_t v_a1_113_; uint64_t v_a2_114_; uint64_t v_a3_115_; uint64_t v_a0_116_; uint64_t v_a1_117_; uint64_t v_a2_118_; uint64_t v_a3_119_; lean_object* v___x_121_; uint8_t v_isShared_122_; uint8_t v_isSharedCheck_220_; 
v_a0_112_ = lean_ctor_get_uint64(v_a_110_, 0);
v_a1_113_ = lean_ctor_get_uint64(v_a_110_, 8);
v_a2_114_ = lean_ctor_get_uint64(v_a_110_, 16);
v_a3_115_ = lean_ctor_get_uint64(v_a_110_, 24);
v_a0_116_ = lean_ctor_get_uint64(v_b_111_, 0);
v_a1_117_ = lean_ctor_get_uint64(v_b_111_, 8);
v_a2_118_ = lean_ctor_get_uint64(v_b_111_, 16);
v_a3_119_ = lean_ctor_get_uint64(v_b_111_, 24);
v_isSharedCheck_220_ = !lean_is_exclusive(v_b_111_);
if (v_isSharedCheck_220_ == 0)
{
v___x_121_ = v_b_111_;
v_isShared_122_ = v_isSharedCheck_220_;
goto v_resetjp_120_;
}
else
{
lean_dec(v_b_111_);
v___x_121_ = lean_box(0);
v_isShared_122_ = v_isSharedCheck_220_;
goto v_resetjp_120_;
}
v_resetjp_120_:
{
lean_object* v_v0_123_; lean_object* v_v1_124_; lean_object* v_v2_125_; lean_object* v_v3_126_; lean_object* v_v4_127_; lean_object* v_v5_128_; lean_object* v_v6_129_; lean_object* v_v7_130_; lean_object* v___x_131_; lean_object* v_v8_132_; lean_object* v_v9_133_; lean_object* v_v10_134_; lean_object* v_v11_135_; lean_object* v_v12_136_; lean_object* v_v13_137_; lean_object* v_v14_138_; lean_object* v___x_139_; lean_object* v_v15_140_; lean_object* v_v16_141_; lean_object* v_v17_142_; lean_object* v_v18_143_; lean_object* v_v19_144_; lean_object* v_v20_145_; lean_object* v_v21_146_; lean_object* v_v22_147_; lean_object* v_v23_148_; lean_object* v_v24_149_; lean_object* v_v25_150_; lean_object* v_v26_151_; lean_object* v_v27_152_; lean_object* v_v28_153_; lean_object* v_v29_154_; lean_object* v_v30_155_; lean_object* v_v31_156_; lean_object* v_v32_157_; lean_object* v_v33_158_; lean_object* v_v34_159_; lean_object* v_v35_160_; lean_object* v_v36_161_; lean_object* v_v37_162_; lean_object* v_v38_163_; lean_object* v___x_164_; lean_object* v_v39_165_; lean_object* v_v40_166_; lean_object* v_v41_167_; lean_object* v_v42_168_; lean_object* v_v43_169_; lean_object* v_v44_170_; lean_object* v_v45_171_; lean_object* v_v46_172_; lean_object* v_v47_173_; lean_object* v_v48_174_; lean_object* v_v49_175_; lean_object* v_v50_176_; lean_object* v_v51_177_; lean_object* v_v52_178_; lean_object* v___x_179_; lean_object* v_v53_180_; lean_object* v_v54_181_; lean_object* v_v55_182_; lean_object* v_v56_183_; lean_object* v_v57_184_; lean_object* v_v58_185_; lean_object* v_v59_186_; lean_object* v_v60_187_; lean_object* v_v61_188_; lean_object* v_v62_189_; lean_object* v_v63_190_; lean_object* v_v64_191_; lean_object* v_v65_192_; lean_object* v_v66_193_; lean_object* v_v67_194_; lean_object* v_v68_195_; lean_object* v___x_196_; lean_object* v_v69_197_; lean_object* v_v70_198_; lean_object* v_v71_199_; lean_object* v___x_200_; lean_object* v_v72_201_; lean_object* v_v73_202_; lean_object* v_v74_203_; lean_object* v_v75_204_; lean_object* v_v76_205_; lean_object* v_v77_206_; lean_object* v_v78_207_; lean_object* v_v79_208_; lean_object* v_v80_209_; lean_object* v_v81_210_; lean_object* v_v82_211_; lean_object* v_v83_212_; uint64_t v___x_213_; uint64_t v___x_214_; uint64_t v___x_215_; uint64_t v___x_216_; lean_object* v___x_218_; 
v_v0_123_ = lean_uint64_to_nat(v_a0_112_);
v_v1_124_ = lean_uint64_to_nat(v_a1_113_);
v_v2_125_ = lean_uint64_to_nat(v_a2_114_);
v_v3_126_ = lean_uint64_to_nat(v_a3_115_);
v_v4_127_ = lean_uint64_to_nat(v_a0_116_);
v_v5_128_ = lean_uint64_to_nat(v_a1_117_);
v_v6_129_ = lean_uint64_to_nat(v_a2_118_);
v_v7_130_ = lean_uint64_to_nat(v_a3_119_);
v___x_131_ = lean_unsigned_to_nat(64u);
v_v8_132_ = lean_nat_lor(v_v5_128_, v_v1_124_);
v_v9_133_ = lean_nat_lor(v_v4_127_, v_v0_123_);
v_v10_134_ = l_BitVec_add(v___x_131_, v_v4_127_, v_v0_123_);
v_v11_135_ = l_BitVec_not(v___x_131_, v_v10_134_);
v_v12_136_ = lean_nat_land(v_v11_135_, v_v9_133_);
lean_dec(v_v9_133_);
lean_dec(v_v11_135_);
v_v13_137_ = lean_nat_land(v_v4_127_, v_v0_123_);
lean_dec(v_v0_123_);
lean_dec(v_v4_127_);
v_v14_138_ = lean_nat_lor(v_v13_137_, v_v12_136_);
lean_dec(v_v12_136_);
lean_dec(v_v13_137_);
v___x_139_ = lean_obj_once(&l_RoundTripX64_naive__bitvec__O3__p1_feAddBvO3P1___closed__0, &l_RoundTripX64_naive__bitvec__O3__p1_feAddBvO3P1___closed__0_once, _init_l_RoundTripX64_naive__bitvec__O3__p1_feAddBvO3P1___closed__0);
v_v15_140_ = lean_nat_shiftr(v_v14_138_, v___x_139_);
lean_dec(v_v14_138_);
v_v16_141_ = l_BitVec_add(v___x_131_, v_v15_140_, v_v5_128_);
lean_dec(v_v15_140_);
v_v17_142_ = l_BitVec_add(v___x_131_, v_v16_141_, v_v1_124_);
lean_dec(v_v16_141_);
v_v18_143_ = l_BitVec_not(v___x_131_, v_v17_142_);
v_v19_144_ = lean_nat_land(v_v18_143_, v_v8_132_);
lean_dec(v_v8_132_);
lean_dec(v_v18_143_);
v_v20_145_ = lean_nat_land(v_v5_128_, v_v1_124_);
lean_dec(v_v1_124_);
lean_dec(v_v5_128_);
v_v21_146_ = lean_nat_lor(v_v20_145_, v_v19_144_);
lean_dec(v_v19_144_);
lean_dec(v_v20_145_);
v_v22_147_ = lean_nat_shiftr(v_v21_146_, v___x_139_);
lean_dec(v_v21_146_);
v_v23_148_ = l_BitVec_add(v___x_131_, v_v22_147_, v_v6_129_);
lean_dec(v_v22_147_);
v_v24_149_ = l_BitVec_add(v___x_131_, v_v23_148_, v_v2_125_);
lean_dec(v_v23_148_);
v_v25_150_ = lean_nat_lor(v_v7_130_, v_v3_126_);
v_v26_151_ = lean_nat_lor(v_v6_129_, v_v2_125_);
v_v27_152_ = l_BitVec_not(v___x_131_, v_v24_149_);
v_v28_153_ = lean_nat_land(v_v27_152_, v_v26_151_);
lean_dec(v_v26_151_);
lean_dec(v_v27_152_);
v_v29_154_ = lean_nat_land(v_v6_129_, v_v2_125_);
lean_dec(v_v2_125_);
lean_dec(v_v6_129_);
v_v30_155_ = lean_nat_lor(v_v29_154_, v_v28_153_);
lean_dec(v_v28_153_);
lean_dec(v_v29_154_);
v_v31_156_ = lean_nat_shiftr(v_v30_155_, v___x_139_);
lean_dec(v_v30_155_);
v_v32_157_ = l_BitVec_add(v___x_131_, v_v31_156_, v_v7_130_);
lean_dec(v_v31_156_);
v_v33_158_ = l_BitVec_add(v___x_131_, v_v32_157_, v_v3_126_);
lean_dec(v_v32_157_);
v_v34_159_ = l_BitVec_not(v___x_131_, v_v33_158_);
v_v35_160_ = lean_nat_land(v_v34_159_, v_v25_150_);
lean_dec(v_v25_150_);
lean_dec(v_v34_159_);
v_v36_161_ = lean_nat_land(v_v7_130_, v_v3_126_);
lean_dec(v_v3_126_);
lean_dec(v_v7_130_);
v_v37_162_ = lean_nat_lor(v_v36_161_, v_v35_160_);
lean_dec(v_v35_160_);
lean_dec(v_v36_161_);
v_v38_163_ = l_BitVec_sshiftRight(v___x_131_, v_v37_162_, v___x_139_);
v___x_164_ = lean_obj_once(&l_RoundTripX64_naive__bitvec__O3__p1_feAddBvO3P1___closed__1, &l_RoundTripX64_naive__bitvec__O3__p1_feAddBvO3P1___closed__1_once, _init_l_RoundTripX64_naive__bitvec__O3__p1_feAddBvO3P1___closed__1);
v_v39_165_ = lean_nat_land(v_v38_163_, v___x_164_);
lean_dec(v_v38_163_);
v_v40_166_ = l_BitVec_add(v___x_131_, v_v39_165_, v_v10_134_);
lean_dec(v_v39_165_);
v_v41_167_ = l_BitVec_not(v___x_131_, v_v40_166_);
v_v42_168_ = lean_nat_land(v_v41_167_, v_v10_134_);
lean_dec(v_v10_134_);
lean_dec(v_v41_167_);
v_v43_169_ = lean_nat_shiftr(v_v42_168_, v___x_139_);
lean_dec(v_v42_168_);
v_v44_170_ = l_BitVec_add(v___x_131_, v_v43_169_, v_v17_142_);
lean_dec(v_v43_169_);
v_v45_171_ = l_BitVec_not(v___x_131_, v_v44_170_);
v_v46_172_ = lean_nat_land(v_v45_171_, v_v17_142_);
lean_dec(v_v17_142_);
lean_dec(v_v45_171_);
v_v47_173_ = lean_nat_shiftr(v_v46_172_, v___x_139_);
lean_dec(v_v46_172_);
v_v48_174_ = l_BitVec_add(v___x_131_, v_v47_173_, v_v24_149_);
lean_dec(v_v47_173_);
v_v49_175_ = l_BitVec_not(v___x_131_, v_v48_174_);
v_v50_176_ = lean_nat_land(v_v49_175_, v_v24_149_);
lean_dec(v_v24_149_);
lean_dec(v_v49_175_);
v_v51_177_ = lean_nat_shiftr(v_v50_176_, v___x_139_);
lean_dec(v_v50_176_);
v_v52_178_ = l_BitVec_add(v___x_131_, v_v51_177_, v_v33_158_);
lean_dec(v_v33_158_);
lean_dec(v_v51_177_);
v___x_179_ = lean_obj_once(&l_RoundTripX64_naive__bitvec__O3__p1_feAddBvO3P1___closed__3, &l_RoundTripX64_naive__bitvec__O3__p1_feAddBvO3P1___closed__3_once, _init_l_RoundTripX64_naive__bitvec__O3__p1_feAddBvO3P1___closed__3);
v_v53_180_ = l_BitVec_sub(v___x_131_, v___x_179_, v_v40_166_);
v_v54_181_ = lean_nat_land(v_v53_180_, v_v40_166_);
lean_dec(v_v53_180_);
v_v55_182_ = lean_nat_shiftr(v_v54_181_, v___x_139_);
lean_dec(v_v54_181_);
v_v56_183_ = l_BitVec_add(v___x_131_, v_v55_182_, v_v44_170_);
lean_dec(v_v55_182_);
v_v57_184_ = l_BitVec_not(v___x_131_, v_v56_183_);
v_v58_185_ = lean_nat_land(v_v57_184_, v_v44_170_);
lean_dec(v_v57_184_);
v_v59_186_ = lean_nat_shiftr(v_v58_185_, v___x_139_);
lean_dec(v_v58_185_);
v_v60_187_ = l_BitVec_add(v___x_131_, v_v59_186_, v_v48_174_);
lean_dec(v_v59_186_);
v_v61_188_ = l_BitVec_not(v___x_131_, v_v60_187_);
v_v62_189_ = lean_nat_land(v_v61_188_, v_v48_174_);
lean_dec(v_v61_188_);
v_v63_190_ = lean_nat_shiftr(v_v62_189_, v___x_139_);
lean_dec(v_v62_189_);
v_v64_191_ = l_BitVec_add(v___x_131_, v_v63_190_, v_v52_178_);
lean_dec(v_v63_190_);
v_v65_192_ = l_BitVec_not(v___x_131_, v_v64_191_);
v_v66_193_ = l_BitVec_add(v___x_131_, v___x_164_, v_v40_166_);
v_v67_194_ = lean_nat_land(v_v52_178_, v_v65_192_);
lean_dec(v_v65_192_);
v_v68_195_ = lean_nat_shiftr(v_v67_194_, v___x_139_);
lean_dec(v_v67_194_);
v___x_196_ = lean_obj_once(&l_RoundTripX64_naive__bitvec__O3__p1_feAddBvO3P1___closed__4, &l_RoundTripX64_naive__bitvec__O3__p1_feAddBvO3P1___closed__4_once, _init_l_RoundTripX64_naive__bitvec__O3__p1_feAddBvO3P1___closed__4);
v_v69_197_ = lean_nat_land(v_v68_195_, v___x_196_);
lean_dec(v_v68_195_);
v_v70_198_ = lean_nat_lxor(v_v52_178_, v_v64_191_);
lean_dec(v_v52_178_);
v_v71_199_ = lean_nat_lxor(v_v69_197_, v___x_196_);
lean_dec(v_v69_197_);
v___x_200_ = lean_obj_once(&l_RoundTripX64_naive__bitvec__O3__p1_feAddBvO3P1___closed__5, &l_RoundTripX64_naive__bitvec__O3__p1_feAddBvO3P1___closed__5_once, _init_l_RoundTripX64_naive__bitvec__O3__p1_feAddBvO3P1___closed__5);
v_v72_201_ = l_BitVec_sub(v___x_131_, v___x_200_, v_v71_199_);
lean_dec(v_v71_199_);
v_v73_202_ = lean_nat_land(v_v70_198_, v_v72_201_);
lean_dec(v_v70_198_);
v_v74_203_ = lean_nat_lxor(v_v64_191_, v_v73_202_);
lean_dec(v_v73_202_);
lean_dec(v_v64_191_);
v_v75_204_ = lean_nat_lxor(v_v48_174_, v_v60_187_);
lean_dec(v_v48_174_);
v_v76_205_ = lean_nat_land(v_v75_204_, v_v72_201_);
lean_dec(v_v75_204_);
v_v77_206_ = lean_nat_lxor(v_v60_187_, v_v76_205_);
lean_dec(v_v76_205_);
lean_dec(v_v60_187_);
v_v78_207_ = lean_nat_lxor(v_v44_170_, v_v56_183_);
lean_dec(v_v44_170_);
v_v79_208_ = lean_nat_land(v_v78_207_, v_v72_201_);
lean_dec(v_v78_207_);
v_v80_209_ = lean_nat_lxor(v_v56_183_, v_v79_208_);
lean_dec(v_v79_208_);
lean_dec(v_v56_183_);
v_v81_210_ = lean_nat_lxor(v_v40_166_, v_v66_193_);
lean_dec(v_v40_166_);
v_v82_211_ = lean_nat_land(v_v81_210_, v_v72_201_);
lean_dec(v_v72_201_);
lean_dec(v_v81_210_);
v_v83_212_ = lean_nat_lxor(v_v66_193_, v_v82_211_);
lean_dec(v_v82_211_);
lean_dec(v_v66_193_);
v___x_213_ = lean_uint64_of_nat_mk(v_v83_212_);
v___x_214_ = lean_uint64_of_nat_mk(v_v80_209_);
v___x_215_ = lean_uint64_of_nat_mk(v_v77_206_);
v___x_216_ = lean_uint64_of_nat_mk(v_v74_203_);
if (v_isShared_122_ == 0)
{
v___x_218_ = v___x_121_;
goto v_reusejp_217_;
}
else
{
lean_object* v_reuseFailAlloc_219_; 
v_reuseFailAlloc_219_ = lean_alloc_ctor(0, 0, 32);
v___x_218_ = v_reuseFailAlloc_219_;
goto v_reusejp_217_;
}
v_reusejp_217_:
{
lean_ctor_set_uint64(v___x_218_, 0, v___x_213_);
lean_ctor_set_uint64(v___x_218_, 8, v___x_214_);
lean_ctor_set_uint64(v___x_218_, 16, v___x_215_);
lean_ctor_set_uint64(v___x_218_, 24, v___x_216_);
return v___x_218_;
}
}
}
}
LEAN_EXPORT lean_object* l_RoundTripX64_naive__bitvec__O3__p1_feAddBvO3P1___boxed(lean_object* v_a_221_, lean_object* v_b_222_){
_start:
{
lean_object* v_res_223_; 
v_res_223_ = l_RoundTripX64_naive__bitvec__O3__p1_feAddBvO3P1(v_a_221_, v_b_222_);
lean_dec_ref(v_a_221_);
return v_res_223_;
}
}
LEAN_EXPORT lean_object* l_RoundTripX64_naive__bitvec__O3__p1_feChooseBvO3P1(uint64_t v_m_224_, lean_object* v_a_225_, lean_object* v_b_226_){
_start:
{
uint64_t v_a0_227_; uint64_t v_a1_228_; uint64_t v_a2_229_; uint64_t v_a3_230_; uint64_t v_a0_231_; uint64_t v_a1_232_; uint64_t v_a2_233_; uint64_t v_a3_234_; lean_object* v___x_236_; uint8_t v_isShared_237_; uint8_t v_isSharedCheck_268_; 
v_a0_227_ = lean_ctor_get_uint64(v_a_225_, 0);
v_a1_228_ = lean_ctor_get_uint64(v_a_225_, 8);
v_a2_229_ = lean_ctor_get_uint64(v_a_225_, 16);
v_a3_230_ = lean_ctor_get_uint64(v_a_225_, 24);
v_a0_231_ = lean_ctor_get_uint64(v_b_226_, 0);
v_a1_232_ = lean_ctor_get_uint64(v_b_226_, 8);
v_a2_233_ = lean_ctor_get_uint64(v_b_226_, 16);
v_a3_234_ = lean_ctor_get_uint64(v_b_226_, 24);
v_isSharedCheck_268_ = !lean_is_exclusive(v_b_226_);
if (v_isSharedCheck_268_ == 0)
{
v___x_236_ = v_b_226_;
v_isShared_237_ = v_isSharedCheck_268_;
goto v_resetjp_235_;
}
else
{
lean_dec(v_b_226_);
v___x_236_ = lean_box(0);
v_isShared_237_ = v_isSharedCheck_268_;
goto v_resetjp_235_;
}
v_resetjp_235_:
{
lean_object* v_v0_238_; lean_object* v_v1_239_; lean_object* v_v2_240_; lean_object* v_v3_241_; lean_object* v_v4_242_; lean_object* v_v5_243_; lean_object* v_v6_244_; lean_object* v_v7_245_; lean_object* v_v8_246_; lean_object* v___x_247_; lean_object* v_v9_248_; lean_object* v_v10_249_; lean_object* v_v11_250_; lean_object* v_v12_251_; lean_object* v_v13_252_; lean_object* v_v14_253_; lean_object* v_v15_254_; lean_object* v_v16_255_; lean_object* v_v17_256_; lean_object* v_v18_257_; lean_object* v_v19_258_; lean_object* v_v20_259_; lean_object* v_v21_260_; uint64_t v___x_261_; uint64_t v___x_262_; uint64_t v___x_263_; uint64_t v___x_264_; lean_object* v___x_266_; 
v_v0_238_ = lean_uint64_to_nat(v_m_224_);
v_v1_239_ = lean_uint64_to_nat(v_a0_227_);
v_v2_240_ = lean_uint64_to_nat(v_a1_228_);
v_v3_241_ = lean_uint64_to_nat(v_a2_229_);
v_v4_242_ = lean_uint64_to_nat(v_a3_230_);
v_v5_243_ = lean_uint64_to_nat(v_a0_231_);
v_v6_244_ = lean_uint64_to_nat(v_a1_232_);
v_v7_245_ = lean_uint64_to_nat(v_a2_233_);
v_v8_246_ = lean_uint64_to_nat(v_a3_234_);
v___x_247_ = lean_unsigned_to_nat(64u);
v_v9_248_ = l_BitVec_not(v___x_247_, v_v0_238_);
v_v10_249_ = lean_nat_land(v_v8_246_, v_v9_248_);
lean_dec(v_v8_246_);
v_v11_250_ = lean_nat_land(v_v4_242_, v_v0_238_);
lean_dec(v_v4_242_);
v_v12_251_ = lean_nat_lor(v_v11_250_, v_v10_249_);
lean_dec(v_v10_249_);
lean_dec(v_v11_250_);
v_v13_252_ = lean_nat_land(v_v7_245_, v_v9_248_);
lean_dec(v_v7_245_);
v_v14_253_ = lean_nat_land(v_v3_241_, v_v0_238_);
lean_dec(v_v3_241_);
v_v15_254_ = lean_nat_lor(v_v14_253_, v_v13_252_);
lean_dec(v_v13_252_);
lean_dec(v_v14_253_);
v_v16_255_ = lean_nat_land(v_v6_244_, v_v9_248_);
lean_dec(v_v6_244_);
v_v17_256_ = lean_nat_land(v_v2_240_, v_v0_238_);
lean_dec(v_v2_240_);
v_v18_257_ = lean_nat_lor(v_v17_256_, v_v16_255_);
lean_dec(v_v16_255_);
lean_dec(v_v17_256_);
v_v19_258_ = lean_nat_land(v_v5_243_, v_v9_248_);
lean_dec(v_v9_248_);
lean_dec(v_v5_243_);
v_v20_259_ = lean_nat_land(v_v1_239_, v_v0_238_);
lean_dec(v_v0_238_);
lean_dec(v_v1_239_);
v_v21_260_ = lean_nat_lor(v_v20_259_, v_v19_258_);
lean_dec(v_v19_258_);
lean_dec(v_v20_259_);
v___x_261_ = lean_uint64_of_nat_mk(v_v21_260_);
v___x_262_ = lean_uint64_of_nat_mk(v_v18_257_);
v___x_263_ = lean_uint64_of_nat_mk(v_v15_254_);
v___x_264_ = lean_uint64_of_nat_mk(v_v12_251_);
if (v_isShared_237_ == 0)
{
v___x_266_ = v___x_236_;
goto v_reusejp_265_;
}
else
{
lean_object* v_reuseFailAlloc_267_; 
v_reuseFailAlloc_267_ = lean_alloc_ctor(0, 0, 32);
v___x_266_ = v_reuseFailAlloc_267_;
goto v_reusejp_265_;
}
v_reusejp_265_:
{
lean_ctor_set_uint64(v___x_266_, 0, v___x_261_);
lean_ctor_set_uint64(v___x_266_, 8, v___x_262_);
lean_ctor_set_uint64(v___x_266_, 16, v___x_263_);
lean_ctor_set_uint64(v___x_266_, 24, v___x_264_);
return v___x_266_;
}
}
}
}
LEAN_EXPORT lean_object* l_RoundTripX64_naive__bitvec__O3__p1_feChooseBvO3P1___boxed(lean_object* v_m_269_, lean_object* v_a_270_, lean_object* v_b_271_){
_start:
{
uint64_t v_m_boxed_272_; lean_object* v_res_273_; 
v_m_boxed_272_ = lean_unbox_uint64(v_m_269_);
lean_dec_ref(v_m_269_);
v_res_273_ = l_RoundTripX64_naive__bitvec__O3__p1_feChooseBvO3P1(v_m_boxed_272_, v_a_270_, v_b_271_);
lean_dec_ref(v_a_270_);
return v_res_273_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_siloasm_SecpCt_Field(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Gen__naive__bitvec__O3__p1(uint8_t builtin) {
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
