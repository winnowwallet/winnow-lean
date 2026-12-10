// Lean compiler output
// Module: Gen_mask_u64_O3_p3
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
uint64_t lean_uint64_lor(uint64_t, uint64_t);
uint64_t lean_uint64_add(uint64_t, uint64_t);
uint64_t lean_uint64_complement(uint64_t);
uint64_t lean_uint64_land(uint64_t, uint64_t);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_sub(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
uint64_t lean_uint64_shift_left(uint64_t, uint64_t);
uint64_t lean_uint64_mul(uint64_t, uint64_t);
uint8_t lean_uint64_dec_eq(uint64_t, uint64_t);
LEAN_EXPORT uint64_t l_rtUlt64(uint64_t, uint64_t);
LEAN_EXPORT lean_object* l_rtUlt64___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_rtSlt64(uint64_t, uint64_t);
LEAN_EXPORT lean_object* l_rtSlt64___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_rtMulh64(uint64_t, uint64_t);
LEAN_EXPORT lean_object* l_rtMulh64___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_rtAshr64(uint64_t, uint64_t);
LEAN_EXPORT lean_object* l_rtAshr64___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O3__p3_feAddMaskO3P3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O3__p3_feAddMaskO3P3___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O3__p3_feSubMaskO3P3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O3__p3_feSubMaskO3P3___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O3__p3_feChooseMaskO3P3(uint64_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O3__p3_feChooseMaskO3P3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_RoundTripX64_mask__u64__O3__p3_feSameMaskO3P3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O3__p3_feSameMaskO3P3___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O3__p3_feMulMaskO3P3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O3__p3_feMulMaskO3P3___boxed(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O3__p3_feAddMaskO3P3(lean_object* v_a_94_, lean_object* v_b_95_){
_start:
{
uint64_t v_a0_96_; uint64_t v_a1_97_; uint64_t v_a2_98_; uint64_t v_a3_99_; uint64_t v_a0_100_; uint64_t v_a1_101_; uint64_t v_a2_102_; uint64_t v_a3_103_; lean_object* v___x_105_; uint8_t v_isShared_106_; uint8_t v_isSharedCheck_189_; 
v_a0_96_ = lean_ctor_get_uint64(v_a_94_, 0);
v_a1_97_ = lean_ctor_get_uint64(v_a_94_, 8);
v_a2_98_ = lean_ctor_get_uint64(v_a_94_, 16);
v_a3_99_ = lean_ctor_get_uint64(v_a_94_, 24);
v_a0_100_ = lean_ctor_get_uint64(v_b_95_, 0);
v_a1_101_ = lean_ctor_get_uint64(v_b_95_, 8);
v_a2_102_ = lean_ctor_get_uint64(v_b_95_, 16);
v_a3_103_ = lean_ctor_get_uint64(v_b_95_, 24);
v_isSharedCheck_189_ = !lean_is_exclusive(v_b_95_);
if (v_isSharedCheck_189_ == 0)
{
v___x_105_ = v_b_95_;
v_isShared_106_ = v_isSharedCheck_189_;
goto v_resetjp_104_;
}
else
{
lean_dec(v_b_95_);
v___x_105_ = lean_box(0);
v_isShared_106_ = v_isSharedCheck_189_;
goto v_resetjp_104_;
}
v_resetjp_104_:
{
uint64_t v_v8_107_; uint64_t v_v9_108_; uint64_t v_v10_109_; uint64_t v_v11_110_; uint64_t v_v12_111_; uint64_t v_v13_112_; uint64_t v_v14_113_; uint64_t v_v15_114_; uint64_t v___x_115_; uint64_t v_v16_116_; uint64_t v_v17_117_; uint64_t v_v18_118_; uint64_t v_v19_119_; uint64_t v_v20_120_; uint64_t v_v21_121_; uint64_t v_v22_122_; uint64_t v_v23_123_; uint64_t v_v24_124_; uint64_t v_v25_125_; uint64_t v_v26_126_; uint64_t v_v27_127_; uint64_t v_v28_128_; uint64_t v_v29_129_; uint64_t v_v30_130_; uint64_t v_v31_131_; uint64_t v_v32_132_; uint64_t v_v33_133_; uint64_t v_v34_134_; uint64_t v_v35_135_; uint64_t v_v36_136_; uint64_t v_v37_137_; uint64_t v___x_138_; uint64_t v___x_139_; uint64_t v_v38_140_; uint64_t v___x_141_; uint64_t v_v39_142_; uint64_t v_v40_143_; uint64_t v_v41_144_; uint64_t v_v42_145_; uint64_t v_v43_146_; uint64_t v_v44_147_; uint64_t v_v45_148_; uint64_t v_v46_149_; uint64_t v_v47_150_; uint64_t v_v48_151_; uint64_t v_v49_152_; uint64_t v_v50_153_; uint64_t v_v51_154_; uint64_t v_v52_155_; uint64_t v___x_156_; uint64_t v_v53_157_; uint64_t v_v54_158_; uint64_t v_v55_159_; uint64_t v_v56_160_; uint64_t v_v57_161_; uint64_t v_v58_162_; uint64_t v_v59_163_; uint64_t v_v60_164_; uint64_t v_v61_165_; uint64_t v_v62_166_; uint64_t v_v63_167_; uint64_t v_v64_168_; uint64_t v_v65_169_; uint64_t v_v66_170_; uint64_t v_v67_171_; uint64_t v___x_172_; uint64_t v_v68_173_; uint64_t v_v69_174_; uint64_t v_v70_175_; uint64_t v_v71_176_; uint64_t v_v72_177_; uint64_t v_v73_178_; uint64_t v_v74_179_; uint64_t v_v75_180_; uint64_t v_v76_181_; uint64_t v_v77_182_; uint64_t v_v78_183_; uint64_t v_v79_184_; uint64_t v_v80_185_; lean_object* v___x_187_; 
v_v8_107_ = lean_uint64_lor(v_a2_102_, v_a2_98_);
v_v9_108_ = lean_uint64_lor(v_a1_101_, v_a1_97_);
v_v10_109_ = lean_uint64_lor(v_a0_100_, v_a0_96_);
v_v11_110_ = lean_uint64_add(v_a0_100_, v_a0_96_);
v_v12_111_ = lean_uint64_complement(v_v11_110_);
v_v13_112_ = lean_uint64_land(v_v12_111_, v_v10_109_);
v_v14_113_ = lean_uint64_land(v_a0_100_, v_a0_96_);
v_v15_114_ = lean_uint64_lor(v_v14_113_, v_v13_112_);
v___x_115_ = 63ULL;
v_v16_116_ = lean_uint64_shift_right(v_v15_114_, v___x_115_);
v_v17_117_ = lean_uint64_add(v_v16_116_, v_a1_101_);
v_v18_118_ = lean_uint64_add(v_v17_117_, v_a1_97_);
v_v19_119_ = lean_uint64_complement(v_v18_118_);
v_v20_120_ = lean_uint64_land(v_v19_119_, v_v9_108_);
v_v21_121_ = lean_uint64_land(v_a1_101_, v_a1_97_);
v_v22_122_ = lean_uint64_lor(v_v21_121_, v_v20_120_);
v_v23_123_ = lean_uint64_shift_right(v_v22_122_, v___x_115_);
v_v24_124_ = lean_uint64_add(v_v23_123_, v_a2_102_);
v_v25_125_ = lean_uint64_add(v_v24_124_, v_a2_98_);
v_v26_126_ = lean_uint64_complement(v_v25_125_);
v_v27_127_ = lean_uint64_land(v_v26_126_, v_v8_107_);
v_v28_128_ = lean_uint64_land(v_a2_102_, v_a2_98_);
v_v29_129_ = lean_uint64_lor(v_v28_128_, v_v27_127_);
v_v30_130_ = lean_uint64_shift_right(v_v29_129_, v___x_115_);
v_v31_131_ = lean_uint64_add(v_v30_130_, v_a3_103_);
v_v32_132_ = lean_uint64_add(v_v31_131_, v_a3_99_);
v_v33_133_ = lean_uint64_lor(v_a3_103_, v_a3_99_);
v_v34_134_ = lean_uint64_complement(v_v32_132_);
v_v35_135_ = lean_uint64_land(v_v34_134_, v_v33_133_);
v_v36_136_ = lean_uint64_land(v_a3_103_, v_a3_99_);
v_v37_137_ = lean_uint64_lor(v_v36_136_, v_v35_135_);
v___x_138_ = 0ULL;
v___x_139_ = lean_uint64_shift_right(v_v37_137_, v___x_115_);
v_v38_140_ = lean_uint64_sub(v___x_138_, v___x_139_);
v___x_141_ = 4294968273ULL;
v_v39_142_ = lean_uint64_land(v_v38_140_, v___x_141_);
v_v40_143_ = lean_uint64_add(v_v39_142_, v_v11_110_);
v_v41_144_ = lean_uint64_complement(v_v40_143_);
v_v42_145_ = lean_uint64_land(v_v41_144_, v_v11_110_);
v_v43_146_ = lean_uint64_shift_right(v_v42_145_, v___x_115_);
v_v44_147_ = lean_uint64_add(v_v43_146_, v_v18_118_);
v_v45_148_ = lean_uint64_complement(v_v44_147_);
v_v46_149_ = lean_uint64_land(v_v45_148_, v_v18_118_);
v_v47_150_ = lean_uint64_shift_right(v_v46_149_, v___x_115_);
v_v48_151_ = lean_uint64_add(v_v47_150_, v_v25_125_);
v_v49_152_ = lean_uint64_complement(v_v48_151_);
v_v50_153_ = lean_uint64_land(v_v49_152_, v_v25_125_);
v_v51_154_ = lean_uint64_shift_right(v_v50_153_, v___x_115_);
v_v52_155_ = lean_uint64_add(v_v51_154_, v_v32_132_);
v___x_156_ = 18446744069414583342ULL;
v_v53_157_ = lean_uint64_sub(v___x_156_, v_v40_143_);
v_v54_158_ = lean_uint64_land(v_v53_157_, v_v40_143_);
v_v55_159_ = lean_uint64_shift_right(v_v54_158_, v___x_115_);
v_v56_160_ = lean_uint64_add(v_v55_159_, v_v44_147_);
v_v57_161_ = lean_uint64_complement(v_v56_160_);
v_v58_162_ = lean_uint64_land(v_v57_161_, v_v44_147_);
v_v59_163_ = lean_uint64_shift_right(v_v58_162_, v___x_115_);
v_v60_164_ = lean_uint64_add(v_v59_163_, v_v48_151_);
v_v61_165_ = lean_uint64_complement(v_v60_164_);
v_v62_166_ = lean_uint64_land(v_v61_165_, v_v48_151_);
v_v63_167_ = lean_uint64_shift_right(v_v62_166_, v___x_115_);
v_v64_168_ = lean_uint64_add(v_v63_167_, v_v52_155_);
v_v65_169_ = lean_uint64_xor(v_v64_168_, v_v52_155_);
v_v66_170_ = lean_uint64_complement(v_v52_155_);
v_v67_171_ = lean_uint64_lor(v_v66_170_, v_v64_168_);
v___x_172_ = lean_uint64_shift_right(v_v67_171_, v___x_115_);
v_v68_173_ = lean_uint64_sub(v___x_138_, v___x_172_);
v_v69_174_ = lean_uint64_land(v_v65_169_, v_v68_173_);
v_v70_175_ = lean_uint64_xor(v_v69_174_, v_v64_168_);
v_v71_176_ = lean_uint64_xor(v_v48_151_, v_v60_164_);
v_v72_177_ = lean_uint64_land(v_v71_176_, v_v68_173_);
v_v73_178_ = lean_uint64_xor(v_v72_177_, v_v60_164_);
v_v74_179_ = lean_uint64_xor(v_v44_147_, v_v56_160_);
v_v75_180_ = lean_uint64_land(v_v74_179_, v_v68_173_);
v_v76_181_ = lean_uint64_xor(v_v75_180_, v_v56_160_);
v_v77_182_ = lean_uint64_add(v___x_141_, v_v40_143_);
v_v78_183_ = lean_uint64_xor(v_v40_143_, v_v77_182_);
v_v79_184_ = lean_uint64_land(v_v78_183_, v_v68_173_);
v_v80_185_ = lean_uint64_xor(v_v79_184_, v_v77_182_);
if (v_isShared_106_ == 0)
{
v___x_187_ = v___x_105_;
goto v_reusejp_186_;
}
else
{
lean_object* v_reuseFailAlloc_188_; 
v_reuseFailAlloc_188_ = lean_alloc_ctor(0, 0, 32);
v___x_187_ = v_reuseFailAlloc_188_;
goto v_reusejp_186_;
}
v_reusejp_186_:
{
lean_ctor_set_uint64(v___x_187_, 0, v_v80_185_);
lean_ctor_set_uint64(v___x_187_, 8, v_v76_181_);
lean_ctor_set_uint64(v___x_187_, 16, v_v73_178_);
lean_ctor_set_uint64(v___x_187_, 24, v_v70_175_);
return v___x_187_;
}
}
}
}
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O3__p3_feAddMaskO3P3___boxed(lean_object* v_a_190_, lean_object* v_b_191_){
_start:
{
lean_object* v_res_192_; 
v_res_192_ = l_RoundTripX64_mask__u64__O3__p3_feAddMaskO3P3(v_a_190_, v_b_191_);
lean_dec_ref(v_a_190_);
return v_res_192_;
}
}
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O3__p3_feSubMaskO3P3(lean_object* v_a_193_, lean_object* v_b_194_){
_start:
{
uint64_t v_a0_195_; uint64_t v_a1_196_; uint64_t v_a2_197_; uint64_t v_a3_198_; uint64_t v_a0_199_; uint64_t v_a1_200_; uint64_t v_a2_201_; uint64_t v_a3_202_; lean_object* v___x_204_; uint8_t v_isShared_205_; uint8_t v_isSharedCheck_264_; 
v_a0_195_ = lean_ctor_get_uint64(v_a_193_, 0);
v_a1_196_ = lean_ctor_get_uint64(v_a_193_, 8);
v_a2_197_ = lean_ctor_get_uint64(v_a_193_, 16);
v_a3_198_ = lean_ctor_get_uint64(v_a_193_, 24);
v_a0_199_ = lean_ctor_get_uint64(v_b_194_, 0);
v_a1_200_ = lean_ctor_get_uint64(v_b_194_, 8);
v_a2_201_ = lean_ctor_get_uint64(v_b_194_, 16);
v_a3_202_ = lean_ctor_get_uint64(v_b_194_, 24);
v_isSharedCheck_264_ = !lean_is_exclusive(v_b_194_);
if (v_isSharedCheck_264_ == 0)
{
v___x_204_ = v_b_194_;
v_isShared_205_ = v_isSharedCheck_264_;
goto v_resetjp_203_;
}
else
{
lean_dec(v_b_194_);
v___x_204_ = lean_box(0);
v_isShared_205_ = v_isSharedCheck_264_;
goto v_resetjp_203_;
}
v_resetjp_203_:
{
uint64_t v_v8_206_; uint64_t v_v9_207_; uint64_t v_v10_208_; uint64_t v_v11_209_; uint64_t v_v12_210_; uint64_t v_v13_211_; uint64_t v___x_212_; uint64_t v___x_213_; uint64_t v___x_214_; uint64_t v_v14_215_; uint64_t v_v15_216_; uint64_t v_v16_217_; uint64_t v_v17_218_; uint64_t v_v18_219_; uint64_t v_v19_220_; uint64_t v_v20_221_; uint64_t v_v21_222_; uint64_t v___x_223_; uint64_t v_v22_224_; uint64_t v_v23_225_; uint64_t v_v24_226_; uint64_t v_v25_227_; uint64_t v_v26_228_; uint64_t v_v27_229_; uint64_t v_v28_230_; uint64_t v_v29_231_; uint64_t v___x_232_; uint64_t v_v30_233_; uint64_t v_v31_234_; uint64_t v_v32_235_; uint64_t v_v33_236_; uint64_t v_v34_237_; uint64_t v_v35_238_; uint64_t v_v36_239_; uint64_t v_v37_240_; uint64_t v___x_241_; uint64_t v_v38_242_; uint64_t v___x_243_; uint64_t v_v39_244_; uint64_t v_v40_245_; uint64_t v_v41_246_; uint64_t v_v42_247_; uint64_t v___x_248_; uint64_t v_v43_249_; uint64_t v_v44_250_; uint64_t v_v45_251_; uint64_t v_v46_252_; uint64_t v___x_253_; uint64_t v_v47_254_; uint64_t v_v48_255_; uint64_t v_v49_256_; uint64_t v_v50_257_; uint64_t v___x_258_; uint64_t v_v51_259_; uint64_t v_v52_260_; lean_object* v___x_262_; 
v_v8_206_ = lean_uint64_sub(v_a0_195_, v_a0_199_);
v_v9_207_ = lean_uint64_complement(v_a0_195_);
v_v10_208_ = lean_uint64_lor(v_a0_199_, v_v9_207_);
v_v11_209_ = lean_uint64_land(v_v10_208_, v_v8_206_);
v_v12_210_ = lean_uint64_land(v_v9_207_, v_a0_199_);
v_v13_211_ = lean_uint64_lor(v_v12_210_, v_v11_209_);
v___x_212_ = 0ULL;
v___x_213_ = 63ULL;
v___x_214_ = lean_uint64_shift_right(v_v13_211_, v___x_213_);
v_v14_215_ = lean_uint64_sub(v___x_212_, v___x_214_);
v_v15_216_ = lean_uint64_sub(v_a1_196_, v_a1_200_);
v_v16_217_ = lean_uint64_add(v_v15_216_, v_v14_215_);
v_v17_218_ = lean_uint64_complement(v_a1_196_);
v_v18_219_ = lean_uint64_lor(v_a1_200_, v_v17_218_);
v_v19_220_ = lean_uint64_land(v_v18_219_, v_v16_217_);
v_v20_221_ = lean_uint64_land(v_v17_218_, v_a1_200_);
v_v21_222_ = lean_uint64_lor(v_v20_221_, v_v19_220_);
v___x_223_ = lean_uint64_shift_right(v_v21_222_, v___x_213_);
v_v22_224_ = lean_uint64_sub(v___x_212_, v___x_223_);
v_v23_225_ = lean_uint64_sub(v_a2_197_, v_a2_201_);
v_v24_226_ = lean_uint64_add(v_v23_225_, v_v22_224_);
v_v25_227_ = lean_uint64_complement(v_a2_197_);
v_v26_228_ = lean_uint64_lor(v_a2_201_, v_v25_227_);
v_v27_229_ = lean_uint64_land(v_v26_228_, v_v24_226_);
v_v28_230_ = lean_uint64_land(v_v25_227_, v_a2_201_);
v_v29_231_ = lean_uint64_lor(v_v28_230_, v_v27_229_);
v___x_232_ = lean_uint64_shift_right(v_v29_231_, v___x_213_);
v_v30_233_ = lean_uint64_sub(v___x_212_, v___x_232_);
v_v31_234_ = lean_uint64_sub(v_a3_198_, v_a3_202_);
v_v32_235_ = lean_uint64_add(v_v31_234_, v_v30_233_);
v_v33_236_ = lean_uint64_complement(v_a3_198_);
v_v34_237_ = lean_uint64_lor(v_a3_202_, v_v33_236_);
v_v35_238_ = lean_uint64_land(v_v34_237_, v_v32_235_);
v_v36_239_ = lean_uint64_land(v_v33_236_, v_a3_202_);
v_v37_240_ = lean_uint64_lor(v_v36_239_, v_v35_238_);
v___x_241_ = lean_uint64_shift_right(v_v37_240_, v___x_213_);
v_v38_242_ = lean_uint64_sub(v___x_212_, v___x_241_);
v___x_243_ = 18446744069414583343ULL;
v_v39_244_ = lean_uint64_land(v___x_243_, v_v38_242_);
v_v40_245_ = lean_uint64_add(v_v39_244_, v_v8_206_);
v_v41_246_ = lean_uint64_complement(v_v8_206_);
v_v42_247_ = lean_uint64_land(v_v41_246_, v_v40_245_);
v___x_248_ = lean_uint64_shift_right(v_v42_247_, v___x_213_);
v_v43_249_ = lean_uint64_sub(v___x_212_, v___x_248_);
v_v44_250_ = lean_uint64_add(v_v43_249_, v_v16_217_);
v_v45_251_ = lean_uint64_complement(v_v16_217_);
v_v46_252_ = lean_uint64_land(v_v45_251_, v_v44_250_);
v___x_253_ = lean_uint64_shift_right(v_v46_252_, v___x_213_);
v_v47_254_ = lean_uint64_sub(v___x_212_, v___x_253_);
v_v48_255_ = lean_uint64_add(v_v47_254_, v_v24_226_);
v_v49_256_ = lean_uint64_complement(v_v24_226_);
v_v50_257_ = lean_uint64_land(v_v49_256_, v_v48_255_);
v___x_258_ = lean_uint64_shift_right(v_v50_257_, v___x_213_);
v_v51_259_ = lean_uint64_sub(v___x_212_, v___x_258_);
v_v52_260_ = lean_uint64_add(v_v51_259_, v_v32_235_);
if (v_isShared_205_ == 0)
{
v___x_262_ = v___x_204_;
goto v_reusejp_261_;
}
else
{
lean_object* v_reuseFailAlloc_263_; 
v_reuseFailAlloc_263_ = lean_alloc_ctor(0, 0, 32);
v___x_262_ = v_reuseFailAlloc_263_;
goto v_reusejp_261_;
}
v_reusejp_261_:
{
lean_ctor_set_uint64(v___x_262_, 0, v_v40_245_);
lean_ctor_set_uint64(v___x_262_, 8, v_v44_250_);
lean_ctor_set_uint64(v___x_262_, 16, v_v48_255_);
lean_ctor_set_uint64(v___x_262_, 24, v_v52_260_);
return v___x_262_;
}
}
}
}
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O3__p3_feSubMaskO3P3___boxed(lean_object* v_a_265_, lean_object* v_b_266_){
_start:
{
lean_object* v_res_267_; 
v_res_267_ = l_RoundTripX64_mask__u64__O3__p3_feSubMaskO3P3(v_a_265_, v_b_266_);
lean_dec_ref(v_a_265_);
return v_res_267_;
}
}
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O3__p3_feChooseMaskO3P3(uint64_t v_m_268_, lean_object* v_a_269_, lean_object* v_b_270_){
_start:
{
uint64_t v_a0_271_; uint64_t v_a1_272_; uint64_t v_a2_273_; uint64_t v_a3_274_; uint64_t v_a0_275_; uint64_t v_a1_276_; uint64_t v_a2_277_; uint64_t v_a3_278_; lean_object* v___x_280_; uint8_t v_isShared_281_; uint8_t v_isSharedCheck_298_; 
v_a0_271_ = lean_ctor_get_uint64(v_a_269_, 0);
v_a1_272_ = lean_ctor_get_uint64(v_a_269_, 8);
v_a2_273_ = lean_ctor_get_uint64(v_a_269_, 16);
v_a3_274_ = lean_ctor_get_uint64(v_a_269_, 24);
v_a0_275_ = lean_ctor_get_uint64(v_b_270_, 0);
v_a1_276_ = lean_ctor_get_uint64(v_b_270_, 8);
v_a2_277_ = lean_ctor_get_uint64(v_b_270_, 16);
v_a3_278_ = lean_ctor_get_uint64(v_b_270_, 24);
v_isSharedCheck_298_ = !lean_is_exclusive(v_b_270_);
if (v_isSharedCheck_298_ == 0)
{
v___x_280_ = v_b_270_;
v_isShared_281_ = v_isSharedCheck_298_;
goto v_resetjp_279_;
}
else
{
lean_dec(v_b_270_);
v___x_280_ = lean_box(0);
v_isShared_281_ = v_isSharedCheck_298_;
goto v_resetjp_279_;
}
v_resetjp_279_:
{
uint64_t v_v9_282_; uint64_t v_v10_283_; uint64_t v_v11_284_; uint64_t v_v12_285_; uint64_t v_v13_286_; uint64_t v_v14_287_; uint64_t v_v15_288_; uint64_t v_v16_289_; uint64_t v_v17_290_; uint64_t v_v18_291_; uint64_t v_v19_292_; uint64_t v_v20_293_; uint64_t v_v21_294_; lean_object* v___x_296_; 
v_v9_282_ = lean_uint64_complement(v_m_268_);
v_v10_283_ = lean_uint64_land(v_a3_278_, v_v9_282_);
v_v11_284_ = lean_uint64_land(v_a3_274_, v_m_268_);
v_v12_285_ = lean_uint64_lor(v_v11_284_, v_v10_283_);
v_v13_286_ = lean_uint64_land(v_a2_277_, v_v9_282_);
v_v14_287_ = lean_uint64_land(v_a2_273_, v_m_268_);
v_v15_288_ = lean_uint64_lor(v_v14_287_, v_v13_286_);
v_v16_289_ = lean_uint64_land(v_a1_276_, v_v9_282_);
v_v17_290_ = lean_uint64_land(v_a1_272_, v_m_268_);
v_v18_291_ = lean_uint64_lor(v_v17_290_, v_v16_289_);
v_v19_292_ = lean_uint64_land(v_a0_275_, v_v9_282_);
v_v20_293_ = lean_uint64_land(v_a0_271_, v_m_268_);
v_v21_294_ = lean_uint64_lor(v_v20_293_, v_v19_292_);
if (v_isShared_281_ == 0)
{
v___x_296_ = v___x_280_;
goto v_reusejp_295_;
}
else
{
lean_object* v_reuseFailAlloc_297_; 
v_reuseFailAlloc_297_ = lean_alloc_ctor(0, 0, 32);
v___x_296_ = v_reuseFailAlloc_297_;
goto v_reusejp_295_;
}
v_reusejp_295_:
{
lean_ctor_set_uint64(v___x_296_, 0, v_v21_294_);
lean_ctor_set_uint64(v___x_296_, 8, v_v18_291_);
lean_ctor_set_uint64(v___x_296_, 16, v_v15_288_);
lean_ctor_set_uint64(v___x_296_, 24, v_v12_285_);
return v___x_296_;
}
}
}
}
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O3__p3_feChooseMaskO3P3___boxed(lean_object* v_m_299_, lean_object* v_a_300_, lean_object* v_b_301_){
_start:
{
uint64_t v_m_boxed_302_; lean_object* v_res_303_; 
v_m_boxed_302_ = lean_unbox_uint64(v_m_299_);
lean_dec_ref(v_m_299_);
v_res_303_ = l_RoundTripX64_mask__u64__O3__p3_feChooseMaskO3P3(v_m_boxed_302_, v_a_300_, v_b_301_);
lean_dec_ref(v_a_300_);
return v_res_303_;
}
}
LEAN_EXPORT uint8_t l_RoundTripX64_mask__u64__O3__p3_feSameMaskO3P3(lean_object* v_a_304_, lean_object* v_b_305_){
_start:
{
uint64_t v_a0_306_; uint64_t v_a1_307_; uint64_t v_a2_308_; uint64_t v_a3_309_; uint64_t v_a0_310_; uint64_t v_a1_311_; uint64_t v_a2_312_; uint64_t v_a3_313_; uint64_t v_v8_314_; uint64_t v___x_315_; uint64_t v___x_316_; uint64_t v___x_317_; uint64_t v___x_318_; uint64_t v___x_319_; uint64_t v___x_320_; uint64_t v___x_321_; uint64_t v___x_322_; uint64_t v_v9_323_; uint64_t v_v10_324_; uint64_t v___x_325_; uint64_t v___x_326_; uint64_t v___x_327_; uint64_t v___x_328_; uint64_t v_v20_329_; uint64_t v___x_330_; uint64_t v___x_331_; uint64_t v___x_332_; uint64_t v___x_333_; uint64_t v___x_334_; uint8_t v___x_335_; 
v_a0_306_ = lean_ctor_get_uint64(v_a_304_, 0);
v_a1_307_ = lean_ctor_get_uint64(v_a_304_, 8);
v_a2_308_ = lean_ctor_get_uint64(v_a_304_, 16);
v_a3_309_ = lean_ctor_get_uint64(v_a_304_, 24);
v_a0_310_ = lean_ctor_get_uint64(v_b_305_, 0);
v_a1_311_ = lean_ctor_get_uint64(v_b_305_, 8);
v_a2_312_ = lean_ctor_get_uint64(v_b_305_, 16);
v_a3_313_ = lean_ctor_get_uint64(v_b_305_, 24);
v_v8_314_ = lean_uint64_sub(v_a0_306_, v_a0_310_);
v___x_315_ = 1ULL;
v___x_316_ = lean_uint64_complement(v_v8_314_);
v___x_317_ = lean_uint64_land(v___x_316_, v___x_315_);
v___x_318_ = lean_uint64_lor(v___x_316_, v___x_315_);
v___x_319_ = lean_uint64_sub(v_v8_314_, v___x_315_);
v___x_320_ = lean_uint64_land(v___x_318_, v___x_319_);
v___x_321_ = lean_uint64_lor(v___x_317_, v___x_320_);
v___x_322_ = 63ULL;
v_v9_323_ = lean_uint64_shift_right(v___x_321_, v___x_322_);
v_v10_324_ = lean_uint64_sub(v_a1_307_, v_a1_311_);
v___x_325_ = lean_uint64_complement(v_v10_324_);
v___x_326_ = lean_uint64_land(v___x_325_, v___x_315_);
v___x_327_ = lean_uint64_lor(v___x_325_, v___x_315_);
v___x_328_ = lean_uint64_sub(v_v10_324_, v___x_315_);
v_v20_329_ = lean_uint64_sub(v_a2_308_, v_a2_312_);
v___x_330_ = lean_uint64_complement(v_v20_329_);
v___x_331_ = lean_uint64_land(v___x_330_, v___x_315_);
v___x_332_ = lean_uint64_lor(v___x_330_, v___x_315_);
v___x_333_ = lean_uint64_sub(v_v20_329_, v___x_315_);
v___x_334_ = 0ULL;
v___x_335_ = lean_uint64_dec_eq(v_v9_323_, v___x_334_);
if (v___x_335_ == 0)
{
uint64_t v___x_336_; uint64_t v___x_337_; uint64_t v_v17_338_; uint8_t v___x_339_; 
v___x_336_ = lean_uint64_land(v___x_327_, v___x_328_);
v___x_337_ = lean_uint64_lor(v___x_326_, v___x_336_);
v_v17_338_ = lean_uint64_shift_right(v___x_337_, v___x_322_);
v___x_339_ = lean_uint64_dec_eq(v_v17_338_, v___x_334_);
if (v___x_339_ == 0)
{
uint64_t v___x_340_; uint64_t v___x_341_; uint64_t v_v27_342_; uint8_t v___x_343_; 
v___x_340_ = lean_uint64_land(v___x_332_, v___x_333_);
v___x_341_ = lean_uint64_lor(v___x_331_, v___x_340_);
v_v27_342_ = lean_uint64_shift_right(v___x_341_, v___x_322_);
v___x_343_ = lean_uint64_dec_eq(v_v27_342_, v___x_334_);
if (v___x_343_ == 0)
{
uint64_t v_v30_344_; uint64_t v___x_345_; uint64_t v___x_346_; uint64_t v___x_347_; uint64_t v___x_348_; uint64_t v___x_349_; uint64_t v___x_350_; uint64_t v_v37_351_; uint64_t v___x_352_; uint64_t v_v40_353_; uint64_t v_v41_354_; uint64_t v___x_355_; uint8_t v___x_356_; 
v_v30_344_ = lean_uint64_sub(v_a3_309_, v_a3_313_);
v___x_345_ = lean_uint64_complement(v_v30_344_);
v___x_346_ = lean_uint64_land(v___x_345_, v___x_315_);
v___x_347_ = lean_uint64_lor(v___x_345_, v___x_315_);
v___x_348_ = lean_uint64_sub(v_v30_344_, v___x_315_);
v___x_349_ = lean_uint64_land(v___x_347_, v___x_348_);
v___x_350_ = lean_uint64_lor(v___x_346_, v___x_349_);
v_v37_351_ = lean_uint64_shift_right(v___x_350_, v___x_322_);
v___x_352_ = 18446744073709551360ULL;
v_v40_353_ = lean_uint64_land(v_a3_313_, v___x_352_);
v_v41_354_ = lean_uint64_lor(v_v40_353_, v_v37_351_);
v___x_355_ = lean_uint64_land(v_v41_354_, v___x_315_);
v___x_356_ = lean_uint64_dec_eq(v___x_355_, v___x_334_);
if (v___x_356_ == 0)
{
uint8_t v___x_357_; 
v___x_357_ = 1;
return v___x_357_;
}
else
{
return v___x_343_;
}
}
else
{
return v___x_339_;
}
}
else
{
return v___x_335_;
}
}
else
{
uint8_t v___x_358_; 
v___x_358_ = 0;
return v___x_358_;
}
}
}
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O3__p3_feSameMaskO3P3___boxed(lean_object* v_a_359_, lean_object* v_b_360_){
_start:
{
uint8_t v_res_361_; lean_object* v_r_362_; 
v_res_361_ = l_RoundTripX64_mask__u64__O3__p3_feSameMaskO3P3(v_a_359_, v_b_360_);
lean_dec_ref(v_b_360_);
lean_dec_ref(v_a_359_);
v_r_362_ = lean_box(v_res_361_);
return v_r_362_;
}
}
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O3__p3_feMulMaskO3P3(lean_object* v_a_363_, lean_object* v_b_364_){
_start:
{
uint64_t v_a0_365_; uint64_t v_a1_366_; uint64_t v_a2_367_; uint64_t v_a3_368_; uint64_t v_a0_369_; uint64_t v_a1_370_; uint64_t v_a2_371_; uint64_t v_a3_372_; lean_object* v___x_374_; uint8_t v_isShared_375_; uint8_t v_isSharedCheck_1068_; 
v_a0_365_ = lean_ctor_get_uint64(v_a_363_, 0);
v_a1_366_ = lean_ctor_get_uint64(v_a_363_, 8);
v_a2_367_ = lean_ctor_get_uint64(v_a_363_, 16);
v_a3_368_ = lean_ctor_get_uint64(v_a_363_, 24);
v_a0_369_ = lean_ctor_get_uint64(v_b_364_, 0);
v_a1_370_ = lean_ctor_get_uint64(v_b_364_, 8);
v_a2_371_ = lean_ctor_get_uint64(v_b_364_, 16);
v_a3_372_ = lean_ctor_get_uint64(v_b_364_, 24);
v_isSharedCheck_1068_ = !lean_is_exclusive(v_b_364_);
if (v_isSharedCheck_1068_ == 0)
{
v___x_374_ = v_b_364_;
v_isShared_375_ = v_isSharedCheck_1068_;
goto v_resetjp_373_;
}
else
{
lean_dec(v_b_364_);
v___x_374_ = lean_box(0);
v_isShared_375_ = v_isSharedCheck_1068_;
goto v_resetjp_373_;
}
v_resetjp_373_:
{
uint64_t v___x_376_; uint64_t v_v8_377_; uint64_t v___x_378_; uint64_t v_v9_379_; uint64_t v_v10_380_; uint64_t v_v11_381_; uint64_t v_v12_382_; uint64_t v_v13_383_; uint64_t v_v14_384_; uint64_t v_v15_385_; uint64_t v_v16_386_; uint64_t v_v17_387_; uint64_t v_v18_388_; uint64_t v_v19_389_; uint64_t v_v20_390_; uint64_t v_v21_391_; uint64_t v_v22_392_; uint64_t v_v23_393_; uint64_t v_v24_394_; uint64_t v_v25_395_; uint64_t v_v26_396_; uint64_t v_v27_397_; uint64_t v_v28_398_; uint64_t v_v29_399_; uint64_t v_v30_400_; uint64_t v_v31_401_; uint64_t v_v32_402_; uint64_t v_v33_403_; uint64_t v_v34_404_; uint64_t v_v35_405_; uint64_t v_v36_406_; uint64_t v_v37_407_; uint64_t v_v38_408_; uint64_t v_v39_409_; uint64_t v_v40_410_; uint64_t v_v41_411_; uint64_t v_v42_412_; uint64_t v_v43_413_; uint64_t v_v44_414_; uint64_t v_v45_415_; uint64_t v_v46_416_; uint64_t v_v47_417_; uint64_t v_v48_418_; uint64_t v_v49_419_; uint64_t v_v50_420_; uint64_t v_v51_421_; uint64_t v_v52_422_; uint64_t v_v53_423_; uint64_t v_v54_424_; uint64_t v_v55_425_; uint64_t v_v56_426_; uint64_t v_v57_427_; uint64_t v_v58_428_; uint64_t v_v59_429_; uint64_t v_v60_430_; uint64_t v_v61_431_; uint64_t v_v62_432_; uint64_t v_v63_433_; uint64_t v_v64_434_; uint64_t v_v65_435_; uint64_t v_v66_436_; uint64_t v_v67_437_; uint64_t v_v68_438_; uint64_t v_v69_439_; uint64_t v_v70_440_; uint64_t v_v71_441_; uint64_t v_v72_442_; uint64_t v_v73_443_; uint64_t v_v74_444_; uint64_t v_v75_445_; uint64_t v_v76_446_; uint64_t v___x_447_; uint64_t v_v77_448_; uint64_t v_v78_449_; uint64_t v_v79_450_; uint64_t v_v80_451_; uint64_t v_v81_452_; uint64_t v_v82_453_; uint64_t v_v83_454_; uint64_t v_v84_455_; uint64_t v_v85_456_; uint64_t v_v86_457_; uint64_t v_v87_458_; uint64_t v_v88_459_; uint64_t v_v89_460_; uint64_t v_v90_461_; uint64_t v_v91_462_; uint64_t v_v92_463_; uint64_t v_v93_464_; uint64_t v_v94_465_; uint64_t v_v95_466_; uint64_t v_v96_467_; uint64_t v_v97_468_; uint64_t v_v98_469_; uint64_t v_v99_470_; uint64_t v_v100_471_; uint64_t v_v101_472_; uint64_t v_v102_473_; uint64_t v_v103_474_; uint64_t v_v104_475_; uint64_t v_v105_476_; uint64_t v_v106_477_; uint64_t v_v107_478_; uint64_t v_v108_479_; uint64_t v_v109_480_; uint64_t v_v110_481_; uint64_t v_v111_482_; uint64_t v_v112_483_; uint64_t v_v113_484_; uint64_t v_v114_485_; uint64_t v_v115_486_; uint64_t v_v116_487_; uint64_t v_v117_488_; uint64_t v_v118_489_; uint64_t v_v119_490_; uint64_t v_v120_491_; uint64_t v_v121_492_; uint64_t v_v122_493_; uint64_t v_v123_494_; uint64_t v_v124_495_; uint64_t v_v125_496_; uint64_t v_v126_497_; uint64_t v_v127_498_; uint64_t v_v128_499_; uint64_t v_v129_500_; uint64_t v_v130_501_; uint64_t v_v131_502_; uint64_t v_v132_503_; uint64_t v_v133_504_; uint64_t v_v134_505_; uint64_t v_v135_506_; uint64_t v_v136_507_; uint64_t v_v137_508_; uint64_t v_v138_509_; uint64_t v_v139_510_; uint64_t v_v140_511_; uint64_t v_v141_512_; uint64_t v_v142_513_; uint64_t v_v143_514_; uint64_t v_v144_515_; uint64_t v_v145_516_; uint64_t v_v146_517_; uint64_t v_v147_518_; uint64_t v_v148_519_; uint64_t v_v149_520_; uint64_t v_v150_521_; uint64_t v_v151_522_; uint64_t v_v152_523_; uint64_t v_v153_524_; uint64_t v_v154_525_; uint64_t v_v155_526_; uint64_t v_v156_527_; uint64_t v_v157_528_; uint64_t v_v158_529_; uint64_t v_v159_530_; uint64_t v_v160_531_; uint64_t v_v161_532_; uint64_t v_v162_533_; uint64_t v_v163_534_; uint64_t v_v164_535_; uint64_t v_v165_536_; uint64_t v_v166_537_; uint64_t v_v167_538_; uint64_t v_v168_539_; uint64_t v_v169_540_; uint64_t v_v170_541_; uint64_t v_v171_542_; uint64_t v_v172_543_; uint64_t v_v173_544_; uint64_t v_v174_545_; uint64_t v_v175_546_; uint64_t v_v176_547_; uint64_t v_v177_548_; uint64_t v_v178_549_; uint64_t v_v179_550_; uint64_t v_v180_551_; uint64_t v_v181_552_; uint64_t v_v182_553_; uint64_t v_v183_554_; uint64_t v_v184_555_; uint64_t v_v185_556_; uint64_t v_v186_557_; uint64_t v_v187_558_; uint64_t v_v188_559_; uint64_t v_v189_560_; uint64_t v_v190_561_; uint64_t v_v191_562_; uint64_t v_v192_563_; uint64_t v_v193_564_; uint64_t v_v194_565_; uint64_t v_v195_566_; uint64_t v_v196_567_; uint64_t v_v197_568_; uint64_t v_v198_569_; uint64_t v_v199_570_; uint64_t v_v200_571_; uint64_t v_v201_572_; uint64_t v_v202_573_; uint64_t v_v203_574_; uint64_t v_v204_575_; uint64_t v_v205_576_; uint64_t v_v206_577_; uint64_t v_v207_578_; uint64_t v_v208_579_; uint64_t v_v209_580_; uint64_t v_v210_581_; uint64_t v_v211_582_; uint64_t v_v212_583_; uint64_t v_v213_584_; uint64_t v_v214_585_; uint64_t v_v215_586_; uint64_t v_v216_587_; uint64_t v_v217_588_; uint64_t v_v218_589_; uint64_t v_v219_590_; uint64_t v_v220_591_; uint64_t v_v221_592_; uint64_t v_v222_593_; uint64_t v_v223_594_; uint64_t v_v224_595_; uint64_t v_v225_596_; uint64_t v_v226_597_; uint64_t v_v227_598_; uint64_t v_v228_599_; uint64_t v_v229_600_; uint64_t v_v230_601_; uint64_t v_v231_602_; uint64_t v_v232_603_; uint64_t v_v233_604_; uint64_t v_v234_605_; uint64_t v_v235_606_; uint64_t v_v236_607_; uint64_t v_v237_608_; uint64_t v_v238_609_; uint64_t v_v239_610_; uint64_t v_v240_611_; uint64_t v_v241_612_; uint64_t v_v242_613_; uint64_t v_v243_614_; uint64_t v_v244_615_; uint64_t v_v245_616_; uint64_t v_v246_617_; uint64_t v_v247_618_; uint64_t v_v248_619_; uint64_t v_v249_620_; uint64_t v_v250_621_; uint64_t v_v251_622_; uint64_t v_v252_623_; uint64_t v_v253_624_; uint64_t v_v254_625_; uint64_t v_v255_626_; uint64_t v_v256_627_; uint64_t v_v257_628_; uint64_t v_v258_629_; uint64_t v_v259_630_; uint64_t v_v260_631_; uint64_t v_v261_632_; uint64_t v_v262_633_; uint64_t v_v263_634_; uint64_t v_v264_635_; uint64_t v_v265_636_; uint64_t v_v266_637_; uint64_t v_v267_638_; uint64_t v_v268_639_; uint64_t v_v269_640_; uint64_t v_v270_641_; uint64_t v_v271_642_; uint64_t v_v272_643_; uint64_t v_v273_644_; uint64_t v_v274_645_; uint64_t v_v275_646_; uint64_t v_v276_647_; uint64_t v_v277_648_; uint64_t v_v278_649_; uint64_t v_v279_650_; uint64_t v_v280_651_; uint64_t v_v281_652_; uint64_t v_v282_653_; uint64_t v_v283_654_; uint64_t v_v284_655_; uint64_t v_v285_656_; uint64_t v_v286_657_; uint64_t v_v287_658_; uint64_t v_v288_659_; uint64_t v_v289_660_; uint64_t v_v290_661_; uint64_t v_v291_662_; uint64_t v_v292_663_; uint64_t v_v293_664_; uint64_t v_v294_665_; uint64_t v_v295_666_; uint64_t v_v296_667_; uint64_t v_v297_668_; uint64_t v_v298_669_; uint64_t v_v299_670_; uint64_t v_v300_671_; uint64_t v_v301_672_; uint64_t v_v302_673_; uint64_t v_v303_674_; uint64_t v_v304_675_; uint64_t v_v305_676_; uint64_t v_v306_677_; uint64_t v_v307_678_; uint64_t v_v308_679_; uint64_t v_v309_680_; uint64_t v_v310_681_; uint64_t v_v311_682_; uint64_t v_v312_683_; uint64_t v_v313_684_; uint64_t v_v314_685_; uint64_t v_v315_686_; uint64_t v_v316_687_; uint64_t v_v317_688_; uint64_t v_v318_689_; uint64_t v_v319_690_; uint64_t v_v320_691_; uint64_t v_v321_692_; uint64_t v_v322_693_; uint64_t v_v323_694_; uint64_t v_v324_695_; uint64_t v_v325_696_; uint64_t v_v326_697_; uint64_t v_v327_698_; uint64_t v_v328_699_; uint64_t v_v329_700_; uint64_t v_v330_701_; uint64_t v_v331_702_; uint64_t v_v332_703_; uint64_t v_v333_704_; uint64_t v_v334_705_; uint64_t v_v335_706_; uint64_t v_v336_707_; uint64_t v_v337_708_; uint64_t v_v338_709_; uint64_t v_v339_710_; uint64_t v_v340_711_; uint64_t v_v341_712_; uint64_t v_v342_713_; uint64_t v_v343_714_; uint64_t v_v344_715_; uint64_t v_v345_716_; uint64_t v_v346_717_; uint64_t v_v347_718_; uint64_t v_v348_719_; uint64_t v_v349_720_; uint64_t v_v350_721_; uint64_t v_v351_722_; uint64_t v_v352_723_; uint64_t v_v353_724_; uint64_t v_v354_725_; uint64_t v_v355_726_; uint64_t v_v356_727_; uint64_t v_v357_728_; uint64_t v_v358_729_; uint64_t v_v359_730_; uint64_t v_v360_731_; uint64_t v_v361_732_; uint64_t v_v362_733_; uint64_t v_v363_734_; uint64_t v_v364_735_; uint64_t v_v365_736_; uint64_t v_v366_737_; uint64_t v_v367_738_; uint64_t v_v368_739_; uint64_t v_v369_740_; uint64_t v_v370_741_; uint64_t v_v371_742_; uint64_t v_v372_743_; uint64_t v_v373_744_; uint64_t v_v374_745_; uint64_t v_v375_746_; uint64_t v_v376_747_; uint64_t v_v377_748_; uint64_t v_v378_749_; uint64_t v_v379_750_; uint64_t v_v380_751_; uint64_t v_v381_752_; uint64_t v_v382_753_; uint64_t v_v383_754_; uint64_t v_v384_755_; uint64_t v_v385_756_; uint64_t v_v386_757_; uint64_t v_v387_758_; uint64_t v_v388_759_; uint64_t v_v389_760_; uint64_t v_v390_761_; uint64_t v_v391_762_; uint64_t v_v392_763_; uint64_t v_v393_764_; uint64_t v_v394_765_; uint64_t v_v395_766_; uint64_t v_v396_767_; uint64_t v_v397_768_; uint64_t v_v398_769_; uint64_t v_v399_770_; uint64_t v_v400_771_; uint64_t v_v401_772_; uint64_t v_v402_773_; uint64_t v_v403_774_; uint64_t v_v404_775_; uint64_t v_v405_776_; uint64_t v_v406_777_; uint64_t v_v407_778_; uint64_t v_v408_779_; uint64_t v_v409_780_; uint64_t v_v410_781_; uint64_t v_v411_782_; uint64_t v_v412_783_; uint64_t v_v413_784_; uint64_t v_v414_785_; uint64_t v_v415_786_; uint64_t v_v416_787_; uint64_t v_v417_788_; uint64_t v_v418_789_; uint64_t v_v419_790_; uint64_t v_v420_791_; uint64_t v_v421_792_; uint64_t v_v422_793_; uint64_t v_v423_794_; uint64_t v_v424_795_; uint64_t v_v425_796_; uint64_t v_v426_797_; uint64_t v_v427_798_; uint64_t v_v428_799_; uint64_t v_v429_800_; uint64_t v_v430_801_; uint64_t v_v431_802_; uint64_t v_v432_803_; uint64_t v_v433_804_; uint64_t v_v434_805_; uint64_t v_v435_806_; uint64_t v_v436_807_; uint64_t v_v437_808_; uint64_t v_v438_809_; uint64_t v_v439_810_; uint64_t v_v440_811_; uint64_t v_v441_812_; uint64_t v_v442_813_; uint64_t v_v443_814_; uint64_t v_v444_815_; uint64_t v_v445_816_; uint64_t v_v446_817_; uint64_t v_v447_818_; uint64_t v_v448_819_; uint64_t v_v449_820_; uint64_t v_v450_821_; uint64_t v_v451_822_; uint64_t v_v452_823_; uint64_t v_v453_824_; uint64_t v_v454_825_; uint64_t v_v455_826_; uint64_t v_v456_827_; uint64_t v_v457_828_; uint64_t v_v458_829_; uint64_t v_v459_830_; uint64_t v_v460_831_; uint64_t v_v461_832_; uint64_t v_v462_833_; uint64_t v_v463_834_; uint64_t v_v464_835_; uint64_t v_v465_836_; uint64_t v_v466_837_; uint64_t v_v467_838_; uint64_t v_v468_839_; uint64_t v_v469_840_; uint64_t v_v470_841_; uint64_t v_v471_842_; uint64_t v_v472_843_; uint64_t v_v473_844_; uint64_t v_v474_845_; uint64_t v_v475_846_; uint64_t v_v476_847_; uint64_t v_v477_848_; uint64_t v_v478_849_; uint64_t v_v479_850_; uint64_t v_v480_851_; uint64_t v_v481_852_; uint64_t v_v482_853_; uint64_t v_v483_854_; uint64_t v_v484_855_; uint64_t v_v485_856_; uint64_t v_v486_857_; uint64_t v_v487_858_; uint64_t v_v488_859_; uint64_t v_v489_860_; uint64_t v_v490_861_; uint64_t v_v491_862_; uint64_t v_v492_863_; uint64_t v_v493_864_; uint64_t v_v494_865_; uint64_t v_v495_866_; uint64_t v_v496_867_; uint64_t v_v497_868_; uint64_t v_v498_869_; uint64_t v_v499_870_; uint64_t v_v500_871_; uint64_t v_v501_872_; uint64_t v_v502_873_; uint64_t v_v503_874_; uint64_t v___x_875_; uint64_t v_v504_876_; uint64_t v_v505_877_; uint64_t v_v506_878_; uint64_t v_v507_879_; uint64_t v_v508_880_; uint64_t v_v509_881_; uint64_t v_v510_882_; uint64_t v_v511_883_; uint64_t v_v512_884_; uint64_t v_v513_885_; uint64_t v_v514_886_; uint64_t v_v515_887_; uint64_t v_v516_888_; uint64_t v_v517_889_; uint64_t v_v518_890_; uint64_t v_v519_891_; uint64_t v_v520_892_; uint64_t v_v521_893_; uint64_t v_v522_894_; uint64_t v_v523_895_; uint64_t v_v524_896_; uint64_t v_v525_897_; uint64_t v_v526_898_; uint64_t v_v527_899_; uint64_t v_v528_900_; uint64_t v_v529_901_; uint64_t v_v530_902_; uint64_t v_v531_903_; uint64_t v_v532_904_; uint64_t v_v533_905_; uint64_t v_v534_906_; uint64_t v_v535_907_; uint64_t v_v536_908_; uint64_t v_v537_909_; uint64_t v_v538_910_; uint64_t v_v539_911_; uint64_t v_v540_912_; uint64_t v_v541_913_; uint64_t v_v542_914_; uint64_t v_v543_915_; uint64_t v_v544_916_; uint64_t v_v545_917_; uint64_t v_v546_918_; uint64_t v_v547_919_; uint64_t v_v548_920_; uint64_t v_v549_921_; uint64_t v_v550_922_; uint64_t v_v551_923_; uint64_t v_v552_924_; uint64_t v_v553_925_; uint64_t v_v554_926_; uint64_t v_v555_927_; uint64_t v_v556_928_; uint64_t v_v557_929_; uint64_t v_v558_930_; uint64_t v_v559_931_; uint64_t v_v560_932_; uint64_t v_v561_933_; uint64_t v_v562_934_; uint64_t v_v563_935_; uint64_t v_v564_936_; uint64_t v_v565_937_; uint64_t v_v566_938_; uint64_t v_v567_939_; uint64_t v_v568_940_; uint64_t v_v569_941_; uint64_t v_v570_942_; uint64_t v_v571_943_; uint64_t v_v572_944_; uint64_t v_v573_945_; uint64_t v_v574_946_; uint64_t v_v575_947_; uint64_t v_v576_948_; uint64_t v_v577_949_; uint64_t v_v578_950_; uint64_t v_v579_951_; uint64_t v_v580_952_; uint64_t v_v581_953_; uint64_t v_v582_954_; uint64_t v_v583_955_; uint64_t v_v584_956_; uint64_t v_v585_957_; uint64_t v_v586_958_; uint64_t v_v587_959_; uint64_t v_v588_960_; uint64_t v_v589_961_; uint64_t v_v590_962_; uint64_t v_v591_963_; uint64_t v_v592_964_; uint64_t v_v593_965_; uint64_t v_v594_966_; uint64_t v_v595_967_; uint64_t v_v596_968_; uint64_t v_v597_969_; uint64_t v_v598_970_; uint64_t v_v599_971_; uint64_t v_v600_972_; uint64_t v_v601_973_; uint64_t v_v602_974_; uint64_t v_v603_975_; uint64_t v_v604_976_; uint64_t v_v605_977_; uint64_t v_v606_978_; uint64_t v_v607_979_; uint64_t v_v608_980_; uint64_t v_v609_981_; uint64_t v_v610_982_; uint64_t v_v611_983_; uint64_t v_v612_984_; uint64_t v_v613_985_; uint64_t v_v614_986_; uint64_t v_v615_987_; uint64_t v_v616_988_; uint64_t v_v617_989_; uint64_t v_v618_990_; uint64_t v_v620_991_; uint64_t v_v621_992_; uint64_t v_v622_993_; uint64_t v_v623_994_; uint64_t v_v624_995_; uint64_t v_v625_996_; uint64_t v_v626_997_; uint64_t v_v627_998_; uint64_t v_v628_999_; uint64_t v_v629_1000_; uint64_t v_v630_1001_; uint64_t v_v631_1002_; uint64_t v_v632_1003_; uint64_t v_v633_1004_; uint64_t v_v634_1005_; uint64_t v_v635_1006_; uint64_t v_v636_1007_; uint64_t v_v637_1008_; uint64_t v_v638_1009_; uint64_t v_v639_1010_; uint64_t v_v640_1011_; uint64_t v_v641_1012_; uint64_t v_v642_1013_; uint64_t v_v643_1014_; uint64_t v_v644_1015_; uint64_t v_v645_1016_; uint64_t v___x_1017_; uint64_t v___x_1018_; uint64_t v_v646_1019_; uint64_t v___x_1020_; uint64_t v_v647_1021_; uint64_t v_v648_1022_; uint64_t v_v649_1023_; uint64_t v_v650_1024_; uint64_t v_v651_1025_; uint64_t v_v652_1026_; uint64_t v_v653_1027_; uint64_t v_v654_1028_; uint64_t v_v655_1029_; uint64_t v_v656_1030_; uint64_t v_v657_1031_; uint64_t v_v658_1032_; uint64_t v_v659_1033_; uint64_t v_v660_1034_; uint64_t v___x_1035_; uint64_t v_v661_1036_; uint64_t v_v662_1037_; uint64_t v_v663_1038_; uint64_t v_v664_1039_; uint64_t v_v665_1040_; uint64_t v_v666_1041_; uint64_t v_v667_1042_; uint64_t v_v668_1043_; uint64_t v_v669_1044_; uint64_t v_v670_1045_; uint64_t v_v671_1046_; uint64_t v_v672_1047_; uint64_t v_v673_1048_; uint64_t v_v674_1049_; uint64_t v_v675_1050_; uint64_t v___x_1051_; uint64_t v_v676_1052_; uint64_t v_v677_1053_; uint64_t v_v678_1054_; uint64_t v_v679_1055_; uint64_t v_v680_1056_; uint64_t v_v681_1057_; uint64_t v_v682_1058_; uint64_t v_v683_1059_; uint64_t v_v684_1060_; uint64_t v_v685_1061_; uint64_t v_v686_1062_; uint64_t v_v687_1063_; uint64_t v_v688_1064_; lean_object* v___x_1066_; 
v___x_376_ = 32ULL;
v_v8_377_ = lean_uint64_shift_right(v_a2_367_, v___x_376_);
v___x_378_ = 4294967295ULL;
v_v9_379_ = lean_uint64_land(v_a0_369_, v___x_378_);
v_v10_380_ = lean_uint64_land(v_a2_367_, v___x_378_);
v_v11_381_ = lean_uint64_shift_right(v_a0_369_, v___x_376_);
v_v12_382_ = lean_uint64_mul(v_v11_381_, v_v10_380_);
v_v13_383_ = lean_uint64_land(v_v12_382_, v___x_378_);
v_v14_384_ = lean_uint64_mul(v_v9_379_, v_v10_380_);
v_v15_385_ = lean_uint64_shift_right(v_v14_384_, v___x_376_);
v_v16_386_ = lean_uint64_add(v_v15_385_, v_v13_383_);
v_v17_387_ = lean_uint64_mul(v_v9_379_, v_v8_377_);
v_v18_388_ = lean_uint64_land(v_v17_387_, v___x_378_);
v_v19_389_ = lean_uint64_add(v_v16_386_, v_v18_388_);
v_v20_390_ = lean_uint64_land(v_a1_366_, v___x_378_);
v_v21_391_ = lean_uint64_mul(v_v11_381_, v_v20_390_);
v_v22_392_ = lean_uint64_mul(v_v9_379_, v_v20_390_);
v_v23_393_ = lean_uint64_shift_right(v_v22_392_, v___x_376_);
v_v24_394_ = lean_uint64_land(v_v21_391_, v___x_378_);
v_v25_395_ = lean_uint64_add(v_v23_393_, v_v24_394_);
v_v26_396_ = lean_uint64_shift_right(v_a1_366_, v___x_376_);
v_v27_397_ = lean_uint64_mul(v_v9_379_, v_v26_396_);
v_v28_398_ = lean_uint64_land(v_v27_397_, v___x_378_);
v_v29_399_ = lean_uint64_add(v_v25_395_, v_v28_398_);
v_v30_400_ = lean_uint64_land(v_a0_365_, v___x_378_);
v_v31_401_ = lean_uint64_mul(v_v11_381_, v_v30_400_);
v_v32_402_ = lean_uint64_mul(v_v9_379_, v_v30_400_);
v_v33_403_ = lean_uint64_shift_right(v_v32_402_, v___x_376_);
v_v34_404_ = lean_uint64_land(v_v31_401_, v___x_378_);
v_v35_405_ = lean_uint64_add(v_v33_403_, v_v34_404_);
v_v36_406_ = lean_uint64_shift_right(v_a0_365_, v___x_376_);
v_v37_407_ = lean_uint64_mul(v_v9_379_, v_v36_406_);
v_v38_408_ = lean_uint64_land(v_v37_407_, v___x_378_);
v_v39_409_ = lean_uint64_add(v_v35_405_, v_v38_408_);
v_v40_410_ = lean_uint64_shift_right(v_v31_401_, v___x_376_);
v_v41_411_ = lean_uint64_mul(v_v11_381_, v_v36_406_);
v_v42_412_ = lean_uint64_add(v_v41_411_, v_v40_410_);
v_v43_413_ = lean_uint64_shift_right(v_v37_407_, v___x_376_);
v_v44_414_ = lean_uint64_add(v_v42_412_, v_v43_413_);
v_v45_415_ = lean_uint64_shift_right(v_v39_409_, v___x_376_);
v_v46_416_ = lean_uint64_add(v_v44_414_, v_v45_415_);
v_v47_417_ = lean_uint64_land(v_a1_370_, v___x_378_);
v_v48_418_ = lean_uint64_shift_right(v_a1_370_, v___x_376_);
v_v49_419_ = lean_uint64_mul(v_v48_418_, v_v30_400_);
v_v50_420_ = lean_uint64_mul(v_v47_417_, v_v30_400_);
v_v51_421_ = lean_uint64_shift_right(v_v50_420_, v___x_376_);
v_v52_422_ = lean_uint64_land(v_v49_419_, v___x_378_);
v_v53_423_ = lean_uint64_add(v_v51_421_, v_v52_422_);
v_v54_424_ = lean_uint64_mul(v_v47_417_, v_v36_406_);
v_v55_425_ = lean_uint64_land(v_v54_424_, v___x_378_);
v_v56_426_ = lean_uint64_add(v_v53_423_, v_v55_425_);
v_v57_427_ = lean_uint64_land(v_v50_420_, v___x_378_);
v_v58_428_ = lean_uint64_land(v_v22_392_, v___x_378_);
v_v59_429_ = lean_uint64_shift_left(v_v29_399_, v___x_376_);
v_v60_430_ = lean_uint64_shift_left(v_v56_426_, v___x_376_);
v_v61_431_ = lean_uint64_lor(v_v57_427_, v_v60_430_);
v_v62_432_ = lean_uint64_add(v_v61_431_, v_v46_416_);
v_v63_433_ = lean_uint64_lor(v_v62_432_, v_v59_429_);
v_v64_434_ = lean_uint64_lor(v_v58_428_, v_v59_429_);
v_v65_435_ = lean_uint64_add(v_v64_434_, v_v62_432_);
v_v66_436_ = lean_uint64_complement(v_v65_435_);
v_v67_437_ = lean_uint64_land(v_v66_436_, v_v63_433_);
v_v68_438_ = lean_uint64_land(v_v59_429_, v_v62_432_);
v_v69_439_ = lean_uint64_lor(v_v68_438_, v_v67_437_);
v_v70_440_ = lean_uint64_shift_right(v_v21_391_, v___x_376_);
v_v71_441_ = lean_uint64_mul(v_v11_381_, v_v26_396_);
v_v72_442_ = lean_uint64_add(v_v71_441_, v_v70_440_);
v_v73_443_ = lean_uint64_shift_right(v_v27_397_, v___x_376_);
v_v74_444_ = lean_uint64_add(v_v72_442_, v_v73_443_);
v_v75_445_ = lean_uint64_shift_right(v_v29_399_, v___x_376_);
v_v76_446_ = lean_uint64_add(v_v74_444_, v_v75_445_);
v___x_447_ = 63ULL;
v_v77_448_ = lean_uint64_shift_right(v_v69_439_, v___x_447_);
v_v78_449_ = lean_uint64_add(v_v76_446_, v_v77_448_);
v_v79_450_ = lean_uint64_lor(v_v46_416_, v_v60_430_);
v_v80_451_ = lean_uint64_complement(v_v62_432_);
v_v81_452_ = lean_uint64_land(v_v80_451_, v_v79_450_);
v_v82_453_ = lean_uint64_land(v_v60_430_, v_v46_416_);
v_v83_454_ = lean_uint64_lor(v_v82_453_, v_v81_452_);
v_v84_455_ = lean_uint64_shift_right(v_v49_419_, v___x_376_);
v_v85_456_ = lean_uint64_mul(v_v48_418_, v_v36_406_);
v_v86_457_ = lean_uint64_add(v_v85_456_, v_v84_455_);
v_v87_458_ = lean_uint64_shift_right(v_v54_424_, v___x_376_);
v_v88_459_ = lean_uint64_add(v_v86_457_, v_v87_458_);
v_v89_460_ = lean_uint64_shift_right(v_v56_426_, v___x_376_);
v_v90_461_ = lean_uint64_add(v_v88_459_, v_v89_460_);
v_v91_462_ = lean_uint64_shift_right(v_v83_454_, v___x_447_);
v_v92_463_ = lean_uint64_add(v_v90_461_, v_v91_462_);
v_v93_464_ = lean_uint64_land(v_a2_371_, v___x_378_);
v_v94_465_ = lean_uint64_shift_right(v_a2_371_, v___x_376_);
v_v95_466_ = lean_uint64_mul(v_v94_465_, v_v30_400_);
v_v96_467_ = lean_uint64_mul(v_v93_464_, v_v30_400_);
v_v97_468_ = lean_uint64_shift_right(v_v96_467_, v___x_376_);
v_v98_469_ = lean_uint64_land(v_v95_466_, v___x_378_);
v_v99_470_ = lean_uint64_add(v_v97_468_, v_v98_469_);
v_v100_471_ = lean_uint64_mul(v_v93_464_, v_v36_406_);
v_v101_472_ = lean_uint64_land(v_v100_471_, v___x_378_);
v_v102_473_ = lean_uint64_add(v_v99_470_, v_v101_472_);
v_v103_474_ = lean_uint64_mul(v_v48_418_, v_v20_390_);
v_v104_475_ = lean_uint64_mul(v_v47_417_, v_v20_390_);
v_v105_476_ = lean_uint64_shift_right(v_v104_475_, v___x_376_);
v_v106_477_ = lean_uint64_land(v_v103_474_, v___x_378_);
v_v107_478_ = lean_uint64_add(v_v105_476_, v_v106_477_);
v_v108_479_ = lean_uint64_mul(v_v47_417_, v_v26_396_);
v_v109_480_ = lean_uint64_land(v_v108_479_, v___x_378_);
v_v110_481_ = lean_uint64_add(v_v107_478_, v_v109_480_);
v_v111_482_ = lean_uint64_land(v_v96_467_, v___x_378_);
v_v112_483_ = lean_uint64_land(v_v104_475_, v___x_378_);
v_v113_484_ = lean_uint64_land(v_v14_384_, v___x_378_);
v_v114_485_ = lean_uint64_shift_left(v_v19_389_, v___x_376_);
v_v115_486_ = lean_uint64_shift_left(v_v102_473_, v___x_376_);
v_v116_487_ = lean_uint64_lor(v_v111_482_, v_v115_486_);
v_v117_488_ = lean_uint64_add(v_v116_487_, v_v92_463_);
v_v118_489_ = lean_uint64_shift_left(v_v110_481_, v___x_376_);
v_v119_490_ = lean_uint64_lor(v_v112_483_, v_v118_489_);
v_v120_491_ = lean_uint64_add(v_v119_490_, v_v117_488_);
v_v121_492_ = lean_uint64_add(v_v120_491_, v_v78_449_);
v_v122_493_ = lean_uint64_lor(v_v121_492_, v_v114_485_);
v_v123_494_ = lean_uint64_lor(v_v113_484_, v_v114_485_);
v_v124_495_ = lean_uint64_add(v_v123_494_, v_v121_492_);
v_v125_496_ = lean_uint64_complement(v_v124_495_);
v_v126_497_ = lean_uint64_land(v_v125_496_, v_v122_493_);
v_v127_498_ = lean_uint64_land(v_v114_485_, v_v121_492_);
v_v128_499_ = lean_uint64_lor(v_v127_498_, v_v126_497_);
v_v129_500_ = lean_uint64_shift_right(v_v12_382_, v___x_376_);
v_v130_501_ = lean_uint64_mul(v_v11_381_, v_v8_377_);
v_v131_502_ = lean_uint64_add(v_v130_501_, v_v129_500_);
v_v132_503_ = lean_uint64_shift_right(v_v17_387_, v___x_376_);
v_v133_504_ = lean_uint64_add(v_v131_502_, v_v132_503_);
v_v134_505_ = lean_uint64_shift_right(v_v19_389_, v___x_376_);
v_v135_506_ = lean_uint64_add(v_v133_504_, v_v134_505_);
v_v136_507_ = lean_uint64_shift_right(v_v128_499_, v___x_447_);
v_v137_508_ = lean_uint64_add(v_v135_506_, v_v136_507_);
v_v138_509_ = lean_uint64_lor(v_v120_491_, v_v78_449_);
v_v139_510_ = lean_uint64_complement(v_v121_492_);
v_v140_511_ = lean_uint64_land(v_v139_510_, v_v138_509_);
v_v141_512_ = lean_uint64_land(v_v78_449_, v_v120_491_);
v_v142_513_ = lean_uint64_lor(v_v141_512_, v_v140_511_);
v_v143_514_ = lean_uint64_lor(v_v117_488_, v_v118_489_);
v_v144_515_ = lean_uint64_complement(v_v120_491_);
v_v145_516_ = lean_uint64_land(v_v144_515_, v_v143_514_);
v_v146_517_ = lean_uint64_land(v_v118_489_, v_v117_488_);
v_v147_518_ = lean_uint64_lor(v_v146_517_, v_v145_516_);
v_v148_519_ = lean_uint64_shift_right(v_v103_474_, v___x_376_);
v_v149_520_ = lean_uint64_mul(v_v48_418_, v_v26_396_);
v_v150_521_ = lean_uint64_add(v_v149_520_, v_v148_519_);
v_v151_522_ = lean_uint64_shift_right(v_v108_479_, v___x_376_);
v_v152_523_ = lean_uint64_add(v_v150_521_, v_v151_522_);
v_v153_524_ = lean_uint64_shift_right(v_v110_481_, v___x_376_);
v_v154_525_ = lean_uint64_add(v_v152_523_, v_v153_524_);
v_v155_526_ = lean_uint64_shift_right(v_v147_518_, v___x_447_);
v_v156_527_ = lean_uint64_add(v_v154_525_, v_v155_526_);
v_v157_528_ = lean_uint64_shift_right(v_v142_513_, v___x_447_);
v_v158_529_ = lean_uint64_add(v_v156_527_, v_v157_528_);
v_v159_530_ = lean_uint64_lor(v_v92_463_, v_v115_486_);
v_v160_531_ = lean_uint64_complement(v_v117_488_);
v_v161_532_ = lean_uint64_land(v_v160_531_, v_v159_530_);
v_v162_533_ = lean_uint64_land(v_v115_486_, v_v92_463_);
v_v163_534_ = lean_uint64_lor(v_v162_533_, v_v161_532_);
v_v164_535_ = lean_uint64_shift_right(v_v95_466_, v___x_376_);
v_v165_536_ = lean_uint64_mul(v_v94_465_, v_v36_406_);
v_v166_537_ = lean_uint64_add(v_v165_536_, v_v164_535_);
v_v167_538_ = lean_uint64_shift_right(v_v100_471_, v___x_376_);
v_v168_539_ = lean_uint64_add(v_v166_537_, v_v167_538_);
v_v169_540_ = lean_uint64_shift_right(v_v102_473_, v___x_376_);
v_v170_541_ = lean_uint64_add(v_v168_539_, v_v169_540_);
v_v171_542_ = lean_uint64_shift_right(v_v163_534_, v___x_447_);
v_v172_543_ = lean_uint64_add(v_v170_541_, v_v171_542_);
v_v173_544_ = lean_uint64_land(v_a3_372_, v___x_378_);
v_v174_545_ = lean_uint64_shift_right(v_a3_372_, v___x_376_);
v_v175_546_ = lean_uint64_mul(v_v174_545_, v_v30_400_);
v_v176_547_ = lean_uint64_mul(v_v30_400_, v_v173_544_);
v_v177_548_ = lean_uint64_shift_right(v_v176_547_, v___x_376_);
v_v178_549_ = lean_uint64_land(v_v175_546_, v___x_378_);
v_v179_550_ = lean_uint64_add(v_v177_548_, v_v178_549_);
v_v180_551_ = lean_uint64_mul(v_v173_544_, v_v36_406_);
v_v181_552_ = lean_uint64_land(v_v180_551_, v___x_378_);
v_v182_553_ = lean_uint64_add(v_v179_550_, v_v181_552_);
v_v183_554_ = lean_uint64_mul(v_v94_465_, v_v20_390_);
v_v184_555_ = lean_uint64_mul(v_v93_464_, v_v20_390_);
v_v185_556_ = lean_uint64_shift_right(v_v184_555_, v___x_376_);
v_v186_557_ = lean_uint64_land(v_v183_554_, v___x_378_);
v_v187_558_ = lean_uint64_add(v_v185_556_, v_v186_557_);
v_v188_559_ = lean_uint64_mul(v_v93_464_, v_v26_396_);
v_v189_560_ = lean_uint64_land(v_v188_559_, v___x_378_);
v_v190_561_ = lean_uint64_add(v_v187_558_, v_v189_560_);
v_v191_562_ = lean_uint64_mul(v_v48_418_, v_v10_380_);
v_v192_563_ = lean_uint64_mul(v_v47_417_, v_v10_380_);
v_v193_564_ = lean_uint64_shift_right(v_v192_563_, v___x_376_);
v_v194_565_ = lean_uint64_land(v_v191_562_, v___x_378_);
v_v195_566_ = lean_uint64_add(v_v193_564_, v_v194_565_);
v_v196_567_ = lean_uint64_mul(v_v47_417_, v_v8_377_);
v_v197_568_ = lean_uint64_land(v_v196_567_, v___x_378_);
v_v198_569_ = lean_uint64_add(v_v195_566_, v_v197_568_);
v_v199_570_ = lean_uint64_land(v_a3_368_, v___x_378_);
v_v200_571_ = lean_uint64_mul(v_v11_381_, v_v199_570_);
v_v201_572_ = lean_uint64_mul(v_v9_379_, v_v199_570_);
v_v202_573_ = lean_uint64_shift_right(v_v201_572_, v___x_376_);
v_v203_574_ = lean_uint64_land(v_v200_571_, v___x_378_);
v_v204_575_ = lean_uint64_add(v_v202_573_, v_v203_574_);
v_v205_576_ = lean_uint64_shift_right(v_a3_368_, v___x_376_);
v_v206_577_ = lean_uint64_mul(v_v9_379_, v_v205_576_);
v_v207_578_ = lean_uint64_land(v_v206_577_, v___x_378_);
v_v208_579_ = lean_uint64_add(v_v204_575_, v_v207_578_);
v_v209_580_ = lean_uint64_land(v_v176_547_, v___x_378_);
v_v210_581_ = lean_uint64_land(v_v184_555_, v___x_378_);
v_v211_582_ = lean_uint64_shift_left(v_v182_553_, v___x_376_);
v_v212_583_ = lean_uint64_lor(v_v209_580_, v_v211_582_);
v_v213_584_ = lean_uint64_add(v_v212_583_, v_v172_543_);
v_v214_585_ = lean_uint64_shift_left(v_v190_561_, v___x_376_);
v_v215_586_ = lean_uint64_lor(v_v210_581_, v_v214_585_);
v_v216_587_ = lean_uint64_add(v_v215_586_, v_v213_584_);
v_v217_588_ = lean_uint64_lor(v_v172_543_, v_v211_582_);
v_v218_589_ = lean_uint64_lor(v_v213_584_, v_v214_585_);
v_v219_590_ = lean_uint64_land(v_v214_585_, v_v213_584_);
v_v220_591_ = lean_uint64_complement(v_v213_584_);
v_v221_592_ = lean_uint64_land(v_v220_591_, v_v217_588_);
v_v222_593_ = lean_uint64_land(v_v211_582_, v_v172_543_);
v_v223_594_ = lean_uint64_lor(v_v222_593_, v_v221_592_);
v_v224_595_ = lean_uint64_shift_right(v_v175_546_, v___x_376_);
v_v225_596_ = lean_uint64_mul(v_v36_406_, v_v174_545_);
v_v226_597_ = lean_uint64_add(v_v225_596_, v_v224_595_);
v_v227_598_ = lean_uint64_shift_right(v_v180_551_, v___x_376_);
v_v228_599_ = lean_uint64_add(v_v226_597_, v_v227_598_);
v_v229_600_ = lean_uint64_shift_right(v_v182_553_, v___x_376_);
v_v230_601_ = lean_uint64_add(v_v228_599_, v_v229_600_);
v_v231_602_ = lean_uint64_shift_right(v_v223_594_, v___x_447_);
v_v232_603_ = lean_uint64_add(v_v230_601_, v_v231_602_);
v_v233_604_ = lean_uint64_mul(v_v174_545_, v_v20_390_);
v_v234_605_ = lean_uint64_mul(v_v20_390_, v_v173_544_);
v_v235_606_ = lean_uint64_shift_right(v_v234_605_, v___x_376_);
v_v236_607_ = lean_uint64_land(v_v233_604_, v___x_378_);
v_v237_608_ = lean_uint64_add(v_v235_606_, v_v236_607_);
v_v238_609_ = lean_uint64_mul(v_v173_544_, v_v26_396_);
v_v239_610_ = lean_uint64_land(v_v238_609_, v___x_378_);
v_v240_611_ = lean_uint64_add(v_v237_608_, v_v239_610_);
v_v241_612_ = lean_uint64_land(v_v192_563_, v___x_378_);
v_v242_613_ = lean_uint64_shift_left(v_v198_569_, v___x_376_);
v_v243_614_ = lean_uint64_lor(v_v241_612_, v_v242_613_);
v_v244_615_ = lean_uint64_add(v_v158_529_, v_v216_587_);
v_v245_616_ = lean_uint64_add(v_v243_614_, v_v244_615_);
v_v246_617_ = lean_uint64_land(v_v216_587_, v_v158_529_);
v_v247_618_ = lean_uint64_lor(v_v158_529_, v_v216_587_);
v_v248_619_ = lean_uint64_lor(v_v244_615_, v_v242_613_);
v_v249_620_ = lean_uint64_land(v_v242_613_, v_v244_615_);
v_v250_621_ = lean_uint64_complement(v_v244_615_);
v_v251_622_ = lean_uint64_land(v_v250_621_, v_v247_618_);
v_v252_623_ = lean_uint64_lor(v_v251_622_, v_v246_617_);
v_v253_624_ = lean_uint64_complement(v_v216_587_);
v_v254_625_ = lean_uint64_land(v_v253_624_, v_v218_589_);
v_v255_626_ = lean_uint64_lor(v_v219_590_, v_v254_625_);
v_v256_627_ = lean_uint64_shift_right(v_v183_554_, v___x_376_);
v_v257_628_ = lean_uint64_mul(v_v94_465_, v_v26_396_);
v_v258_629_ = lean_uint64_add(v_v257_628_, v_v256_627_);
v_v259_630_ = lean_uint64_shift_right(v_v188_559_, v___x_376_);
v_v260_631_ = lean_uint64_add(v_v258_629_, v_v259_630_);
v_v261_632_ = lean_uint64_shift_right(v_v190_561_, v___x_376_);
v_v262_633_ = lean_uint64_add(v_v260_631_, v_v261_632_);
v_v263_634_ = lean_uint64_shift_right(v_v255_626_, v___x_447_);
v_v264_635_ = lean_uint64_add(v_v262_633_, v_v263_634_);
v_v265_636_ = lean_uint64_shift_right(v_v252_623_, v___x_447_);
v_v266_637_ = lean_uint64_add(v_v264_635_, v_v265_636_);
v_v267_638_ = lean_uint64_mul(v_v174_545_, v_v10_380_);
v_v268_639_ = lean_uint64_mul(v_v173_544_, v_v10_380_);
v_v269_640_ = lean_uint64_mul(v_v94_465_, v_v10_380_);
v_v270_641_ = lean_uint64_mul(v_v10_380_, v_v93_464_);
v_v271_642_ = lean_uint64_shift_right(v_v270_641_, v___x_376_);
v_v272_643_ = lean_uint64_land(v_v269_640_, v___x_378_);
v_v273_644_ = lean_uint64_add(v_v271_642_, v_v272_643_);
v_v274_645_ = lean_uint64_mul(v_v93_464_, v_v8_377_);
v_v275_646_ = lean_uint64_land(v_v274_645_, v___x_378_);
v_v276_647_ = lean_uint64_add(v_v273_644_, v_v275_646_);
v_v277_648_ = lean_uint64_land(v_v234_605_, v___x_378_);
v_v278_649_ = lean_uint64_land(v_v270_641_, v___x_378_);
v_v279_650_ = lean_uint64_shift_left(v_v240_611_, v___x_376_);
v_v280_651_ = lean_uint64_lor(v_v277_648_, v_v279_650_);
v_v281_652_ = lean_uint64_add(v_v280_651_, v_v232_603_);
v_v282_653_ = lean_uint64_lor(v_v266_637_, v_v281_652_);
v_v283_654_ = lean_uint64_shift_left(v_v276_647_, v___x_376_);
v_v284_655_ = lean_uint64_lor(v_v278_649_, v_v283_654_);
v_v285_656_ = lean_uint64_add(v_v266_637_, v_v281_652_);
v_v286_657_ = lean_uint64_add(v_v284_655_, v_v285_656_);
v_v287_658_ = lean_uint64_lor(v_v285_656_, v_v283_654_);
v_v288_659_ = lean_uint64_land(v_v283_654_, v_v285_656_);
v_v289_660_ = lean_uint64_complement(v_v285_656_);
v_v290_661_ = lean_uint64_land(v_v289_660_, v_v282_653_);
v_v291_662_ = lean_uint64_land(v_v266_637_, v_v281_652_);
v_v292_663_ = lean_uint64_lor(v_v291_662_, v_v290_661_);
v_v293_664_ = lean_uint64_lor(v_v232_603_, v_v279_650_);
v_v294_665_ = lean_uint64_complement(v_v281_652_);
v_v295_666_ = lean_uint64_land(v_v294_665_, v_v293_664_);
v_v296_667_ = lean_uint64_land(v_v279_650_, v_v232_603_);
v_v297_668_ = lean_uint64_lor(v_v296_667_, v_v295_666_);
v_v298_669_ = lean_uint64_shift_right(v_v233_604_, v___x_376_);
v_v299_670_ = lean_uint64_mul(v_v26_396_, v_v174_545_);
v_v300_671_ = lean_uint64_add(v_v299_670_, v_v298_669_);
v_v301_672_ = lean_uint64_shift_right(v_v238_609_, v___x_376_);
v_v302_673_ = lean_uint64_add(v_v300_671_, v_v301_672_);
v_v303_674_ = lean_uint64_shift_right(v_v240_611_, v___x_376_);
v_v304_675_ = lean_uint64_add(v_v302_673_, v_v303_674_);
v_v305_676_ = lean_uint64_shift_right(v_v297_668_, v___x_447_);
v_v306_677_ = lean_uint64_add(v_v304_675_, v_v305_676_);
v_v307_678_ = lean_uint64_shift_right(v_v292_663_, v___x_447_);
v_v308_679_ = lean_uint64_add(v_v306_677_, v_v307_678_);
v_v309_680_ = lean_uint64_shift_right(v_v268_639_, v___x_376_);
v_v310_681_ = lean_uint64_land(v_v267_638_, v___x_378_);
v_v311_682_ = lean_uint64_add(v_v309_680_, v_v310_681_);
v_v312_683_ = lean_uint64_mul(v_v173_544_, v_v8_377_);
v_v313_684_ = lean_uint64_land(v_v312_683_, v___x_378_);
v_v314_685_ = lean_uint64_add(v_v311_682_, v_v313_684_);
v_v315_686_ = lean_uint64_land(v_v201_572_, v___x_378_);
v_v316_687_ = lean_uint64_shift_left(v_v208_579_, v___x_376_);
v_v317_688_ = lean_uint64_lor(v_v315_686_, v_v316_687_);
v_v318_689_ = lean_uint64_add(v_v245_616_, v_v137_508_);
v_v319_690_ = lean_uint64_add(v_v317_688_, v_v318_689_);
v_v320_691_ = lean_uint64_lor(v_v245_616_, v_v137_508_);
v_v321_692_ = lean_uint64_lor(v_v318_689_, v_v316_687_);
v_v322_693_ = lean_uint64_land(v_v316_687_, v_v318_689_);
v_v323_694_ = lean_uint64_complement(v_v318_689_);
v_v324_695_ = lean_uint64_land(v_v323_694_, v_v320_691_);
v_v325_696_ = lean_uint64_land(v_v137_508_, v_v245_616_);
v_v326_697_ = lean_uint64_lor(v_v325_696_, v_v324_695_);
v_v327_698_ = lean_uint64_complement(v_v245_616_);
v_v328_699_ = lean_uint64_land(v_v327_698_, v_v248_619_);
v_v329_700_ = lean_uint64_lor(v_v249_620_, v_v328_699_);
v_v330_701_ = lean_uint64_shift_right(v_v191_562_, v___x_376_);
v_v331_702_ = lean_uint64_mul(v_v48_418_, v_v8_377_);
v_v332_703_ = lean_uint64_add(v_v331_702_, v_v330_701_);
v_v333_704_ = lean_uint64_shift_right(v_v196_567_, v___x_376_);
v_v334_705_ = lean_uint64_add(v_v332_703_, v_v333_704_);
v_v335_706_ = lean_uint64_shift_right(v_v198_569_, v___x_376_);
v_v336_707_ = lean_uint64_add(v_v334_705_, v_v335_706_);
v_v337_708_ = lean_uint64_shift_right(v_v329_700_, v___x_447_);
v_v338_709_ = lean_uint64_add(v_v336_707_, v_v337_708_);
v_v339_710_ = lean_uint64_shift_right(v_v326_697_, v___x_447_);
v_v340_711_ = lean_uint64_add(v_v338_709_, v_v339_710_);
v_v341_712_ = lean_uint64_mul(v_v48_418_, v_v199_570_);
v_v342_713_ = lean_uint64_mul(v_v47_417_, v_v199_570_);
v_v343_714_ = lean_uint64_shift_right(v_v342_713_, v___x_376_);
v_v344_715_ = lean_uint64_land(v_v341_712_, v___x_378_);
v_v345_716_ = lean_uint64_add(v_v343_714_, v_v344_715_);
v_v346_717_ = lean_uint64_mul(v_v47_417_, v_v205_576_);
v_v347_718_ = lean_uint64_land(v_v346_717_, v___x_378_);
v_v348_719_ = lean_uint64_add(v_v345_716_, v_v347_718_);
v_v349_720_ = lean_uint64_land(v_v342_713_, v___x_378_);
v_v350_721_ = lean_uint64_lor(v_v340_711_, v_v286_657_);
v_v351_722_ = lean_uint64_shift_left(v_v348_719_, v___x_376_);
v_v352_723_ = lean_uint64_lor(v_v349_720_, v_v351_722_);
v_v353_724_ = lean_uint64_add(v_v286_657_, v_v340_711_);
v_v354_725_ = lean_uint64_add(v_v352_723_, v_v353_724_);
v_v355_726_ = lean_uint64_lor(v_v353_724_, v_v351_722_);
v_v356_727_ = lean_uint64_land(v_v351_722_, v_v353_724_);
v_v357_728_ = lean_uint64_complement(v_v353_724_);
v_v358_729_ = lean_uint64_land(v_v357_728_, v_v350_721_);
v_v359_730_ = lean_uint64_land(v_v340_711_, v_v286_657_);
v_v360_731_ = lean_uint64_lor(v_v359_730_, v_v358_729_);
v_v361_732_ = lean_uint64_complement(v_v286_657_);
v_v362_733_ = lean_uint64_land(v_v361_732_, v_v287_658_);
v_v363_734_ = lean_uint64_lor(v_v288_659_, v_v362_733_);
v_v364_735_ = lean_uint64_shift_right(v_v269_640_, v___x_376_);
v_v365_736_ = lean_uint64_mul(v_v94_465_, v_v8_377_);
v_v366_737_ = lean_uint64_add(v_v365_736_, v_v364_735_);
v_v367_738_ = lean_uint64_shift_right(v_v274_645_, v___x_376_);
v_v368_739_ = lean_uint64_add(v_v366_737_, v_v367_738_);
v_v369_740_ = lean_uint64_shift_right(v_v276_647_, v___x_376_);
v_v370_741_ = lean_uint64_add(v_v368_739_, v_v369_740_);
v_v371_742_ = lean_uint64_shift_right(v_v363_734_, v___x_447_);
v_v372_743_ = lean_uint64_add(v_v370_741_, v_v371_742_);
v_v373_744_ = lean_uint64_shift_right(v_v360_731_, v___x_447_);
v_v374_745_ = lean_uint64_add(v_v372_743_, v_v373_744_);
v_v375_746_ = lean_uint64_mul(v_v94_465_, v_v199_570_);
v_v376_747_ = lean_uint64_mul(v_v93_464_, v_v199_570_);
v_v377_748_ = lean_uint64_shift_right(v_v376_747_, v___x_376_);
v_v378_749_ = lean_uint64_land(v_v375_746_, v___x_378_);
v_v379_750_ = lean_uint64_add(v_v377_748_, v_v378_749_);
v_v380_751_ = lean_uint64_mul(v_v93_464_, v_v205_576_);
v_v381_752_ = lean_uint64_land(v_v380_751_, v___x_378_);
v_v382_753_ = lean_uint64_add(v_v379_750_, v_v381_752_);
v_v383_754_ = lean_uint64_land(v_v268_639_, v___x_378_);
v_v384_755_ = lean_uint64_land(v_v376_747_, v___x_378_);
v_v385_756_ = lean_uint64_shift_left(v_v314_685_, v___x_376_);
v_v386_757_ = lean_uint64_lor(v_v383_754_, v_v385_756_);
v_v387_758_ = lean_uint64_add(v_v386_757_, v_v308_679_);
v_v388_759_ = lean_uint64_lor(v_v374_745_, v_v387_758_);
v_v389_760_ = lean_uint64_shift_left(v_v382_753_, v___x_376_);
v_v390_761_ = lean_uint64_lor(v_v384_755_, v_v389_760_);
v_v391_762_ = lean_uint64_add(v_v374_745_, v_v387_758_);
v_v392_763_ = lean_uint64_add(v_v390_761_, v_v391_762_);
v_v393_764_ = lean_uint64_lor(v_v391_762_, v_v389_760_);
v_v394_765_ = lean_uint64_land(v_v389_760_, v_v391_762_);
v_v395_766_ = lean_uint64_complement(v_v391_762_);
v_v396_767_ = lean_uint64_land(v_v395_766_, v_v388_759_);
v_v397_768_ = lean_uint64_land(v_v374_745_, v_v387_758_);
v_v398_769_ = lean_uint64_lor(v_v397_768_, v_v396_767_);
v_v399_770_ = lean_uint64_lor(v_v308_679_, v_v385_756_);
v_v400_771_ = lean_uint64_complement(v_v387_758_);
v_v401_772_ = lean_uint64_land(v_v400_771_, v_v399_770_);
v_v402_773_ = lean_uint64_land(v_v385_756_, v_v308_679_);
v_v403_774_ = lean_uint64_lor(v_v402_773_, v_v401_772_);
v_v404_775_ = lean_uint64_shift_right(v_v267_638_, v___x_376_);
v_v405_776_ = lean_uint64_mul(v_v8_377_, v_v174_545_);
v_v406_777_ = lean_uint64_add(v_v405_776_, v_v404_775_);
v_v407_778_ = lean_uint64_shift_right(v_v312_683_, v___x_376_);
v_v408_779_ = lean_uint64_add(v_v406_777_, v_v407_778_);
v_v409_780_ = lean_uint64_shift_right(v_v314_685_, v___x_376_);
v_v410_781_ = lean_uint64_add(v_v408_779_, v_v409_780_);
v_v411_782_ = lean_uint64_shift_right(v_v403_774_, v___x_447_);
v_v412_783_ = lean_uint64_add(v_v410_781_, v_v411_782_);
v_v413_784_ = lean_uint64_shift_right(v_v398_769_, v___x_447_);
v_v414_785_ = lean_uint64_add(v_v412_783_, v_v413_784_);
v_v415_786_ = lean_uint64_mul(v_v174_545_, v_v199_570_);
v_v416_787_ = lean_uint64_mul(v_v173_544_, v_v199_570_);
v_v417_788_ = lean_uint64_shift_right(v_v416_787_, v___x_376_);
v_v418_789_ = lean_uint64_land(v_v415_786_, v___x_378_);
v_v419_790_ = lean_uint64_add(v_v417_788_, v_v418_789_);
v_v420_791_ = lean_uint64_mul(v_v173_544_, v_v205_576_);
v_v421_792_ = lean_uint64_land(v_v420_791_, v___x_378_);
v_v422_793_ = lean_uint64_add(v_v419_790_, v_v421_792_);
v_v423_794_ = lean_uint64_complement(v_v319_690_);
v_v424_795_ = lean_uint64_land(v_v423_794_, v_v321_692_);
v_v425_796_ = lean_uint64_lor(v_v322_693_, v_v424_795_);
v_v426_797_ = lean_uint64_shift_right(v_v200_571_, v___x_376_);
v_v427_798_ = lean_uint64_mul(v_v11_381_, v_v205_576_);
v_v428_799_ = lean_uint64_add(v_v427_798_, v_v426_797_);
v_v429_800_ = lean_uint64_shift_right(v_v206_577_, v___x_376_);
v_v430_801_ = lean_uint64_add(v_v428_799_, v_v429_800_);
v_v431_802_ = lean_uint64_shift_right(v_v208_579_, v___x_376_);
v_v432_803_ = lean_uint64_add(v_v430_801_, v_v431_802_);
v_v433_804_ = lean_uint64_shift_right(v_v425_796_, v___x_447_);
v_v434_805_ = lean_uint64_add(v_v432_803_, v_v433_804_);
v_v435_806_ = lean_uint64_lor(v_v354_725_, v_v434_805_);
v_v436_807_ = lean_uint64_add(v_v354_725_, v_v434_805_);
v_v437_808_ = lean_uint64_complement(v_v436_807_);
v_v438_809_ = lean_uint64_land(v_v437_808_, v_v435_806_);
v_v439_810_ = lean_uint64_land(v_v434_805_, v_v354_725_);
v_v440_811_ = lean_uint64_lor(v_v439_810_, v_v438_809_);
v_v441_812_ = lean_uint64_complement(v_v354_725_);
v_v442_813_ = lean_uint64_land(v_v441_812_, v_v355_726_);
v_v443_814_ = lean_uint64_lor(v_v356_727_, v_v442_813_);
v_v444_815_ = lean_uint64_shift_right(v_v341_712_, v___x_376_);
v_v445_816_ = lean_uint64_mul(v_v48_418_, v_v205_576_);
v_v446_817_ = lean_uint64_add(v_v445_816_, v_v444_815_);
v_v447_818_ = lean_uint64_shift_right(v_v346_717_, v___x_376_);
v_v448_819_ = lean_uint64_add(v_v446_817_, v_v447_818_);
v_v449_820_ = lean_uint64_shift_right(v_v348_719_, v___x_376_);
v_v450_821_ = lean_uint64_add(v_v448_819_, v_v449_820_);
v_v451_822_ = lean_uint64_shift_right(v_v443_814_, v___x_447_);
v_v452_823_ = lean_uint64_add(v_v450_821_, v_v451_822_);
v_v453_824_ = lean_uint64_shift_right(v_v440_811_, v___x_447_);
v_v454_825_ = lean_uint64_add(v_v452_823_, v_v453_824_);
v_v455_826_ = lean_uint64_lor(v_v454_825_, v_v392_763_);
v_v456_827_ = lean_uint64_add(v_v454_825_, v_v392_763_);
v_v457_828_ = lean_uint64_complement(v_v456_827_);
v_v458_829_ = lean_uint64_land(v_v457_828_, v_v455_826_);
v_v459_830_ = lean_uint64_land(v_v454_825_, v_v392_763_);
v_v460_831_ = lean_uint64_lor(v_v459_830_, v_v458_829_);
v_v461_832_ = lean_uint64_complement(v_v392_763_);
v_v462_833_ = lean_uint64_land(v_v461_832_, v_v393_764_);
v_v463_834_ = lean_uint64_lor(v_v394_765_, v_v462_833_);
v_v464_835_ = lean_uint64_shift_right(v_v375_746_, v___x_376_);
v_v465_836_ = lean_uint64_mul(v_v94_465_, v_v205_576_);
v_v466_837_ = lean_uint64_add(v_v465_836_, v_v464_835_);
v_v467_838_ = lean_uint64_shift_right(v_v380_751_, v___x_376_);
v_v468_839_ = lean_uint64_add(v_v466_837_, v_v467_838_);
v_v469_840_ = lean_uint64_shift_right(v_v382_753_, v___x_376_);
v_v470_841_ = lean_uint64_add(v_v468_839_, v_v469_840_);
v_v471_842_ = lean_uint64_shift_right(v_v463_834_, v___x_447_);
v_v472_843_ = lean_uint64_add(v_v470_841_, v_v471_842_);
v_v473_844_ = lean_uint64_shift_right(v_v460_831_, v___x_447_);
v_v474_845_ = lean_uint64_add(v_v472_843_, v_v473_844_);
v_v475_846_ = lean_uint64_land(v_v416_787_, v___x_378_);
v_v476_847_ = lean_uint64_shift_left(v_v422_793_, v___x_376_);
v_v477_848_ = lean_uint64_lor(v_v475_846_, v_v476_847_);
v_v478_849_ = lean_uint64_add(v_v477_848_, v_v414_785_);
v_v479_850_ = lean_uint64_lor(v_v474_845_, v_v478_849_);
v_v480_851_ = lean_uint64_add(v_v474_845_, v_v478_849_);
v_v481_852_ = lean_uint64_complement(v_v480_851_);
v_v482_853_ = lean_uint64_land(v_v481_852_, v_v479_850_);
v_v483_854_ = lean_uint64_land(v_v474_845_, v_v478_849_);
v_v484_855_ = lean_uint64_lor(v_v483_854_, v_v482_853_);
v_v485_856_ = lean_uint64_lor(v_v414_785_, v_v476_847_);
v_v486_857_ = lean_uint64_complement(v_v478_849_);
v_v487_858_ = lean_uint64_land(v_v486_857_, v_v485_856_);
v_v488_859_ = lean_uint64_land(v_v476_847_, v_v414_785_);
v_v489_860_ = lean_uint64_lor(v_v488_859_, v_v487_858_);
v_v490_861_ = lean_uint64_mul(v_v205_576_, v_v174_545_);
v_v491_862_ = lean_uint64_shift_right(v_v415_786_, v___x_376_);
v_v492_863_ = lean_uint64_add(v_v490_861_, v_v491_862_);
v_v493_864_ = lean_uint64_land(v_v436_807_, v___x_378_);
v_v494_865_ = lean_uint64_shift_right(v_v484_855_, v___x_447_);
v_v495_866_ = lean_uint64_shift_right(v_v489_860_, v___x_447_);
v_v496_867_ = lean_uint64_shift_right(v_v422_793_, v___x_376_);
v_v497_868_ = lean_uint64_shift_right(v_v420_791_, v___x_376_);
v_v498_869_ = lean_uint64_add(v_v492_863_, v_v497_868_);
v_v499_870_ = lean_uint64_add(v_v498_869_, v_v496_867_);
v_v500_871_ = lean_uint64_add(v_v499_870_, v_v495_866_);
v_v501_872_ = lean_uint64_add(v_v500_871_, v_v494_865_);
v_v502_873_ = lean_uint64_land(v_v501_872_, v___x_378_);
v_v503_874_ = lean_uint64_shift_right(v_v501_872_, v___x_376_);
v___x_875_ = 977ULL;
v_v504_876_ = lean_uint64_mul(v_v503_874_, v___x_875_);
v_v505_877_ = lean_uint64_mul(v_v502_873_, v___x_875_);
v_v506_878_ = lean_uint64_shift_right(v_v505_877_, v___x_376_);
v_v507_879_ = lean_uint64_add(v_v506_878_, v_v502_873_);
v_v508_880_ = lean_uint64_land(v_v504_876_, v___x_378_);
v_v509_881_ = lean_uint64_add(v_v507_879_, v_v508_880_);
v_v510_882_ = lean_uint64_mul(v_v493_864_, v___x_875_);
v_v511_883_ = lean_uint64_shift_right(v_v510_882_, v___x_376_);
v_v512_884_ = lean_uint64_add(v_v511_883_, v_v493_864_);
v_v513_885_ = lean_uint64_shift_right(v_v436_807_, v___x_376_);
v_v514_886_ = lean_uint64_mul(v_v513_885_, v___x_875_);
v_v515_887_ = lean_uint64_land(v_v514_886_, v___x_378_);
v_v516_888_ = lean_uint64_add(v_v512_884_, v_v515_887_);
v_v517_889_ = lean_uint64_land(v_v32_402_, v___x_378_);
v_v518_890_ = lean_uint64_land(v_v510_882_, v___x_378_);
v_v519_891_ = lean_uint64_shift_left(v_v39_409_, v___x_376_);
v_v520_892_ = lean_uint64_shift_left(v_v516_888_, v___x_376_);
v_v521_893_ = lean_uint64_lor(v_v517_889_, v_v519_891_);
v_v522_894_ = lean_uint64_lor(v_v518_890_, v_v520_892_);
v_v523_895_ = lean_uint64_add(v_v522_894_, v_v521_893_);
v_v524_896_ = lean_uint64_lor(v_v520_892_, v_v519_891_);
v_v525_897_ = lean_uint64_complement(v_v523_895_);
v_v526_898_ = lean_uint64_land(v_v525_897_, v_v524_896_);
v_v527_899_ = lean_uint64_land(v_v520_892_, v_v519_891_);
v_v528_900_ = lean_uint64_lor(v_v527_899_, v_v526_898_);
v_v529_901_ = lean_uint64_shift_right(v_v514_886_, v___x_376_);
v_v530_902_ = lean_uint64_add(v_v529_901_, v_v513_885_);
v_v531_903_ = lean_uint64_land(v_v456_827_, v___x_378_);
v_v532_904_ = lean_uint64_shift_right(v_v528_900_, v___x_447_);
v_v533_905_ = lean_uint64_shift_right(v_v516_888_, v___x_376_);
v_v534_906_ = lean_uint64_add(v_v530_902_, v_v533_905_);
v_v535_907_ = lean_uint64_add(v_v534_906_, v_v532_904_);
v_v536_908_ = lean_uint64_shift_right(v_v456_827_, v___x_376_);
v_v537_909_ = lean_uint64_mul(v_v531_903_, v___x_875_);
v_v538_910_ = lean_uint64_shift_right(v_v537_909_, v___x_376_);
v_v539_911_ = lean_uint64_add(v_v538_910_, v_v531_903_);
v_v540_912_ = lean_uint64_mul(v_v536_908_, v___x_875_);
v_v541_913_ = lean_uint64_land(v_v540_912_, v___x_378_);
v_v542_914_ = lean_uint64_add(v_v539_911_, v_v541_913_);
v_v543_915_ = lean_uint64_land(v_v537_909_, v___x_378_);
v_v544_916_ = lean_uint64_shift_left(v_v542_914_, v___x_376_);
v_v545_917_ = lean_uint64_lor(v_v543_915_, v_v544_916_);
v_v546_918_ = lean_uint64_add(v_v545_917_, v_v65_435_);
v_v547_919_ = lean_uint64_lor(v_v546_918_, v_v535_907_);
v_v548_920_ = lean_uint64_add(v_v535_907_, v_v546_918_);
v_v549_921_ = lean_uint64_complement(v_v548_920_);
v_v550_922_ = lean_uint64_land(v_v549_921_, v_v547_919_);
v_v551_923_ = lean_uint64_lor(v_v544_916_, v_v65_435_);
v_v552_924_ = lean_uint64_complement(v_v546_918_);
v_v553_925_ = lean_uint64_land(v_v552_924_, v_v551_923_);
v_v554_926_ = lean_uint64_land(v_v544_916_, v_v65_435_);
v_v555_927_ = lean_uint64_lor(v_v554_926_, v_v553_925_);
v_v556_928_ = lean_uint64_shift_right(v_v540_912_, v___x_376_);
v_v557_929_ = lean_uint64_add(v_v556_928_, v_v536_908_);
v_v558_930_ = lean_uint64_land(v_v480_851_, v___x_378_);
v_v559_931_ = lean_uint64_shift_right(v_v550_922_, v___x_447_);
v_v560_932_ = lean_uint64_shift_right(v_v555_927_, v___x_447_);
v_v561_933_ = lean_uint64_shift_right(v_v542_914_, v___x_376_);
v_v562_934_ = lean_uint64_add(v_v557_929_, v_v561_933_);
v_v563_935_ = lean_uint64_add(v_v562_934_, v_v560_932_);
v_v564_936_ = lean_uint64_add(v_v563_935_, v_v559_931_);
v_v565_937_ = lean_uint64_shift_right(v_v480_851_, v___x_376_);
v_v566_938_ = lean_uint64_mul(v_v565_937_, v___x_875_);
v_v567_939_ = lean_uint64_mul(v_v558_930_, v___x_875_);
v_v568_940_ = lean_uint64_land(v_v567_939_, v___x_378_);
v_v569_941_ = lean_uint64_shift_right(v_v567_939_, v___x_376_);
v_v570_942_ = lean_uint64_add(v_v569_941_, v_v558_930_);
v_v571_943_ = lean_uint64_land(v_v566_938_, v___x_378_);
v_v572_944_ = lean_uint64_add(v_v570_942_, v_v571_943_);
v_v573_945_ = lean_uint64_shift_left(v_v572_944_, v___x_376_);
v_v574_946_ = lean_uint64_lor(v_v568_940_, v_v573_945_);
v_v575_947_ = lean_uint64_add(v_v574_946_, v_v124_495_);
v_v576_948_ = lean_uint64_add(v_v564_936_, v_v575_947_);
v_v577_949_ = lean_uint64_lor(v_v564_936_, v_v575_947_);
v_v578_950_ = lean_uint64_complement(v_v576_948_);
v_v579_951_ = lean_uint64_land(v_v578_950_, v_v577_949_);
v_v580_952_ = lean_uint64_lor(v_v573_945_, v_v124_495_);
v_v581_953_ = lean_uint64_complement(v_v575_947_);
v_v582_954_ = lean_uint64_land(v_v581_953_, v_v580_952_);
v_v583_955_ = lean_uint64_land(v_v573_945_, v_v124_495_);
v_v584_956_ = lean_uint64_lor(v_v583_955_, v_v582_954_);
v_v585_957_ = lean_uint64_shift_right(v_v566_938_, v___x_376_);
v_v586_958_ = lean_uint64_add(v_v585_957_, v_v565_937_);
v_v587_959_ = lean_uint64_land(v_v505_877_, v___x_378_);
v_v588_960_ = lean_uint64_shift_right(v_v572_944_, v___x_376_);
v_v589_961_ = lean_uint64_add(v_v586_958_, v_v588_960_);
v_v590_962_ = lean_uint64_shift_left(v_v509_881_, v___x_376_);
v_v591_963_ = lean_uint64_lor(v_v587_959_, v_v590_962_);
v_v592_964_ = lean_uint64_add(v_v591_963_, v_v319_690_);
v_v593_965_ = lean_uint64_shift_right(v_v579_951_, v___x_447_);
v_v594_966_ = lean_uint64_shift_right(v_v584_956_, v___x_447_);
v_v595_967_ = lean_uint64_add(v_v589_961_, v_v594_966_);
v_v596_968_ = lean_uint64_add(v_v595_967_, v_v593_965_);
v_v597_969_ = lean_uint64_add(v_v596_968_, v_v592_964_);
v_v598_970_ = lean_uint64_lor(v_v596_968_, v_v592_964_);
v_v599_971_ = lean_uint64_complement(v_v597_969_);
v_v600_972_ = lean_uint64_land(v_v599_971_, v_v598_970_);
v_v601_973_ = lean_uint64_lor(v_v590_962_, v_v319_690_);
v_v602_974_ = lean_uint64_complement(v_v592_964_);
v_v603_975_ = lean_uint64_land(v_v602_974_, v_v601_973_);
v_v604_976_ = lean_uint64_land(v_v590_962_, v_v319_690_);
v_v605_977_ = lean_uint64_shift_right(v_v600_972_, v___x_447_);
v_v606_978_ = lean_uint64_lor(v_v604_976_, v_v603_975_);
v_v607_979_ = lean_uint64_shift_right(v_v606_978_, v___x_447_);
v_v608_980_ = lean_uint64_shift_right(v_v509_881_, v___x_376_);
v_v609_981_ = lean_uint64_shift_right(v_v504_876_, v___x_376_);
v_v610_982_ = lean_uint64_add(v_v609_981_, v_v503_874_);
v_v611_983_ = lean_uint64_add(v_v610_982_, v_v608_980_);
v_v612_984_ = lean_uint64_add(v_v611_983_, v_v607_979_);
v_v613_985_ = lean_uint64_add(v_v612_984_, v_v605_977_);
v_v614_986_ = lean_uint64_land(v_v613_985_, v___x_378_);
v_v615_987_ = lean_uint64_mul(v_v614_986_, v___x_875_);
v_v616_988_ = lean_uint64_land(v_v615_987_, v___x_378_);
v_v617_989_ = lean_uint64_shift_right(v_v615_987_, v___x_376_);
v_v618_990_ = lean_uint64_shift_right(v_v613_985_, v___x_376_);
v_v620_991_ = lean_uint64_mul(v_v618_990_, v___x_875_);
v_v621_992_ = lean_uint64_add(v_v620_991_, v_v614_986_);
v_v622_993_ = lean_uint64_add(v_v621_992_, v_v617_989_);
v_v623_994_ = lean_uint64_shift_left(v_v622_993_, v___x_376_);
v_v624_995_ = lean_uint64_lor(v_v623_994_, v_v523_895_);
v_v625_996_ = lean_uint64_lor(v_v616_988_, v_v623_994_);
v_v626_997_ = lean_uint64_add(v_v625_996_, v_v523_895_);
v_v627_998_ = lean_uint64_complement(v_v626_997_);
v_v628_999_ = lean_uint64_land(v_v627_998_, v_v624_995_);
v_v629_1000_ = lean_uint64_land(v_v623_994_, v_v523_895_);
v_v630_1001_ = lean_uint64_lor(v_v629_1000_, v_v628_999_);
v_v631_1002_ = lean_uint64_shift_right(v_v630_1001_, v___x_447_);
v_v632_1003_ = lean_uint64_shift_right(v_v622_993_, v___x_376_);
v_v633_1004_ = lean_uint64_add(v_v618_990_, v_v548_920_);
v_v634_1005_ = lean_uint64_add(v_v633_1004_, v_v632_1003_);
v_v635_1006_ = lean_uint64_add(v_v634_1005_, v_v631_1002_);
v_v636_1007_ = lean_uint64_complement(v_v635_1006_);
v_v637_1008_ = lean_uint64_land(v_v636_1007_, v_v548_920_);
v_v638_1009_ = lean_uint64_shift_right(v_v637_1008_, v___x_447_);
v_v639_1010_ = lean_uint64_add(v_v638_1009_, v_v576_948_);
v_v640_1011_ = lean_uint64_complement(v_v639_1010_);
v_v641_1012_ = lean_uint64_land(v_v640_1011_, v_v576_948_);
v_v642_1013_ = lean_uint64_shift_right(v_v641_1012_, v___x_447_);
v_v643_1014_ = lean_uint64_add(v_v642_1013_, v_v597_969_);
v_v644_1015_ = lean_uint64_complement(v_v643_1014_);
v_v645_1016_ = lean_uint64_land(v_v644_1015_, v_v597_969_);
v___x_1017_ = 0ULL;
v___x_1018_ = lean_uint64_shift_right(v_v645_1016_, v___x_447_);
v_v646_1019_ = lean_uint64_sub(v___x_1017_, v___x_1018_);
v___x_1020_ = 4294968273ULL;
v_v647_1021_ = lean_uint64_land(v_v646_1019_, v___x_1020_);
v_v648_1022_ = lean_uint64_add(v_v647_1021_, v_v626_997_);
v_v649_1023_ = lean_uint64_complement(v_v648_1022_);
v_v650_1024_ = lean_uint64_land(v_v649_1023_, v_v626_997_);
v_v651_1025_ = lean_uint64_shift_right(v_v650_1024_, v___x_447_);
v_v652_1026_ = lean_uint64_add(v_v651_1025_, v_v635_1006_);
v_v653_1027_ = lean_uint64_complement(v_v652_1026_);
v_v654_1028_ = lean_uint64_land(v_v653_1027_, v_v635_1006_);
v_v655_1029_ = lean_uint64_shift_right(v_v654_1028_, v___x_447_);
v_v656_1030_ = lean_uint64_add(v_v655_1029_, v_v639_1010_);
v_v657_1031_ = lean_uint64_complement(v_v656_1030_);
v_v658_1032_ = lean_uint64_land(v_v657_1031_, v_v639_1010_);
v_v659_1033_ = lean_uint64_shift_right(v_v658_1032_, v___x_447_);
v_v660_1034_ = lean_uint64_add(v_v659_1033_, v_v643_1014_);
v___x_1035_ = 18446744069414583342ULL;
v_v661_1036_ = lean_uint64_sub(v___x_1035_, v_v648_1022_);
v_v662_1037_ = lean_uint64_land(v_v661_1036_, v_v648_1022_);
v_v663_1038_ = lean_uint64_shift_right(v_v662_1037_, v___x_447_);
v_v664_1039_ = lean_uint64_add(v_v663_1038_, v_v652_1026_);
v_v665_1040_ = lean_uint64_complement(v_v664_1039_);
v_v666_1041_ = lean_uint64_land(v_v665_1040_, v_v652_1026_);
v_v667_1042_ = lean_uint64_shift_right(v_v666_1041_, v___x_447_);
v_v668_1043_ = lean_uint64_add(v_v667_1042_, v_v656_1030_);
v_v669_1044_ = lean_uint64_complement(v_v668_1043_);
v_v670_1045_ = lean_uint64_land(v_v669_1044_, v_v656_1030_);
v_v671_1046_ = lean_uint64_shift_right(v_v670_1045_, v___x_447_);
v_v672_1047_ = lean_uint64_add(v_v671_1046_, v_v660_1034_);
v_v673_1048_ = lean_uint64_xor(v_v672_1047_, v_v660_1034_);
v_v674_1049_ = lean_uint64_complement(v_v660_1034_);
v_v675_1050_ = lean_uint64_lor(v_v674_1049_, v_v672_1047_);
v___x_1051_ = lean_uint64_shift_right(v_v675_1050_, v___x_447_);
v_v676_1052_ = lean_uint64_sub(v___x_1017_, v___x_1051_);
v_v677_1053_ = lean_uint64_land(v_v673_1048_, v_v676_1052_);
v_v678_1054_ = lean_uint64_xor(v_v677_1053_, v_v672_1047_);
v_v679_1055_ = lean_uint64_xor(v_v656_1030_, v_v668_1043_);
v_v680_1056_ = lean_uint64_land(v_v679_1055_, v_v676_1052_);
v_v681_1057_ = lean_uint64_xor(v_v680_1056_, v_v668_1043_);
v_v682_1058_ = lean_uint64_xor(v_v652_1026_, v_v664_1039_);
v_v683_1059_ = lean_uint64_land(v_v682_1058_, v_v676_1052_);
v_v684_1060_ = lean_uint64_xor(v_v683_1059_, v_v664_1039_);
v_v685_1061_ = lean_uint64_add(v___x_1020_, v_v648_1022_);
v_v686_1062_ = lean_uint64_xor(v_v648_1022_, v_v685_1061_);
v_v687_1063_ = lean_uint64_land(v_v686_1062_, v_v676_1052_);
v_v688_1064_ = lean_uint64_xor(v_v687_1063_, v_v685_1061_);
if (v_isShared_375_ == 0)
{
v___x_1066_ = v___x_374_;
goto v_reusejp_1065_;
}
else
{
lean_object* v_reuseFailAlloc_1067_; 
v_reuseFailAlloc_1067_ = lean_alloc_ctor(0, 0, 32);
v___x_1066_ = v_reuseFailAlloc_1067_;
goto v_reusejp_1065_;
}
v_reusejp_1065_:
{
lean_ctor_set_uint64(v___x_1066_, 0, v_v688_1064_);
lean_ctor_set_uint64(v___x_1066_, 8, v_v684_1060_);
lean_ctor_set_uint64(v___x_1066_, 16, v_v681_1057_);
lean_ctor_set_uint64(v___x_1066_, 24, v_v678_1054_);
return v___x_1066_;
}
}
}
}
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O3__p3_feMulMaskO3P3___boxed(lean_object* v_a_1069_, lean_object* v_b_1070_){
_start:
{
lean_object* v_res_1071_; 
v_res_1071_ = l_RoundTripX64_mask__u64__O3__p3_feMulMaskO3P3(v_a_1069_, v_b_1070_);
lean_dec_ref(v_a_1069_);
return v_res_1071_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_siloasm_SecpCt_Field(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Gen__mask__u64__O3__p3(uint8_t builtin) {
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
