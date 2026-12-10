// Lean compiler output
// Module: Gen_mask_u64_O3_p1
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
uint64_t lean_uint64_add(uint64_t, uint64_t);
uint64_t lean_uint64_complement(uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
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
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O3__p1_feAddMaskO3P1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O3__p1_feAddMaskO3P1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O3__p1_feSubMaskO3P1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O3__p1_feSubMaskO3P1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O3__p1_feChooseMaskO3P1(uint64_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O3__p1_feChooseMaskO3P1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_RoundTripX64_mask__u64__O3__p1_feSameMaskO3P1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O3__p1_feSameMaskO3P1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O3__p1_feMulMaskO3P1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O3__p1_feMulMaskO3P1___boxed(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O3__p1_feAddMaskO3P1(lean_object* v_a_94_, lean_object* v_b_95_){
_start:
{
uint64_t v_a0_96_; uint64_t v_a1_97_; uint64_t v_a2_98_; uint64_t v_a3_99_; uint64_t v_a0_100_; uint64_t v_a1_101_; uint64_t v_a2_102_; uint64_t v_a3_103_; lean_object* v___x_105_; uint8_t v_isShared_106_; uint8_t v_isSharedCheck_192_; 
v_a0_96_ = lean_ctor_get_uint64(v_a_94_, 0);
v_a1_97_ = lean_ctor_get_uint64(v_a_94_, 8);
v_a2_98_ = lean_ctor_get_uint64(v_a_94_, 16);
v_a3_99_ = lean_ctor_get_uint64(v_a_94_, 24);
v_a0_100_ = lean_ctor_get_uint64(v_b_95_, 0);
v_a1_101_ = lean_ctor_get_uint64(v_b_95_, 8);
v_a2_102_ = lean_ctor_get_uint64(v_b_95_, 16);
v_a3_103_ = lean_ctor_get_uint64(v_b_95_, 24);
v_isSharedCheck_192_ = !lean_is_exclusive(v_b_95_);
if (v_isSharedCheck_192_ == 0)
{
v___x_105_ = v_b_95_;
v_isShared_106_ = v_isSharedCheck_192_;
goto v_resetjp_104_;
}
else
{
lean_dec(v_b_95_);
v___x_105_ = lean_box(0);
v_isShared_106_ = v_isSharedCheck_192_;
goto v_resetjp_104_;
}
v_resetjp_104_:
{
uint64_t v_v8_107_; uint64_t v_v9_108_; uint64_t v_v10_109_; uint64_t v_v11_110_; uint64_t v_v12_111_; uint64_t v_v13_112_; uint64_t v_v14_113_; uint64_t v___x_114_; uint64_t v_v15_115_; uint64_t v_v16_116_; uint64_t v_v17_117_; uint64_t v_v18_118_; uint64_t v_v19_119_; uint64_t v_v20_120_; uint64_t v_v21_121_; uint64_t v_v22_122_; uint64_t v_v23_123_; uint64_t v_v24_124_; uint64_t v_v25_125_; uint64_t v_v26_126_; uint64_t v_v27_127_; uint64_t v_v28_128_; uint64_t v_v29_129_; uint64_t v_v30_130_; uint64_t v_v31_131_; uint64_t v_v32_132_; uint64_t v_v33_133_; uint64_t v_v34_134_; uint64_t v_v35_135_; uint64_t v_v36_136_; uint64_t v_v37_137_; uint64_t v___x_138_; uint64_t v___x_139_; uint64_t v_v38_140_; uint64_t v___x_141_; uint64_t v_v39_142_; uint64_t v_v40_143_; uint64_t v_v41_144_; uint64_t v_v42_145_; uint64_t v_v43_146_; uint64_t v_v44_147_; uint64_t v_v45_148_; uint64_t v_v46_149_; uint64_t v_v47_150_; uint64_t v_v48_151_; uint64_t v_v49_152_; uint64_t v_v50_153_; uint64_t v_v51_154_; uint64_t v_v52_155_; uint64_t v___x_156_; uint64_t v_v53_157_; uint64_t v_v54_158_; uint64_t v_v55_159_; uint64_t v_v56_160_; uint64_t v_v57_161_; uint64_t v_v58_162_; uint64_t v_v59_163_; uint64_t v_v60_164_; uint64_t v_v61_165_; uint64_t v_v62_166_; uint64_t v_v63_167_; uint64_t v_v64_168_; uint64_t v_v65_169_; uint64_t v_v66_170_; uint64_t v_v67_171_; uint64_t v_v68_172_; uint64_t v___x_173_; uint64_t v_v69_174_; uint64_t v_v70_175_; uint64_t v_v71_176_; uint64_t v_v72_177_; uint64_t v_v73_178_; uint64_t v_v74_179_; uint64_t v_v75_180_; uint64_t v_v76_181_; uint64_t v_v77_182_; uint64_t v_v78_183_; uint64_t v_v79_184_; uint64_t v_v80_185_; uint64_t v_v81_186_; uint64_t v_v82_187_; uint64_t v_v83_188_; lean_object* v___x_190_; 
v_v8_107_ = lean_uint64_lor(v_a1_101_, v_a1_97_);
v_v9_108_ = lean_uint64_lor(v_a0_100_, v_a0_96_);
v_v10_109_ = lean_uint64_add(v_a0_100_, v_a0_96_);
v_v11_110_ = lean_uint64_complement(v_v10_109_);
v_v12_111_ = lean_uint64_land(v_v11_110_, v_v9_108_);
v_v13_112_ = lean_uint64_land(v_a0_100_, v_a0_96_);
v_v14_113_ = lean_uint64_lor(v_v13_112_, v_v12_111_);
v___x_114_ = 63ULL;
v_v15_115_ = lean_uint64_shift_right(v_v14_113_, v___x_114_);
v_v16_116_ = lean_uint64_add(v_v15_115_, v_a1_101_);
v_v17_117_ = lean_uint64_add(v_v16_116_, v_a1_97_);
v_v18_118_ = lean_uint64_complement(v_v17_117_);
v_v19_119_ = lean_uint64_land(v_v18_118_, v_v8_107_);
v_v20_120_ = lean_uint64_land(v_a1_101_, v_a1_97_);
v_v21_121_ = lean_uint64_lor(v_v20_120_, v_v19_119_);
v_v22_122_ = lean_uint64_shift_right(v_v21_121_, v___x_114_);
v_v23_123_ = lean_uint64_add(v_v22_122_, v_a2_102_);
v_v24_124_ = lean_uint64_add(v_v23_123_, v_a2_98_);
v_v25_125_ = lean_uint64_lor(v_a3_103_, v_a3_99_);
v_v26_126_ = lean_uint64_lor(v_a2_102_, v_a2_98_);
v_v27_127_ = lean_uint64_complement(v_v24_124_);
v_v28_128_ = lean_uint64_land(v_v27_127_, v_v26_126_);
v_v29_129_ = lean_uint64_land(v_a2_102_, v_a2_98_);
v_v30_130_ = lean_uint64_lor(v_v29_129_, v_v28_128_);
v_v31_131_ = lean_uint64_shift_right(v_v30_130_, v___x_114_);
v_v32_132_ = lean_uint64_add(v_v31_131_, v_a3_103_);
v_v33_133_ = lean_uint64_add(v_v32_132_, v_a3_99_);
v_v34_134_ = lean_uint64_complement(v_v33_133_);
v_v35_135_ = lean_uint64_land(v_v34_134_, v_v25_125_);
v_v36_136_ = lean_uint64_land(v_a3_103_, v_a3_99_);
v_v37_137_ = lean_uint64_lor(v_v36_136_, v_v35_135_);
v___x_138_ = 0ULL;
v___x_139_ = lean_uint64_shift_right(v_v37_137_, v___x_114_);
v_v38_140_ = lean_uint64_sub(v___x_138_, v___x_139_);
v___x_141_ = 4294968273ULL;
v_v39_142_ = lean_uint64_land(v_v38_140_, v___x_141_);
v_v40_143_ = lean_uint64_add(v_v39_142_, v_v10_109_);
v_v41_144_ = lean_uint64_complement(v_v40_143_);
v_v42_145_ = lean_uint64_land(v_v41_144_, v_v10_109_);
v_v43_146_ = lean_uint64_shift_right(v_v42_145_, v___x_114_);
v_v44_147_ = lean_uint64_add(v_v43_146_, v_v17_117_);
v_v45_148_ = lean_uint64_complement(v_v44_147_);
v_v46_149_ = lean_uint64_land(v_v45_148_, v_v17_117_);
v_v47_150_ = lean_uint64_shift_right(v_v46_149_, v___x_114_);
v_v48_151_ = lean_uint64_add(v_v47_150_, v_v24_124_);
v_v49_152_ = lean_uint64_complement(v_v48_151_);
v_v50_153_ = lean_uint64_land(v_v49_152_, v_v24_124_);
v_v51_154_ = lean_uint64_shift_right(v_v50_153_, v___x_114_);
v_v52_155_ = lean_uint64_add(v_v51_154_, v_v33_133_);
v___x_156_ = 18446744069414583342ULL;
v_v53_157_ = lean_uint64_sub(v___x_156_, v_v40_143_);
v_v54_158_ = lean_uint64_land(v_v53_157_, v_v40_143_);
v_v55_159_ = lean_uint64_shift_right(v_v54_158_, v___x_114_);
v_v56_160_ = lean_uint64_add(v_v55_159_, v_v44_147_);
v_v57_161_ = lean_uint64_complement(v_v56_160_);
v_v58_162_ = lean_uint64_land(v_v57_161_, v_v44_147_);
v_v59_163_ = lean_uint64_shift_right(v_v58_162_, v___x_114_);
v_v60_164_ = lean_uint64_add(v_v59_163_, v_v48_151_);
v_v61_165_ = lean_uint64_complement(v_v60_164_);
v_v62_166_ = lean_uint64_land(v_v61_165_, v_v48_151_);
v_v63_167_ = lean_uint64_shift_right(v_v62_166_, v___x_114_);
v_v64_168_ = lean_uint64_add(v_v63_167_, v_v52_155_);
v_v65_169_ = lean_uint64_complement(v_v64_168_);
v_v66_170_ = lean_uint64_add(v___x_141_, v_v40_143_);
v_v67_171_ = lean_uint64_land(v_v52_155_, v_v65_169_);
v_v68_172_ = lean_uint64_shift_right(v_v67_171_, v___x_114_);
v___x_173_ = 1ULL;
v_v69_174_ = lean_uint64_land(v_v68_172_, v___x_173_);
v_v70_175_ = lean_uint64_xor(v_v52_155_, v_v64_168_);
v_v71_176_ = lean_uint64_xor(v_v69_174_, v___x_173_);
v_v72_177_ = lean_uint64_sub(v___x_138_, v_v71_176_);
v_v73_178_ = lean_uint64_land(v_v70_175_, v_v72_177_);
v_v74_179_ = lean_uint64_xor(v_v64_168_, v_v73_178_);
v_v75_180_ = lean_uint64_xor(v_v48_151_, v_v60_164_);
v_v76_181_ = lean_uint64_land(v_v75_180_, v_v72_177_);
v_v77_182_ = lean_uint64_xor(v_v60_164_, v_v76_181_);
v_v78_183_ = lean_uint64_xor(v_v44_147_, v_v56_160_);
v_v79_184_ = lean_uint64_land(v_v78_183_, v_v72_177_);
v_v80_185_ = lean_uint64_xor(v_v56_160_, v_v79_184_);
v_v81_186_ = lean_uint64_xor(v_v40_143_, v_v66_170_);
v_v82_187_ = lean_uint64_land(v_v81_186_, v_v72_177_);
v_v83_188_ = lean_uint64_xor(v_v66_170_, v_v82_187_);
if (v_isShared_106_ == 0)
{
v___x_190_ = v___x_105_;
goto v_reusejp_189_;
}
else
{
lean_object* v_reuseFailAlloc_191_; 
v_reuseFailAlloc_191_ = lean_alloc_ctor(0, 0, 32);
v___x_190_ = v_reuseFailAlloc_191_;
goto v_reusejp_189_;
}
v_reusejp_189_:
{
lean_ctor_set_uint64(v___x_190_, 0, v_v83_188_);
lean_ctor_set_uint64(v___x_190_, 8, v_v80_185_);
lean_ctor_set_uint64(v___x_190_, 16, v_v77_182_);
lean_ctor_set_uint64(v___x_190_, 24, v_v74_179_);
return v___x_190_;
}
}
}
}
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O3__p1_feAddMaskO3P1___boxed(lean_object* v_a_193_, lean_object* v_b_194_){
_start:
{
lean_object* v_res_195_; 
v_res_195_ = l_RoundTripX64_mask__u64__O3__p1_feAddMaskO3P1(v_a_193_, v_b_194_);
lean_dec_ref(v_a_193_);
return v_res_195_;
}
}
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O3__p1_feSubMaskO3P1(lean_object* v_a_196_, lean_object* v_b_197_){
_start:
{
uint64_t v_a0_198_; uint64_t v_a1_199_; uint64_t v_a2_200_; uint64_t v_a3_201_; uint64_t v_a0_202_; uint64_t v_a1_203_; uint64_t v_a2_204_; uint64_t v_a3_205_; lean_object* v___x_207_; uint8_t v_isShared_208_; uint8_t v_isSharedCheck_267_; 
v_a0_198_ = lean_ctor_get_uint64(v_a_196_, 0);
v_a1_199_ = lean_ctor_get_uint64(v_a_196_, 8);
v_a2_200_ = lean_ctor_get_uint64(v_a_196_, 16);
v_a3_201_ = lean_ctor_get_uint64(v_a_196_, 24);
v_a0_202_ = lean_ctor_get_uint64(v_b_197_, 0);
v_a1_203_ = lean_ctor_get_uint64(v_b_197_, 8);
v_a2_204_ = lean_ctor_get_uint64(v_b_197_, 16);
v_a3_205_ = lean_ctor_get_uint64(v_b_197_, 24);
v_isSharedCheck_267_ = !lean_is_exclusive(v_b_197_);
if (v_isSharedCheck_267_ == 0)
{
v___x_207_ = v_b_197_;
v_isShared_208_ = v_isSharedCheck_267_;
goto v_resetjp_206_;
}
else
{
lean_dec(v_b_197_);
v___x_207_ = lean_box(0);
v_isShared_208_ = v_isSharedCheck_267_;
goto v_resetjp_206_;
}
v_resetjp_206_:
{
uint64_t v_v8_209_; uint64_t v_v9_210_; uint64_t v_v10_211_; uint64_t v_v11_212_; uint64_t v_v12_213_; uint64_t v_v13_214_; uint64_t v___x_215_; uint64_t v___x_216_; uint64_t v___x_217_; uint64_t v_v14_218_; uint64_t v_v15_219_; uint64_t v_v16_220_; uint64_t v_v17_221_; uint64_t v_v18_222_; uint64_t v_v19_223_; uint64_t v_v20_224_; uint64_t v_v21_225_; uint64_t v___x_226_; uint64_t v_v22_227_; uint64_t v_v23_228_; uint64_t v_v24_229_; uint64_t v_v25_230_; uint64_t v_v26_231_; uint64_t v_v27_232_; uint64_t v_v28_233_; uint64_t v_v29_234_; uint64_t v___x_235_; uint64_t v_v30_236_; uint64_t v_v31_237_; uint64_t v_v32_238_; uint64_t v_v33_239_; uint64_t v_v34_240_; uint64_t v_v35_241_; uint64_t v_v36_242_; uint64_t v_v37_243_; uint64_t v___x_244_; uint64_t v_v38_245_; uint64_t v___x_246_; uint64_t v_v39_247_; uint64_t v_v40_248_; uint64_t v_v41_249_; uint64_t v_v42_250_; uint64_t v___x_251_; uint64_t v_v43_252_; uint64_t v_v44_253_; uint64_t v_v45_254_; uint64_t v_v46_255_; uint64_t v___x_256_; uint64_t v_v47_257_; uint64_t v_v48_258_; uint64_t v_v49_259_; uint64_t v_v50_260_; uint64_t v___x_261_; uint64_t v_v51_262_; uint64_t v_v52_263_; lean_object* v___x_265_; 
v_v8_209_ = lean_uint64_sub(v_a0_198_, v_a0_202_);
v_v9_210_ = lean_uint64_complement(v_a0_198_);
v_v10_211_ = lean_uint64_lor(v_a0_202_, v_v9_210_);
v_v11_212_ = lean_uint64_land(v_v10_211_, v_v8_209_);
v_v12_213_ = lean_uint64_land(v_v9_210_, v_a0_202_);
v_v13_214_ = lean_uint64_lor(v_v12_213_, v_v11_212_);
v___x_215_ = 0ULL;
v___x_216_ = 63ULL;
v___x_217_ = lean_uint64_shift_right(v_v13_214_, v___x_216_);
v_v14_218_ = lean_uint64_sub(v___x_215_, v___x_217_);
v_v15_219_ = lean_uint64_sub(v_a1_199_, v_a1_203_);
v_v16_220_ = lean_uint64_add(v_v15_219_, v_v14_218_);
v_v17_221_ = lean_uint64_complement(v_a1_199_);
v_v18_222_ = lean_uint64_lor(v_a1_203_, v_v17_221_);
v_v19_223_ = lean_uint64_land(v_v18_222_, v_v16_220_);
v_v20_224_ = lean_uint64_land(v_v17_221_, v_a1_203_);
v_v21_225_ = lean_uint64_lor(v_v20_224_, v_v19_223_);
v___x_226_ = lean_uint64_shift_right(v_v21_225_, v___x_216_);
v_v22_227_ = lean_uint64_sub(v___x_215_, v___x_226_);
v_v23_228_ = lean_uint64_sub(v_a2_200_, v_a2_204_);
v_v24_229_ = lean_uint64_add(v_v23_228_, v_v22_227_);
v_v25_230_ = lean_uint64_complement(v_a2_200_);
v_v26_231_ = lean_uint64_lor(v_a2_204_, v_v25_230_);
v_v27_232_ = lean_uint64_land(v_v26_231_, v_v24_229_);
v_v28_233_ = lean_uint64_land(v_v25_230_, v_a2_204_);
v_v29_234_ = lean_uint64_lor(v_v28_233_, v_v27_232_);
v___x_235_ = lean_uint64_shift_right(v_v29_234_, v___x_216_);
v_v30_236_ = lean_uint64_sub(v___x_215_, v___x_235_);
v_v31_237_ = lean_uint64_sub(v_a3_201_, v_a3_205_);
v_v32_238_ = lean_uint64_add(v_v31_237_, v_v30_236_);
v_v33_239_ = lean_uint64_complement(v_a3_201_);
v_v34_240_ = lean_uint64_lor(v_a3_205_, v_v33_239_);
v_v35_241_ = lean_uint64_land(v_v34_240_, v_v32_238_);
v_v36_242_ = lean_uint64_land(v_v33_239_, v_a3_205_);
v_v37_243_ = lean_uint64_lor(v_v36_242_, v_v35_241_);
v___x_244_ = lean_uint64_shift_right(v_v37_243_, v___x_216_);
v_v38_245_ = lean_uint64_sub(v___x_215_, v___x_244_);
v___x_246_ = 18446744069414583343ULL;
v_v39_247_ = lean_uint64_land(v___x_246_, v_v38_245_);
v_v40_248_ = lean_uint64_add(v_v39_247_, v_v8_209_);
v_v41_249_ = lean_uint64_complement(v_v8_209_);
v_v42_250_ = lean_uint64_land(v_v41_249_, v_v40_248_);
v___x_251_ = lean_uint64_shift_right(v_v42_250_, v___x_216_);
v_v43_252_ = lean_uint64_sub(v___x_215_, v___x_251_);
v_v44_253_ = lean_uint64_add(v_v43_252_, v_v16_220_);
v_v45_254_ = lean_uint64_complement(v_v16_220_);
v_v46_255_ = lean_uint64_land(v_v45_254_, v_v44_253_);
v___x_256_ = lean_uint64_shift_right(v_v46_255_, v___x_216_);
v_v47_257_ = lean_uint64_sub(v___x_215_, v___x_256_);
v_v48_258_ = lean_uint64_add(v_v47_257_, v_v24_229_);
v_v49_259_ = lean_uint64_complement(v_v24_229_);
v_v50_260_ = lean_uint64_land(v_v49_259_, v_v48_258_);
v___x_261_ = lean_uint64_shift_right(v_v50_260_, v___x_216_);
v_v51_262_ = lean_uint64_sub(v___x_215_, v___x_261_);
v_v52_263_ = lean_uint64_add(v_v51_262_, v_v32_238_);
if (v_isShared_208_ == 0)
{
v___x_265_ = v___x_207_;
goto v_reusejp_264_;
}
else
{
lean_object* v_reuseFailAlloc_266_; 
v_reuseFailAlloc_266_ = lean_alloc_ctor(0, 0, 32);
v___x_265_ = v_reuseFailAlloc_266_;
goto v_reusejp_264_;
}
v_reusejp_264_:
{
lean_ctor_set_uint64(v___x_265_, 0, v_v40_248_);
lean_ctor_set_uint64(v___x_265_, 8, v_v44_253_);
lean_ctor_set_uint64(v___x_265_, 16, v_v48_258_);
lean_ctor_set_uint64(v___x_265_, 24, v_v52_263_);
return v___x_265_;
}
}
}
}
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O3__p1_feSubMaskO3P1___boxed(lean_object* v_a_268_, lean_object* v_b_269_){
_start:
{
lean_object* v_res_270_; 
v_res_270_ = l_RoundTripX64_mask__u64__O3__p1_feSubMaskO3P1(v_a_268_, v_b_269_);
lean_dec_ref(v_a_268_);
return v_res_270_;
}
}
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O3__p1_feChooseMaskO3P1(uint64_t v_m_271_, lean_object* v_a_272_, lean_object* v_b_273_){
_start:
{
uint64_t v_a0_274_; uint64_t v_a1_275_; uint64_t v_a2_276_; uint64_t v_a3_277_; uint64_t v_a0_278_; uint64_t v_a1_279_; uint64_t v_a2_280_; uint64_t v_a3_281_; lean_object* v___x_283_; uint8_t v_isShared_284_; uint8_t v_isSharedCheck_301_; 
v_a0_274_ = lean_ctor_get_uint64(v_a_272_, 0);
v_a1_275_ = lean_ctor_get_uint64(v_a_272_, 8);
v_a2_276_ = lean_ctor_get_uint64(v_a_272_, 16);
v_a3_277_ = lean_ctor_get_uint64(v_a_272_, 24);
v_a0_278_ = lean_ctor_get_uint64(v_b_273_, 0);
v_a1_279_ = lean_ctor_get_uint64(v_b_273_, 8);
v_a2_280_ = lean_ctor_get_uint64(v_b_273_, 16);
v_a3_281_ = lean_ctor_get_uint64(v_b_273_, 24);
v_isSharedCheck_301_ = !lean_is_exclusive(v_b_273_);
if (v_isSharedCheck_301_ == 0)
{
v___x_283_ = v_b_273_;
v_isShared_284_ = v_isSharedCheck_301_;
goto v_resetjp_282_;
}
else
{
lean_dec(v_b_273_);
v___x_283_ = lean_box(0);
v_isShared_284_ = v_isSharedCheck_301_;
goto v_resetjp_282_;
}
v_resetjp_282_:
{
uint64_t v_v9_285_; uint64_t v_v10_286_; uint64_t v_v11_287_; uint64_t v_v12_288_; uint64_t v_v13_289_; uint64_t v_v14_290_; uint64_t v_v15_291_; uint64_t v_v16_292_; uint64_t v_v17_293_; uint64_t v_v18_294_; uint64_t v_v19_295_; uint64_t v_v20_296_; uint64_t v_v21_297_; lean_object* v___x_299_; 
v_v9_285_ = lean_uint64_complement(v_m_271_);
v_v10_286_ = lean_uint64_land(v_a3_281_, v_v9_285_);
v_v11_287_ = lean_uint64_land(v_a3_277_, v_m_271_);
v_v12_288_ = lean_uint64_lor(v_v11_287_, v_v10_286_);
v_v13_289_ = lean_uint64_land(v_a2_280_, v_v9_285_);
v_v14_290_ = lean_uint64_land(v_a2_276_, v_m_271_);
v_v15_291_ = lean_uint64_lor(v_v14_290_, v_v13_289_);
v_v16_292_ = lean_uint64_land(v_a1_279_, v_v9_285_);
v_v17_293_ = lean_uint64_land(v_a1_275_, v_m_271_);
v_v18_294_ = lean_uint64_lor(v_v17_293_, v_v16_292_);
v_v19_295_ = lean_uint64_land(v_a0_278_, v_v9_285_);
v_v20_296_ = lean_uint64_land(v_a0_274_, v_m_271_);
v_v21_297_ = lean_uint64_lor(v_v20_296_, v_v19_295_);
if (v_isShared_284_ == 0)
{
v___x_299_ = v___x_283_;
goto v_reusejp_298_;
}
else
{
lean_object* v_reuseFailAlloc_300_; 
v_reuseFailAlloc_300_ = lean_alloc_ctor(0, 0, 32);
v___x_299_ = v_reuseFailAlloc_300_;
goto v_reusejp_298_;
}
v_reusejp_298_:
{
lean_ctor_set_uint64(v___x_299_, 0, v_v21_297_);
lean_ctor_set_uint64(v___x_299_, 8, v_v18_294_);
lean_ctor_set_uint64(v___x_299_, 16, v_v15_291_);
lean_ctor_set_uint64(v___x_299_, 24, v_v12_288_);
return v___x_299_;
}
}
}
}
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O3__p1_feChooseMaskO3P1___boxed(lean_object* v_m_302_, lean_object* v_a_303_, lean_object* v_b_304_){
_start:
{
uint64_t v_m_boxed_305_; lean_object* v_res_306_; 
v_m_boxed_305_ = lean_unbox_uint64(v_m_302_);
lean_dec_ref(v_m_302_);
v_res_306_ = l_RoundTripX64_mask__u64__O3__p1_feChooseMaskO3P1(v_m_boxed_305_, v_a_303_, v_b_304_);
lean_dec_ref(v_a_303_);
return v_res_306_;
}
}
LEAN_EXPORT uint8_t l_RoundTripX64_mask__u64__O3__p1_feSameMaskO3P1(lean_object* v_a_307_, lean_object* v_b_308_){
_start:
{
uint64_t v_a0_309_; uint64_t v_a1_310_; uint64_t v_a2_311_; uint64_t v_a3_312_; uint64_t v_a0_313_; uint64_t v_a1_314_; uint64_t v_a2_315_; uint64_t v_a3_316_; uint64_t v_v8_317_; uint64_t v___x_318_; uint64_t v___x_319_; uint64_t v___x_320_; uint64_t v___x_321_; uint64_t v___x_322_; uint64_t v___x_323_; uint64_t v___x_324_; uint64_t v___x_325_; uint64_t v_v9_326_; uint64_t v_v10_327_; uint64_t v___x_328_; uint64_t v___x_329_; uint64_t v___x_330_; uint64_t v___x_331_; uint64_t v_v20_332_; uint64_t v___x_333_; uint64_t v___x_334_; uint64_t v___x_335_; uint64_t v___x_336_; uint64_t v___x_337_; uint8_t v___x_338_; 
v_a0_309_ = lean_ctor_get_uint64(v_a_307_, 0);
v_a1_310_ = lean_ctor_get_uint64(v_a_307_, 8);
v_a2_311_ = lean_ctor_get_uint64(v_a_307_, 16);
v_a3_312_ = lean_ctor_get_uint64(v_a_307_, 24);
v_a0_313_ = lean_ctor_get_uint64(v_b_308_, 0);
v_a1_314_ = lean_ctor_get_uint64(v_b_308_, 8);
v_a2_315_ = lean_ctor_get_uint64(v_b_308_, 16);
v_a3_316_ = lean_ctor_get_uint64(v_b_308_, 24);
v_v8_317_ = lean_uint64_sub(v_a0_309_, v_a0_313_);
v___x_318_ = 1ULL;
v___x_319_ = lean_uint64_complement(v_v8_317_);
v___x_320_ = lean_uint64_land(v___x_319_, v___x_318_);
v___x_321_ = lean_uint64_lor(v___x_319_, v___x_318_);
v___x_322_ = lean_uint64_sub(v_v8_317_, v___x_318_);
v___x_323_ = lean_uint64_land(v___x_321_, v___x_322_);
v___x_324_ = lean_uint64_lor(v___x_320_, v___x_323_);
v___x_325_ = 63ULL;
v_v9_326_ = lean_uint64_shift_right(v___x_324_, v___x_325_);
v_v10_327_ = lean_uint64_sub(v_a1_310_, v_a1_314_);
v___x_328_ = lean_uint64_complement(v_v10_327_);
v___x_329_ = lean_uint64_land(v___x_328_, v___x_318_);
v___x_330_ = lean_uint64_lor(v___x_328_, v___x_318_);
v___x_331_ = lean_uint64_sub(v_v10_327_, v___x_318_);
v_v20_332_ = lean_uint64_sub(v_a2_311_, v_a2_315_);
v___x_333_ = lean_uint64_complement(v_v20_332_);
v___x_334_ = lean_uint64_land(v___x_333_, v___x_318_);
v___x_335_ = lean_uint64_lor(v___x_333_, v___x_318_);
v___x_336_ = lean_uint64_sub(v_v20_332_, v___x_318_);
v___x_337_ = 0ULL;
v___x_338_ = lean_uint64_dec_eq(v_v9_326_, v___x_337_);
if (v___x_338_ == 0)
{
uint64_t v___x_339_; uint64_t v___x_340_; uint64_t v_v17_341_; uint8_t v___x_342_; 
v___x_339_ = lean_uint64_land(v___x_330_, v___x_331_);
v___x_340_ = lean_uint64_lor(v___x_329_, v___x_339_);
v_v17_341_ = lean_uint64_shift_right(v___x_340_, v___x_325_);
v___x_342_ = lean_uint64_dec_eq(v_v17_341_, v___x_337_);
if (v___x_342_ == 0)
{
uint64_t v___x_343_; uint64_t v___x_344_; uint64_t v_v27_345_; uint8_t v___x_346_; 
v___x_343_ = lean_uint64_land(v___x_335_, v___x_336_);
v___x_344_ = lean_uint64_lor(v___x_334_, v___x_343_);
v_v27_345_ = lean_uint64_shift_right(v___x_344_, v___x_325_);
v___x_346_ = lean_uint64_dec_eq(v_v27_345_, v___x_337_);
if (v___x_346_ == 0)
{
uint64_t v_v30_347_; uint64_t v___x_348_; uint64_t v___x_349_; uint64_t v___x_350_; uint64_t v___x_351_; uint64_t v___x_352_; uint64_t v___x_353_; uint64_t v_v37_354_; uint64_t v___x_355_; uint64_t v_v40_356_; uint64_t v_v41_357_; uint64_t v___x_358_; uint8_t v___x_359_; 
v_v30_347_ = lean_uint64_sub(v_a3_312_, v_a3_316_);
v___x_348_ = lean_uint64_complement(v_v30_347_);
v___x_349_ = lean_uint64_land(v___x_348_, v___x_318_);
v___x_350_ = lean_uint64_lor(v___x_348_, v___x_318_);
v___x_351_ = lean_uint64_sub(v_v30_347_, v___x_318_);
v___x_352_ = lean_uint64_land(v___x_350_, v___x_351_);
v___x_353_ = lean_uint64_lor(v___x_349_, v___x_352_);
v_v37_354_ = lean_uint64_shift_right(v___x_353_, v___x_325_);
v___x_355_ = 18446744073709551360ULL;
v_v40_356_ = lean_uint64_land(v_a3_316_, v___x_355_);
v_v41_357_ = lean_uint64_lor(v_v40_356_, v_v37_354_);
v___x_358_ = lean_uint64_land(v_v41_357_, v___x_318_);
v___x_359_ = lean_uint64_dec_eq(v___x_358_, v___x_337_);
if (v___x_359_ == 0)
{
uint8_t v___x_360_; 
v___x_360_ = 1;
return v___x_360_;
}
else
{
return v___x_346_;
}
}
else
{
return v___x_342_;
}
}
else
{
return v___x_338_;
}
}
else
{
uint8_t v___x_361_; 
v___x_361_ = 0;
return v___x_361_;
}
}
}
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O3__p1_feSameMaskO3P1___boxed(lean_object* v_a_362_, lean_object* v_b_363_){
_start:
{
uint8_t v_res_364_; lean_object* v_r_365_; 
v_res_364_ = l_RoundTripX64_mask__u64__O3__p1_feSameMaskO3P1(v_a_362_, v_b_363_);
lean_dec_ref(v_b_363_);
lean_dec_ref(v_a_362_);
v_r_365_ = lean_box(v_res_364_);
return v_r_365_;
}
}
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O3__p1_feMulMaskO3P1(lean_object* v_a_366_, lean_object* v_b_367_){
_start:
{
uint64_t v_a0_368_; uint64_t v_a1_369_; uint64_t v_a2_370_; uint64_t v_a3_371_; uint64_t v_a0_372_; uint64_t v_a1_373_; uint64_t v_a2_374_; uint64_t v_a3_375_; lean_object* v___x_377_; uint8_t v_isShared_378_; uint8_t v_isSharedCheck_1074_; 
v_a0_368_ = lean_ctor_get_uint64(v_a_366_, 0);
v_a1_369_ = lean_ctor_get_uint64(v_a_366_, 8);
v_a2_370_ = lean_ctor_get_uint64(v_a_366_, 16);
v_a3_371_ = lean_ctor_get_uint64(v_a_366_, 24);
v_a0_372_ = lean_ctor_get_uint64(v_b_367_, 0);
v_a1_373_ = lean_ctor_get_uint64(v_b_367_, 8);
v_a2_374_ = lean_ctor_get_uint64(v_b_367_, 16);
v_a3_375_ = lean_ctor_get_uint64(v_b_367_, 24);
v_isSharedCheck_1074_ = !lean_is_exclusive(v_b_367_);
if (v_isSharedCheck_1074_ == 0)
{
v___x_377_ = v_b_367_;
v_isShared_378_ = v_isSharedCheck_1074_;
goto v_resetjp_376_;
}
else
{
lean_dec(v_b_367_);
v___x_377_ = lean_box(0);
v_isShared_378_ = v_isSharedCheck_1074_;
goto v_resetjp_376_;
}
v_resetjp_376_:
{
uint64_t v___x_379_; uint64_t v_v8_380_; uint64_t v___x_381_; uint64_t v_v9_382_; uint64_t v_v10_383_; uint64_t v_v11_384_; uint64_t v_v12_385_; uint64_t v_v13_386_; uint64_t v_v14_387_; uint64_t v_v15_388_; uint64_t v_v16_389_; uint64_t v_v17_390_; uint64_t v_v18_391_; uint64_t v_v19_392_; uint64_t v_v20_393_; uint64_t v_v21_394_; uint64_t v_v22_395_; uint64_t v_v23_396_; uint64_t v_v24_397_; uint64_t v_v25_398_; uint64_t v_v26_399_; uint64_t v_v27_400_; uint64_t v_v28_401_; uint64_t v_v29_402_; uint64_t v_v30_403_; uint64_t v_v31_404_; uint64_t v_v32_405_; uint64_t v_v33_406_; uint64_t v_v34_407_; uint64_t v_v35_408_; uint64_t v_v36_409_; uint64_t v_v37_410_; uint64_t v_v38_411_; uint64_t v_v39_412_; uint64_t v_v40_413_; uint64_t v_v41_414_; uint64_t v_v42_415_; uint64_t v_v43_416_; uint64_t v_v44_417_; uint64_t v_v45_418_; uint64_t v_v46_419_; uint64_t v_v47_420_; uint64_t v_v48_421_; uint64_t v_v49_422_; uint64_t v_v50_423_; uint64_t v_v51_424_; uint64_t v_v52_425_; uint64_t v_v53_426_; uint64_t v_v54_427_; uint64_t v_v55_428_; uint64_t v_v56_429_; uint64_t v_v57_430_; uint64_t v_v58_431_; uint64_t v_v59_432_; uint64_t v_v60_433_; uint64_t v_v61_434_; uint64_t v_v62_435_; uint64_t v_v63_436_; uint64_t v_v64_437_; uint64_t v_v65_438_; uint64_t v_v66_439_; uint64_t v___x_440_; uint64_t v_v67_441_; uint64_t v_v68_442_; uint64_t v_v69_443_; uint64_t v_v70_444_; uint64_t v_v71_445_; uint64_t v_v72_446_; uint64_t v_v73_447_; uint64_t v_v74_448_; uint64_t v_v75_449_; uint64_t v_v76_450_; uint64_t v_v77_451_; uint64_t v_v78_452_; uint64_t v_v79_453_; uint64_t v_v80_454_; uint64_t v_v81_455_; uint64_t v_v82_456_; uint64_t v_v83_457_; uint64_t v_v84_458_; uint64_t v_v85_459_; uint64_t v_v86_460_; uint64_t v_v87_461_; uint64_t v_v88_462_; uint64_t v_v89_463_; uint64_t v_v90_464_; uint64_t v_v91_465_; uint64_t v_v92_466_; uint64_t v_v93_467_; uint64_t v_v94_468_; uint64_t v_v95_469_; uint64_t v_v96_470_; uint64_t v_v97_471_; uint64_t v_v98_472_; uint64_t v_v99_473_; uint64_t v_v100_474_; uint64_t v_v101_475_; uint64_t v_v102_476_; uint64_t v_v103_477_; uint64_t v_v104_478_; uint64_t v_v105_479_; uint64_t v_v106_480_; uint64_t v_v107_481_; uint64_t v_v108_482_; uint64_t v_v109_483_; uint64_t v_v110_484_; uint64_t v_v111_485_; uint64_t v_v112_486_; uint64_t v_v113_487_; uint64_t v_v114_488_; uint64_t v_v115_489_; uint64_t v_v116_490_; uint64_t v_v117_491_; uint64_t v_v118_492_; uint64_t v_v119_493_; uint64_t v_v120_494_; uint64_t v_v121_495_; uint64_t v_v122_496_; uint64_t v_v123_497_; uint64_t v_v124_498_; uint64_t v_v125_499_; uint64_t v_v126_500_; uint64_t v_v127_501_; uint64_t v_v128_502_; uint64_t v_v129_503_; uint64_t v_v130_504_; uint64_t v_v131_505_; uint64_t v_v132_506_; uint64_t v_v133_507_; uint64_t v_v134_508_; uint64_t v_v135_509_; uint64_t v_v136_510_; uint64_t v_v137_511_; uint64_t v_v138_512_; uint64_t v_v139_513_; uint64_t v_v140_514_; uint64_t v_v141_515_; uint64_t v_v142_516_; uint64_t v_v143_517_; uint64_t v_v144_518_; uint64_t v_v145_519_; uint64_t v_v146_520_; uint64_t v_v147_521_; uint64_t v_v148_522_; uint64_t v_v149_523_; uint64_t v_v150_524_; uint64_t v_v151_525_; uint64_t v_v152_526_; uint64_t v_v153_527_; uint64_t v_v154_528_; uint64_t v_v155_529_; uint64_t v_v156_530_; uint64_t v_v157_531_; uint64_t v_v158_532_; uint64_t v_v159_533_; uint64_t v_v160_534_; uint64_t v_v161_535_; uint64_t v_v162_536_; uint64_t v_v163_537_; uint64_t v_v164_538_; uint64_t v_v165_539_; uint64_t v_v166_540_; uint64_t v_v167_541_; uint64_t v_v168_542_; uint64_t v_v169_543_; uint64_t v_v170_544_; uint64_t v_v171_545_; uint64_t v_v172_546_; uint64_t v_v173_547_; uint64_t v_v174_548_; uint64_t v_v175_549_; uint64_t v_v176_550_; uint64_t v_v177_551_; uint64_t v_v178_552_; uint64_t v_v179_553_; uint64_t v_v180_554_; uint64_t v_v181_555_; uint64_t v_v182_556_; uint64_t v_v183_557_; uint64_t v_v184_558_; uint64_t v_v185_559_; uint64_t v_v186_560_; uint64_t v_v187_561_; uint64_t v_v188_562_; uint64_t v_v189_563_; uint64_t v_v190_564_; uint64_t v_v191_565_; uint64_t v_v192_566_; uint64_t v_v193_567_; uint64_t v_v194_568_; uint64_t v_v195_569_; uint64_t v_v196_570_; uint64_t v_v197_571_; uint64_t v_v198_572_; uint64_t v_v199_573_; uint64_t v_v200_574_; uint64_t v_v201_575_; uint64_t v_v202_576_; uint64_t v_v203_577_; uint64_t v_v204_578_; uint64_t v_v205_579_; uint64_t v_v206_580_; uint64_t v_v207_581_; uint64_t v_v208_582_; uint64_t v_v209_583_; uint64_t v_v210_584_; uint64_t v_v211_585_; uint64_t v_v212_586_; uint64_t v_v213_587_; uint64_t v_v214_588_; uint64_t v_v215_589_; uint64_t v_v216_590_; uint64_t v_v217_591_; uint64_t v_v218_592_; uint64_t v_v219_593_; uint64_t v_v220_594_; uint64_t v_v221_595_; uint64_t v_v222_596_; uint64_t v_v223_597_; uint64_t v_v224_598_; uint64_t v_v225_599_; uint64_t v_v226_600_; uint64_t v_v227_601_; uint64_t v_v228_602_; uint64_t v_v229_603_; uint64_t v_v230_604_; uint64_t v_v231_605_; uint64_t v_v232_606_; uint64_t v_v233_607_; uint64_t v_v234_608_; uint64_t v_v235_609_; uint64_t v_v236_610_; uint64_t v_v237_611_; uint64_t v_v238_612_; uint64_t v_v239_613_; uint64_t v_v240_614_; uint64_t v_v241_615_; uint64_t v_v242_616_; uint64_t v_v243_617_; uint64_t v_v244_618_; uint64_t v_v245_619_; uint64_t v_v246_620_; uint64_t v_v247_621_; uint64_t v_v248_622_; uint64_t v_v249_623_; uint64_t v_v250_624_; uint64_t v_v251_625_; uint64_t v_v252_626_; uint64_t v_v253_627_; uint64_t v_v254_628_; uint64_t v_v255_629_; uint64_t v_v256_630_; uint64_t v_v257_631_; uint64_t v_v258_632_; uint64_t v_v259_633_; uint64_t v_v260_634_; uint64_t v_v261_635_; uint64_t v_v262_636_; uint64_t v_v263_637_; uint64_t v_v264_638_; uint64_t v_v265_639_; uint64_t v_v266_640_; uint64_t v_v267_641_; uint64_t v_v268_642_; uint64_t v_v269_643_; uint64_t v_v270_644_; uint64_t v_v271_645_; uint64_t v_v272_646_; uint64_t v_v273_647_; uint64_t v_v274_648_; uint64_t v_v275_649_; uint64_t v_v276_650_; uint64_t v_v277_651_; uint64_t v_v278_652_; uint64_t v_v279_653_; uint64_t v_v280_654_; uint64_t v_v281_655_; uint64_t v_v282_656_; uint64_t v_v283_657_; uint64_t v_v284_658_; uint64_t v_v285_659_; uint64_t v_v286_660_; uint64_t v_v287_661_; uint64_t v_v288_662_; uint64_t v_v289_663_; uint64_t v_v290_664_; uint64_t v_v291_665_; uint64_t v_v292_666_; uint64_t v_v293_667_; uint64_t v_v294_668_; uint64_t v_v295_669_; uint64_t v_v296_670_; uint64_t v_v297_671_; uint64_t v_v298_672_; uint64_t v_v299_673_; uint64_t v_v300_674_; uint64_t v_v301_675_; uint64_t v_v302_676_; uint64_t v_v303_677_; uint64_t v_v304_678_; uint64_t v_v305_679_; uint64_t v_v306_680_; uint64_t v_v307_681_; uint64_t v_v308_682_; uint64_t v_v309_683_; uint64_t v_v310_684_; uint64_t v_v311_685_; uint64_t v_v312_686_; uint64_t v_v313_687_; uint64_t v_v314_688_; uint64_t v_v315_689_; uint64_t v_v316_690_; uint64_t v_v317_691_; uint64_t v_v318_692_; uint64_t v_v319_693_; uint64_t v_v320_694_; uint64_t v_v321_695_; uint64_t v_v322_696_; uint64_t v_v323_697_; uint64_t v_v324_698_; uint64_t v_v325_699_; uint64_t v_v326_700_; uint64_t v_v327_701_; uint64_t v_v328_702_; uint64_t v_v329_703_; uint64_t v_v330_704_; uint64_t v_v331_705_; uint64_t v_v332_706_; uint64_t v_v333_707_; uint64_t v_v334_708_; uint64_t v_v335_709_; uint64_t v_v336_710_; uint64_t v___x_711_; uint64_t v_v337_712_; uint64_t v_v338_713_; uint64_t v_v339_714_; uint64_t v_v340_715_; uint64_t v_v341_716_; uint64_t v_v342_717_; uint64_t v_v343_718_; uint64_t v_v344_719_; uint64_t v_v345_720_; uint64_t v_v346_721_; uint64_t v_v347_722_; uint64_t v_v348_723_; uint64_t v_v349_724_; uint64_t v_v350_725_; uint64_t v_v351_726_; uint64_t v_v352_727_; uint64_t v_v353_728_; uint64_t v_v354_729_; uint64_t v_v355_730_; uint64_t v_v356_731_; uint64_t v_v357_732_; uint64_t v_v358_733_; uint64_t v_v359_734_; uint64_t v_v360_735_; uint64_t v_v361_736_; uint64_t v_v362_737_; uint64_t v_v363_738_; uint64_t v_v364_739_; uint64_t v_v365_740_; uint64_t v_v366_741_; uint64_t v_v367_742_; uint64_t v_v368_743_; uint64_t v_v369_744_; uint64_t v_v370_745_; uint64_t v_v371_746_; uint64_t v_v372_747_; uint64_t v_v373_748_; uint64_t v_v374_749_; uint64_t v_v375_750_; uint64_t v_v376_751_; uint64_t v_v377_752_; uint64_t v_v378_753_; uint64_t v_v379_754_; uint64_t v_v380_755_; uint64_t v_v381_756_; uint64_t v_v382_757_; uint64_t v_v383_758_; uint64_t v_v384_759_; uint64_t v_v385_760_; uint64_t v_v386_761_; uint64_t v_v387_762_; uint64_t v_v388_763_; uint64_t v_v389_764_; uint64_t v_v390_765_; uint64_t v_v391_766_; uint64_t v_v392_767_; uint64_t v_v393_768_; uint64_t v_v394_769_; uint64_t v_v395_770_; uint64_t v_v396_771_; uint64_t v_v397_772_; uint64_t v_v398_773_; uint64_t v_v399_774_; uint64_t v_v400_775_; uint64_t v_v401_776_; uint64_t v_v402_777_; uint64_t v_v403_778_; uint64_t v_v404_779_; uint64_t v_v405_780_; uint64_t v_v406_781_; uint64_t v_v407_782_; uint64_t v_v408_783_; uint64_t v_v409_784_; uint64_t v_v410_785_; uint64_t v_v411_786_; uint64_t v_v412_787_; uint64_t v_v413_788_; uint64_t v_v414_789_; uint64_t v_v415_790_; uint64_t v_v416_791_; uint64_t v_v417_792_; uint64_t v_v418_793_; uint64_t v_v419_794_; uint64_t v_v420_795_; uint64_t v_v421_796_; uint64_t v_v422_797_; uint64_t v_v423_798_; uint64_t v_v424_799_; uint64_t v_v425_800_; uint64_t v_v426_801_; uint64_t v_v427_802_; uint64_t v_v428_803_; uint64_t v_v429_804_; uint64_t v_v430_805_; uint64_t v_v431_806_; uint64_t v_v432_807_; uint64_t v_v433_808_; uint64_t v_v434_809_; uint64_t v_v435_810_; uint64_t v_v436_811_; uint64_t v_v437_812_; uint64_t v_v438_813_; uint64_t v_v439_814_; uint64_t v_v440_815_; uint64_t v_v441_816_; uint64_t v_v442_817_; uint64_t v_v443_818_; uint64_t v_v444_819_; uint64_t v_v445_820_; uint64_t v_v446_821_; uint64_t v_v447_822_; uint64_t v_v448_823_; uint64_t v_v449_824_; uint64_t v_v450_825_; uint64_t v_v451_826_; uint64_t v_v452_827_; uint64_t v_v453_828_; uint64_t v_v454_829_; uint64_t v_v455_830_; uint64_t v_v456_831_; uint64_t v_v457_832_; uint64_t v_v458_833_; uint64_t v_v459_834_; uint64_t v_v460_835_; uint64_t v_v461_836_; uint64_t v_v462_837_; uint64_t v_v463_838_; uint64_t v_v464_839_; uint64_t v_v465_840_; uint64_t v_v466_841_; uint64_t v_v467_842_; uint64_t v_v468_843_; uint64_t v_v469_844_; uint64_t v_v470_845_; uint64_t v_v471_846_; uint64_t v_v472_847_; uint64_t v_v473_848_; uint64_t v_v474_849_; uint64_t v_v475_850_; uint64_t v_v476_851_; uint64_t v_v477_852_; uint64_t v_v478_853_; uint64_t v_v479_854_; uint64_t v_v480_855_; uint64_t v_v481_856_; uint64_t v_v482_857_; uint64_t v_v483_858_; uint64_t v_v484_859_; uint64_t v_v485_860_; uint64_t v_v486_861_; uint64_t v_v487_862_; uint64_t v_v488_863_; uint64_t v_v489_864_; uint64_t v_v490_865_; uint64_t v_v491_866_; uint64_t v_v492_867_; uint64_t v_v493_868_; uint64_t v_v494_869_; uint64_t v_v495_870_; uint64_t v_v496_871_; uint64_t v_v497_872_; uint64_t v_v498_873_; uint64_t v_v499_874_; uint64_t v_v500_875_; uint64_t v_v501_876_; uint64_t v_v502_877_; uint64_t v_v503_878_; uint64_t v_v504_879_; uint64_t v_v505_880_; uint64_t v_v506_881_; uint64_t v_v507_882_; uint64_t v_v508_883_; uint64_t v_v509_884_; uint64_t v_v510_885_; uint64_t v_v511_886_; uint64_t v_v512_887_; uint64_t v_v513_888_; uint64_t v_v514_889_; uint64_t v_v515_890_; uint64_t v_v516_891_; uint64_t v_v517_892_; uint64_t v_v518_893_; uint64_t v_v519_894_; uint64_t v_v520_895_; uint64_t v_v521_896_; uint64_t v_v522_897_; uint64_t v_v523_898_; uint64_t v_v524_899_; uint64_t v_v525_900_; uint64_t v_v526_901_; uint64_t v_v527_902_; uint64_t v_v528_903_; uint64_t v_v529_904_; uint64_t v_v530_905_; uint64_t v_v531_906_; uint64_t v_v532_907_; uint64_t v_v533_908_; uint64_t v_v534_909_; uint64_t v_v535_910_; uint64_t v_v536_911_; uint64_t v_v537_912_; uint64_t v_v538_913_; uint64_t v_v539_914_; uint64_t v_v540_915_; uint64_t v_v541_916_; uint64_t v_v542_917_; uint64_t v_v543_918_; uint64_t v_v544_919_; uint64_t v_v545_920_; uint64_t v_v546_921_; uint64_t v_v547_922_; uint64_t v_v548_923_; uint64_t v_v549_924_; uint64_t v_v550_925_; uint64_t v_v551_926_; uint64_t v_v552_927_; uint64_t v_v553_928_; uint64_t v_v554_929_; uint64_t v_v555_930_; uint64_t v_v556_931_; uint64_t v_v557_932_; uint64_t v_v558_933_; uint64_t v_v559_934_; uint64_t v_v560_935_; uint64_t v_v561_936_; uint64_t v_v562_937_; uint64_t v_v563_938_; uint64_t v_v564_939_; uint64_t v_v565_940_; uint64_t v_v566_941_; uint64_t v_v567_942_; uint64_t v_v568_943_; uint64_t v_v569_944_; uint64_t v_v570_945_; uint64_t v_v571_946_; uint64_t v_v572_947_; uint64_t v_v573_948_; uint64_t v_v574_949_; uint64_t v_v575_950_; uint64_t v_v576_951_; uint64_t v_v577_952_; uint64_t v_v578_953_; uint64_t v_v579_954_; uint64_t v_v580_955_; uint64_t v_v581_956_; uint64_t v_v582_957_; uint64_t v_v583_958_; uint64_t v_v584_959_; uint64_t v_v585_960_; uint64_t v_v586_961_; uint64_t v_v587_962_; uint64_t v_v588_963_; uint64_t v_v589_964_; uint64_t v_v590_965_; uint64_t v_v591_966_; uint64_t v_v592_967_; uint64_t v_v593_968_; uint64_t v_v594_969_; uint64_t v_v595_970_; uint64_t v_v596_971_; uint64_t v_v597_972_; uint64_t v_v598_973_; uint64_t v_v599_974_; uint64_t v_v600_975_; uint64_t v_v601_976_; uint64_t v_v602_977_; uint64_t v_v603_978_; uint64_t v_v604_979_; uint64_t v_v605_980_; uint64_t v_v606_981_; uint64_t v_v607_982_; uint64_t v_v608_983_; uint64_t v_v609_984_; uint64_t v_v610_985_; uint64_t v_v611_986_; uint64_t v_v612_987_; uint64_t v_v613_988_; uint64_t v_v614_989_; uint64_t v_v615_990_; uint64_t v_v616_991_; uint64_t v_v618_992_; uint64_t v_v619_993_; uint64_t v_v620_994_; uint64_t v_v621_995_; uint64_t v_v622_996_; uint64_t v_v623_997_; uint64_t v_v624_998_; uint64_t v_v625_999_; uint64_t v_v626_1000_; uint64_t v_v627_1001_; uint64_t v_v628_1002_; uint64_t v_v629_1003_; uint64_t v_v630_1004_; uint64_t v_v631_1005_; uint64_t v_v632_1006_; uint64_t v_v633_1007_; uint64_t v_v634_1008_; uint64_t v_v635_1009_; uint64_t v_v636_1010_; uint64_t v_v637_1011_; uint64_t v_v638_1012_; uint64_t v_v639_1013_; uint64_t v_v640_1014_; uint64_t v_v641_1015_; uint64_t v_v642_1016_; uint64_t v_v643_1017_; uint64_t v_v644_1018_; uint64_t v_v645_1019_; uint64_t v___x_1020_; uint64_t v___x_1021_; uint64_t v_v646_1022_; uint64_t v___x_1023_; uint64_t v_v647_1024_; uint64_t v_v648_1025_; uint64_t v_v649_1026_; uint64_t v_v650_1027_; uint64_t v_v651_1028_; uint64_t v_v652_1029_; uint64_t v_v653_1030_; uint64_t v_v654_1031_; uint64_t v_v655_1032_; uint64_t v_v656_1033_; uint64_t v_v657_1034_; uint64_t v_v658_1035_; uint64_t v_v659_1036_; uint64_t v_v660_1037_; uint64_t v___x_1038_; uint64_t v_v661_1039_; uint64_t v_v662_1040_; uint64_t v_v663_1041_; uint64_t v_v664_1042_; uint64_t v_v665_1043_; uint64_t v_v666_1044_; uint64_t v_v667_1045_; uint64_t v_v668_1046_; uint64_t v_v669_1047_; uint64_t v_v670_1048_; uint64_t v_v671_1049_; uint64_t v_v672_1050_; uint64_t v_v673_1051_; uint64_t v_v674_1052_; uint64_t v_v675_1053_; uint64_t v_v676_1054_; uint64_t v___x_1055_; uint64_t v_v677_1056_; uint64_t v_v678_1057_; uint64_t v_v679_1058_; uint64_t v_v680_1059_; uint64_t v_v681_1060_; uint64_t v_v682_1061_; uint64_t v_v683_1062_; uint64_t v_v684_1063_; uint64_t v_v685_1064_; uint64_t v_v686_1065_; uint64_t v_v687_1066_; uint64_t v_v688_1067_; uint64_t v_v689_1068_; uint64_t v_v690_1069_; uint64_t v_v691_1070_; lean_object* v___x_1072_; 
v___x_379_ = 4294967295ULL;
v_v8_380_ = lean_uint64_land(v_a0_372_, v___x_379_);
v___x_381_ = 32ULL;
v_v9_382_ = lean_uint64_shift_right(v_a0_368_, v___x_381_);
v_v10_383_ = lean_uint64_shift_right(v_a0_372_, v___x_381_);
v_v11_384_ = lean_uint64_land(v_a0_368_, v___x_379_);
v_v12_385_ = lean_uint64_mul(v_v10_383_, v_v11_384_);
v_v13_386_ = lean_uint64_land(v_v12_385_, v___x_379_);
v_v14_387_ = lean_uint64_mul(v_v8_380_, v_v11_384_);
v_v15_388_ = lean_uint64_shift_right(v_v14_387_, v___x_381_);
v_v16_389_ = lean_uint64_add(v_v15_388_, v_v13_386_);
v_v17_390_ = lean_uint64_mul(v_v8_380_, v_v9_382_);
v_v18_391_ = lean_uint64_land(v_v17_390_, v___x_379_);
v_v19_392_ = lean_uint64_add(v_v16_389_, v_v18_391_);
v_v20_393_ = lean_uint64_shift_right(v_v12_385_, v___x_381_);
v_v21_394_ = lean_uint64_mul(v_v10_383_, v_v9_382_);
v_v22_395_ = lean_uint64_add(v_v21_394_, v_v20_393_);
v_v23_396_ = lean_uint64_shift_right(v_v17_390_, v___x_381_);
v_v24_397_ = lean_uint64_add(v_v22_395_, v_v23_396_);
v_v25_398_ = lean_uint64_shift_right(v_v19_392_, v___x_381_);
v_v26_399_ = lean_uint64_add(v_v24_397_, v_v25_398_);
v_v27_400_ = lean_uint64_land(v_a1_373_, v___x_379_);
v_v28_401_ = lean_uint64_shift_right(v_a1_373_, v___x_381_);
v_v29_402_ = lean_uint64_mul(v_v28_401_, v_v11_384_);
v_v30_403_ = lean_uint64_mul(v_v27_400_, v_v11_384_);
v_v31_404_ = lean_uint64_shift_right(v_v30_403_, v___x_381_);
v_v32_405_ = lean_uint64_land(v_v29_402_, v___x_379_);
v_v33_406_ = lean_uint64_add(v_v31_404_, v_v32_405_);
v_v34_407_ = lean_uint64_mul(v_v27_400_, v_v9_382_);
v_v35_408_ = lean_uint64_land(v_v34_407_, v___x_379_);
v_v36_409_ = lean_uint64_add(v_v33_406_, v_v35_408_);
v_v37_410_ = lean_uint64_land(v_a1_369_, v___x_379_);
v_v38_411_ = lean_uint64_mul(v_v10_383_, v_v37_410_);
v_v39_412_ = lean_uint64_mul(v_v8_380_, v_v37_410_);
v_v40_413_ = lean_uint64_shift_right(v_v39_412_, v___x_381_);
v_v41_414_ = lean_uint64_land(v_v38_411_, v___x_379_);
v_v42_415_ = lean_uint64_add(v_v40_413_, v_v41_414_);
v_v43_416_ = lean_uint64_shift_right(v_a1_369_, v___x_381_);
v_v44_417_ = lean_uint64_mul(v_v8_380_, v_v43_416_);
v_v45_418_ = lean_uint64_land(v_v44_417_, v___x_379_);
v_v46_419_ = lean_uint64_add(v_v42_415_, v_v45_418_);
v_v47_420_ = lean_uint64_land(v_v30_403_, v___x_379_);
v_v48_421_ = lean_uint64_land(v_v39_412_, v___x_379_);
v_v49_422_ = lean_uint64_shift_left(v_v36_409_, v___x_381_);
v_v50_423_ = lean_uint64_lor(v_v47_420_, v_v49_422_);
v_v51_424_ = lean_uint64_add(v_v50_423_, v_v26_399_);
v_v52_425_ = lean_uint64_shift_left(v_v46_419_, v___x_381_);
v_v53_426_ = lean_uint64_lor(v_v51_424_, v_v52_425_);
v_v54_427_ = lean_uint64_lor(v_v48_421_, v_v52_425_);
v_v55_428_ = lean_uint64_add(v_v54_427_, v_v51_424_);
v_v56_429_ = lean_uint64_complement(v_v55_428_);
v_v57_430_ = lean_uint64_land(v_v56_429_, v_v53_426_);
v_v58_431_ = lean_uint64_land(v_v52_425_, v_v51_424_);
v_v59_432_ = lean_uint64_lor(v_v58_431_, v_v57_430_);
v_v60_433_ = lean_uint64_shift_right(v_v38_411_, v___x_381_);
v_v61_434_ = lean_uint64_mul(v_v10_383_, v_v43_416_);
v_v62_435_ = lean_uint64_add(v_v61_434_, v_v60_433_);
v_v63_436_ = lean_uint64_shift_right(v_v44_417_, v___x_381_);
v_v64_437_ = lean_uint64_add(v_v62_435_, v_v63_436_);
v_v65_438_ = lean_uint64_shift_right(v_v46_419_, v___x_381_);
v_v66_439_ = lean_uint64_add(v_v64_437_, v_v65_438_);
v___x_440_ = 63ULL;
v_v67_441_ = lean_uint64_shift_right(v_v59_432_, v___x_440_);
v_v68_442_ = lean_uint64_add(v_v66_439_, v_v67_441_);
v_v69_443_ = lean_uint64_lor(v_v26_399_, v_v49_422_);
v_v70_444_ = lean_uint64_complement(v_v51_424_);
v_v71_445_ = lean_uint64_land(v_v70_444_, v_v69_443_);
v_v72_446_ = lean_uint64_land(v_v49_422_, v_v26_399_);
v_v73_447_ = lean_uint64_lor(v_v72_446_, v_v71_445_);
v_v74_448_ = lean_uint64_shift_right(v_v29_402_, v___x_381_);
v_v75_449_ = lean_uint64_mul(v_v28_401_, v_v9_382_);
v_v76_450_ = lean_uint64_add(v_v75_449_, v_v74_448_);
v_v77_451_ = lean_uint64_shift_right(v_v34_407_, v___x_381_);
v_v78_452_ = lean_uint64_add(v_v76_450_, v_v77_451_);
v_v79_453_ = lean_uint64_shift_right(v_v36_409_, v___x_381_);
v_v80_454_ = lean_uint64_add(v_v78_452_, v_v79_453_);
v_v81_455_ = lean_uint64_shift_right(v_v73_447_, v___x_440_);
v_v82_456_ = lean_uint64_add(v_v80_454_, v_v81_455_);
v_v83_457_ = lean_uint64_land(v_a2_374_, v___x_379_);
v_v84_458_ = lean_uint64_shift_right(v_a2_374_, v___x_381_);
v_v85_459_ = lean_uint64_mul(v_v84_458_, v_v11_384_);
v_v86_460_ = lean_uint64_mul(v_v83_457_, v_v11_384_);
v_v87_461_ = lean_uint64_shift_right(v_v86_460_, v___x_381_);
v_v88_462_ = lean_uint64_land(v_v85_459_, v___x_379_);
v_v89_463_ = lean_uint64_add(v_v87_461_, v_v88_462_);
v_v90_464_ = lean_uint64_mul(v_v83_457_, v_v9_382_);
v_v91_465_ = lean_uint64_land(v_v90_464_, v___x_379_);
v_v92_466_ = lean_uint64_add(v_v89_463_, v_v91_465_);
v_v93_467_ = lean_uint64_mul(v_v28_401_, v_v37_410_);
v_v94_468_ = lean_uint64_mul(v_v27_400_, v_v37_410_);
v_v95_469_ = lean_uint64_shift_right(v_v94_468_, v___x_381_);
v_v96_470_ = lean_uint64_land(v_v93_467_, v___x_379_);
v_v97_471_ = lean_uint64_add(v_v95_469_, v_v96_470_);
v_v98_472_ = lean_uint64_mul(v_v27_400_, v_v43_416_);
v_v99_473_ = lean_uint64_land(v_v98_472_, v___x_379_);
v_v100_474_ = lean_uint64_add(v_v97_471_, v_v99_473_);
v_v101_475_ = lean_uint64_land(v_a2_370_, v___x_379_);
v_v102_476_ = lean_uint64_mul(v_v10_383_, v_v101_475_);
v_v103_477_ = lean_uint64_mul(v_v8_380_, v_v101_475_);
v_v104_478_ = lean_uint64_shift_right(v_v103_477_, v___x_381_);
v_v105_479_ = lean_uint64_land(v_v102_476_, v___x_379_);
v_v106_480_ = lean_uint64_add(v_v104_478_, v_v105_479_);
v_v107_481_ = lean_uint64_shift_right(v_a2_370_, v___x_381_);
v_v108_482_ = lean_uint64_mul(v_v8_380_, v_v107_481_);
v_v109_483_ = lean_uint64_land(v_v108_482_, v___x_379_);
v_v110_484_ = lean_uint64_add(v_v106_480_, v_v109_483_);
v_v111_485_ = lean_uint64_land(v_v86_460_, v___x_379_);
v_v112_486_ = lean_uint64_land(v_v94_468_, v___x_379_);
v_v113_487_ = lean_uint64_land(v_v103_477_, v___x_379_);
v_v114_488_ = lean_uint64_shift_left(v_v92_466_, v___x_381_);
v_v115_489_ = lean_uint64_lor(v_v111_485_, v_v114_488_);
v_v116_490_ = lean_uint64_add(v_v115_489_, v_v82_456_);
v_v117_491_ = lean_uint64_shift_left(v_v100_474_, v___x_381_);
v_v118_492_ = lean_uint64_lor(v_v112_486_, v_v117_491_);
v_v119_493_ = lean_uint64_add(v_v118_492_, v_v116_490_);
v_v120_494_ = lean_uint64_shift_left(v_v110_484_, v___x_381_);
v_v121_495_ = lean_uint64_add(v_v68_442_, v_v119_493_);
v_v122_496_ = lean_uint64_lor(v_v121_495_, v_v120_494_);
v_v123_497_ = lean_uint64_lor(v_v113_487_, v_v120_494_);
v_v124_498_ = lean_uint64_add(v_v123_497_, v_v121_495_);
v_v125_499_ = lean_uint64_complement(v_v124_498_);
v_v126_500_ = lean_uint64_land(v_v125_499_, v_v122_496_);
v_v127_501_ = lean_uint64_land(v_v120_494_, v_v121_495_);
v_v128_502_ = lean_uint64_lor(v_v127_501_, v_v126_500_);
v_v129_503_ = lean_uint64_shift_right(v_v102_476_, v___x_381_);
v_v130_504_ = lean_uint64_mul(v_v10_383_, v_v107_481_);
v_v131_505_ = lean_uint64_add(v_v130_504_, v_v129_503_);
v_v132_506_ = lean_uint64_shift_right(v_v108_482_, v___x_381_);
v_v133_507_ = lean_uint64_add(v_v131_505_, v_v132_506_);
v_v134_508_ = lean_uint64_shift_right(v_v110_484_, v___x_381_);
v_v135_509_ = lean_uint64_add(v_v133_507_, v_v134_508_);
v_v136_510_ = lean_uint64_shift_right(v_v128_502_, v___x_440_);
v_v137_511_ = lean_uint64_add(v_v135_509_, v_v136_510_);
v_v138_512_ = lean_uint64_lor(v_v119_493_, v_v68_442_);
v_v139_513_ = lean_uint64_complement(v_v121_495_);
v_v140_514_ = lean_uint64_land(v_v139_513_, v_v138_512_);
v_v141_515_ = lean_uint64_land(v_v68_442_, v_v119_493_);
v_v142_516_ = lean_uint64_lor(v_v141_515_, v_v140_514_);
v_v143_517_ = lean_uint64_lor(v_v116_490_, v_v117_491_);
v_v144_518_ = lean_uint64_complement(v_v119_493_);
v_v145_519_ = lean_uint64_land(v_v144_518_, v_v143_517_);
v_v146_520_ = lean_uint64_land(v_v117_491_, v_v116_490_);
v_v147_521_ = lean_uint64_lor(v_v146_520_, v_v145_519_);
v_v148_522_ = lean_uint64_shift_right(v_v93_467_, v___x_381_);
v_v149_523_ = lean_uint64_mul(v_v28_401_, v_v43_416_);
v_v150_524_ = lean_uint64_add(v_v149_523_, v_v148_522_);
v_v151_525_ = lean_uint64_shift_right(v_v98_472_, v___x_381_);
v_v152_526_ = lean_uint64_add(v_v150_524_, v_v151_525_);
v_v153_527_ = lean_uint64_shift_right(v_v100_474_, v___x_381_);
v_v154_528_ = lean_uint64_add(v_v152_526_, v_v153_527_);
v_v155_529_ = lean_uint64_shift_right(v_v147_521_, v___x_440_);
v_v156_530_ = lean_uint64_add(v_v154_528_, v_v155_529_);
v_v157_531_ = lean_uint64_shift_right(v_v142_516_, v___x_440_);
v_v158_532_ = lean_uint64_add(v_v156_530_, v_v157_531_);
v_v159_533_ = lean_uint64_lor(v_v82_456_, v_v114_488_);
v_v160_534_ = lean_uint64_complement(v_v116_490_);
v_v161_535_ = lean_uint64_land(v_v160_534_, v_v159_533_);
v_v162_536_ = lean_uint64_land(v_v114_488_, v_v82_456_);
v_v163_537_ = lean_uint64_lor(v_v162_536_, v_v161_535_);
v_v164_538_ = lean_uint64_shift_right(v_v85_459_, v___x_381_);
v_v165_539_ = lean_uint64_mul(v_v84_458_, v_v9_382_);
v_v166_540_ = lean_uint64_add(v_v165_539_, v_v164_538_);
v_v167_541_ = lean_uint64_shift_right(v_v90_464_, v___x_381_);
v_v168_542_ = lean_uint64_add(v_v166_540_, v_v167_541_);
v_v169_543_ = lean_uint64_shift_right(v_v92_466_, v___x_381_);
v_v170_544_ = lean_uint64_add(v_v168_542_, v_v169_543_);
v_v171_545_ = lean_uint64_shift_right(v_v163_537_, v___x_440_);
v_v172_546_ = lean_uint64_add(v_v170_544_, v_v171_545_);
v_v173_547_ = lean_uint64_land(v_a3_375_, v___x_379_);
v_v174_548_ = lean_uint64_shift_right(v_a3_375_, v___x_381_);
v_v175_549_ = lean_uint64_mul(v_v174_548_, v_v11_384_);
v_v176_550_ = lean_uint64_mul(v_v11_384_, v_v173_547_);
v_v177_551_ = lean_uint64_shift_right(v_v176_550_, v___x_381_);
v_v178_552_ = lean_uint64_land(v_v175_549_, v___x_379_);
v_v179_553_ = lean_uint64_add(v_v177_551_, v_v178_552_);
v_v180_554_ = lean_uint64_mul(v_v173_547_, v_v9_382_);
v_v181_555_ = lean_uint64_land(v_v180_554_, v___x_379_);
v_v182_556_ = lean_uint64_add(v_v179_553_, v_v181_555_);
v_v183_557_ = lean_uint64_mul(v_v84_458_, v_v37_410_);
v_v184_558_ = lean_uint64_mul(v_v83_457_, v_v37_410_);
v_v185_559_ = lean_uint64_shift_right(v_v184_558_, v___x_381_);
v_v186_560_ = lean_uint64_land(v_v183_557_, v___x_379_);
v_v187_561_ = lean_uint64_add(v_v185_559_, v_v186_560_);
v_v188_562_ = lean_uint64_mul(v_v83_457_, v_v43_416_);
v_v189_563_ = lean_uint64_land(v_v188_562_, v___x_379_);
v_v190_564_ = lean_uint64_add(v_v187_561_, v_v189_563_);
v_v191_565_ = lean_uint64_mul(v_v28_401_, v_v101_475_);
v_v192_566_ = lean_uint64_mul(v_v27_400_, v_v101_475_);
v_v193_567_ = lean_uint64_shift_right(v_v192_566_, v___x_381_);
v_v194_568_ = lean_uint64_land(v_v191_565_, v___x_379_);
v_v195_569_ = lean_uint64_add(v_v193_567_, v_v194_568_);
v_v196_570_ = lean_uint64_mul(v_v27_400_, v_v107_481_);
v_v197_571_ = lean_uint64_land(v_v196_570_, v___x_379_);
v_v198_572_ = lean_uint64_add(v_v195_569_, v_v197_571_);
v_v199_573_ = lean_uint64_land(v_a3_371_, v___x_379_);
v_v200_574_ = lean_uint64_mul(v_v10_383_, v_v199_573_);
v_v201_575_ = lean_uint64_mul(v_v8_380_, v_v199_573_);
v_v202_576_ = lean_uint64_shift_right(v_v201_575_, v___x_381_);
v_v203_577_ = lean_uint64_land(v_v200_574_, v___x_379_);
v_v204_578_ = lean_uint64_add(v_v202_576_, v_v203_577_);
v_v205_579_ = lean_uint64_shift_right(v_a3_371_, v___x_381_);
v_v206_580_ = lean_uint64_mul(v_v8_380_, v_v205_579_);
v_v207_581_ = lean_uint64_land(v_v206_580_, v___x_379_);
v_v208_582_ = lean_uint64_add(v_v204_578_, v_v207_581_);
v_v209_583_ = lean_uint64_land(v_v176_550_, v___x_379_);
v_v210_584_ = lean_uint64_land(v_v184_558_, v___x_379_);
v_v211_585_ = lean_uint64_land(v_v192_566_, v___x_379_);
v_v212_586_ = lean_uint64_land(v_v201_575_, v___x_379_);
v_v213_587_ = lean_uint64_shift_left(v_v182_556_, v___x_381_);
v_v214_588_ = lean_uint64_lor(v_v209_583_, v_v213_587_);
v_v215_589_ = lean_uint64_add(v_v214_588_, v_v172_546_);
v_v216_590_ = lean_uint64_shift_left(v_v190_564_, v___x_381_);
v_v217_591_ = lean_uint64_lor(v_v210_584_, v_v216_590_);
v_v218_592_ = lean_uint64_add(v_v217_591_, v_v215_589_);
v_v219_593_ = lean_uint64_shift_left(v_v198_572_, v___x_381_);
v_v220_594_ = lean_uint64_lor(v_v211_585_, v_v219_593_);
v_v221_595_ = lean_uint64_add(v_v158_532_, v_v218_592_);
v_v222_596_ = lean_uint64_add(v_v220_594_, v_v221_595_);
v_v223_597_ = lean_uint64_shift_left(v_v208_582_, v___x_381_);
v_v224_598_ = lean_uint64_add(v_v222_596_, v_v137_511_);
v_v225_599_ = lean_uint64_lor(v_v224_598_, v_v223_597_);
v_v226_600_ = lean_uint64_lor(v_v212_586_, v_v223_597_);
v_v227_601_ = lean_uint64_add(v_v226_600_, v_v224_598_);
v_v228_602_ = lean_uint64_complement(v_v227_601_);
v_v229_603_ = lean_uint64_land(v_v228_602_, v_v225_599_);
v_v230_604_ = lean_uint64_land(v_v223_597_, v_v224_598_);
v_v231_605_ = lean_uint64_lor(v_v230_604_, v_v229_603_);
v_v232_606_ = lean_uint64_shift_right(v_v200_574_, v___x_381_);
v_v233_607_ = lean_uint64_mul(v_v10_383_, v_v205_579_);
v_v234_608_ = lean_uint64_add(v_v233_607_, v_v232_606_);
v_v235_609_ = lean_uint64_shift_right(v_v206_580_, v___x_381_);
v_v236_610_ = lean_uint64_add(v_v234_608_, v_v235_609_);
v_v237_611_ = lean_uint64_shift_right(v_v208_582_, v___x_381_);
v_v238_612_ = lean_uint64_add(v_v236_610_, v_v237_611_);
v_v239_613_ = lean_uint64_shift_right(v_v231_605_, v___x_440_);
v_v240_614_ = lean_uint64_add(v_v238_612_, v_v239_613_);
v_v241_615_ = lean_uint64_lor(v_v222_596_, v_v137_511_);
v_v242_616_ = lean_uint64_complement(v_v224_598_);
v_v243_617_ = lean_uint64_land(v_v242_616_, v_v241_615_);
v_v244_618_ = lean_uint64_land(v_v137_511_, v_v222_596_);
v_v245_619_ = lean_uint64_lor(v_v244_618_, v_v243_617_);
v_v246_620_ = lean_uint64_lor(v_v221_595_, v_v219_593_);
v_v247_621_ = lean_uint64_complement(v_v222_596_);
v_v248_622_ = lean_uint64_land(v_v247_621_, v_v246_620_);
v_v249_623_ = lean_uint64_land(v_v219_593_, v_v221_595_);
v_v250_624_ = lean_uint64_lor(v_v249_623_, v_v248_622_);
v_v251_625_ = lean_uint64_shift_right(v_v191_565_, v___x_381_);
v_v252_626_ = lean_uint64_mul(v_v28_401_, v_v107_481_);
v_v253_627_ = lean_uint64_add(v_v252_626_, v_v251_625_);
v_v254_628_ = lean_uint64_shift_right(v_v196_570_, v___x_381_);
v_v255_629_ = lean_uint64_add(v_v253_627_, v_v254_628_);
v_v256_630_ = lean_uint64_shift_right(v_v198_572_, v___x_381_);
v_v257_631_ = lean_uint64_add(v_v255_629_, v_v256_630_);
v_v258_632_ = lean_uint64_shift_right(v_v250_624_, v___x_440_);
v_v259_633_ = lean_uint64_add(v_v257_631_, v_v258_632_);
v_v260_634_ = lean_uint64_shift_right(v_v245_619_, v___x_440_);
v_v261_635_ = lean_uint64_add(v_v259_633_, v_v260_634_);
v_v262_636_ = lean_uint64_lor(v_v158_532_, v_v218_592_);
v_v263_637_ = lean_uint64_complement(v_v221_595_);
v_v264_638_ = lean_uint64_land(v_v263_637_, v_v262_636_);
v_v265_639_ = lean_uint64_land(v_v158_532_, v_v218_592_);
v_v266_640_ = lean_uint64_lor(v_v265_639_, v_v264_638_);
v_v267_641_ = lean_uint64_lor(v_v215_589_, v_v216_590_);
v_v268_642_ = lean_uint64_complement(v_v218_592_);
v_v269_643_ = lean_uint64_land(v_v268_642_, v_v267_641_);
v_v270_644_ = lean_uint64_land(v_v216_590_, v_v215_589_);
v_v271_645_ = lean_uint64_lor(v_v270_644_, v_v269_643_);
v_v272_646_ = lean_uint64_shift_right(v_v183_557_, v___x_381_);
v_v273_647_ = lean_uint64_mul(v_v84_458_, v_v43_416_);
v_v274_648_ = lean_uint64_add(v_v273_647_, v_v272_646_);
v_v275_649_ = lean_uint64_shift_right(v_v188_562_, v___x_381_);
v_v276_650_ = lean_uint64_add(v_v274_648_, v_v275_649_);
v_v277_651_ = lean_uint64_shift_right(v_v190_564_, v___x_381_);
v_v278_652_ = lean_uint64_add(v_v276_650_, v_v277_651_);
v_v279_653_ = lean_uint64_shift_right(v_v271_645_, v___x_440_);
v_v280_654_ = lean_uint64_add(v_v278_652_, v_v279_653_);
v_v281_655_ = lean_uint64_shift_right(v_v266_640_, v___x_440_);
v_v282_656_ = lean_uint64_add(v_v280_654_, v_v281_655_);
v_v283_657_ = lean_uint64_lor(v_v172_546_, v_v213_587_);
v_v284_658_ = lean_uint64_complement(v_v215_589_);
v_v285_659_ = lean_uint64_land(v_v284_658_, v_v283_657_);
v_v286_660_ = lean_uint64_land(v_v213_587_, v_v172_546_);
v_v287_661_ = lean_uint64_lor(v_v286_660_, v_v285_659_);
v_v288_662_ = lean_uint64_shift_right(v_v175_549_, v___x_381_);
v_v289_663_ = lean_uint64_mul(v_v9_382_, v_v174_548_);
v_v290_664_ = lean_uint64_add(v_v289_663_, v_v288_662_);
v_v291_665_ = lean_uint64_shift_right(v_v180_554_, v___x_381_);
v_v292_666_ = lean_uint64_add(v_v290_664_, v_v291_665_);
v_v293_667_ = lean_uint64_shift_right(v_v182_556_, v___x_381_);
v_v294_668_ = lean_uint64_add(v_v292_666_, v_v293_667_);
v_v295_669_ = lean_uint64_shift_right(v_v287_661_, v___x_440_);
v_v296_670_ = lean_uint64_add(v_v294_668_, v_v295_669_);
v_v297_671_ = lean_uint64_mul(v_v174_548_, v_v37_410_);
v_v298_672_ = lean_uint64_mul(v_v37_410_, v_v173_547_);
v_v299_673_ = lean_uint64_shift_right(v_v298_672_, v___x_381_);
v_v300_674_ = lean_uint64_land(v_v297_671_, v___x_379_);
v_v301_675_ = lean_uint64_add(v_v299_673_, v_v300_674_);
v_v302_676_ = lean_uint64_mul(v_v173_547_, v_v43_416_);
v_v303_677_ = lean_uint64_land(v_v302_676_, v___x_379_);
v_v304_678_ = lean_uint64_add(v_v301_675_, v_v303_677_);
v_v305_679_ = lean_uint64_mul(v_v84_458_, v_v101_475_);
v_v306_680_ = lean_uint64_mul(v_v83_457_, v_v101_475_);
v_v307_681_ = lean_uint64_shift_right(v_v306_680_, v___x_381_);
v_v308_682_ = lean_uint64_land(v_v305_679_, v___x_379_);
v_v309_683_ = lean_uint64_add(v_v307_681_, v_v308_682_);
v_v310_684_ = lean_uint64_mul(v_v83_457_, v_v107_481_);
v_v311_685_ = lean_uint64_land(v_v310_684_, v___x_379_);
v_v312_686_ = lean_uint64_add(v_v309_683_, v_v311_685_);
v_v313_687_ = lean_uint64_mul(v_v28_401_, v_v199_573_);
v_v314_688_ = lean_uint64_mul(v_v27_400_, v_v199_573_);
v_v315_689_ = lean_uint64_shift_right(v_v314_688_, v___x_381_);
v_v316_690_ = lean_uint64_land(v_v313_687_, v___x_379_);
v_v317_691_ = lean_uint64_add(v_v315_689_, v_v316_690_);
v_v318_692_ = lean_uint64_mul(v_v27_400_, v_v205_579_);
v_v319_693_ = lean_uint64_land(v_v318_692_, v___x_379_);
v_v320_694_ = lean_uint64_add(v_v317_691_, v_v319_693_);
v_v321_695_ = lean_uint64_land(v_v298_672_, v___x_379_);
v_v322_696_ = lean_uint64_land(v_v306_680_, v___x_379_);
v_v323_697_ = lean_uint64_land(v_v314_688_, v___x_379_);
v_v324_698_ = lean_uint64_shift_left(v_v304_678_, v___x_381_);
v_v325_699_ = lean_uint64_lor(v_v321_695_, v_v324_698_);
v_v326_700_ = lean_uint64_add(v_v325_699_, v_v296_670_);
v_v327_701_ = lean_uint64_shift_left(v_v312_686_, v___x_381_);
v_v328_702_ = lean_uint64_lor(v_v322_696_, v_v327_701_);
v_v329_703_ = lean_uint64_add(v_v326_700_, v_v282_656_);
v_v330_704_ = lean_uint64_add(v_v328_702_, v_v329_703_);
v_v331_705_ = lean_uint64_shift_left(v_v320_694_, v___x_381_);
v_v332_706_ = lean_uint64_lor(v_v323_697_, v_v331_705_);
v_v333_707_ = lean_uint64_add(v_v261_635_, v_v330_704_);
v_v334_708_ = lean_uint64_add(v_v332_706_, v_v333_707_);
v_v335_709_ = lean_uint64_add(v_v334_708_, v_v240_614_);
v_v336_710_ = lean_uint64_land(v_v335_709_, v___x_379_);
v___x_711_ = 977ULL;
v_v337_712_ = lean_uint64_mul(v_v336_710_, v___x_711_);
v_v338_713_ = lean_uint64_shift_right(v_v337_712_, v___x_381_);
v_v339_714_ = lean_uint64_add(v_v338_713_, v_v336_710_);
v_v340_715_ = lean_uint64_shift_right(v_v335_709_, v___x_381_);
v_v341_716_ = lean_uint64_mul(v_v340_715_, v___x_711_);
v_v342_717_ = lean_uint64_land(v_v341_716_, v___x_379_);
v_v343_718_ = lean_uint64_add(v_v339_714_, v_v342_717_);
v_v344_719_ = lean_uint64_land(v_v14_387_, v___x_379_);
v_v345_720_ = lean_uint64_land(v_v337_712_, v___x_379_);
v_v346_721_ = lean_uint64_shift_left(v_v19_392_, v___x_381_);
v_v347_722_ = lean_uint64_shift_left(v_v343_718_, v___x_381_);
v_v348_723_ = lean_uint64_lor(v_v344_719_, v_v346_721_);
v_v349_724_ = lean_uint64_lor(v_v345_720_, v_v347_722_);
v_v350_725_ = lean_uint64_add(v_v349_724_, v_v348_723_);
v_v351_726_ = lean_uint64_lor(v_v347_722_, v_v346_721_);
v_v352_727_ = lean_uint64_complement(v_v350_725_);
v_v353_728_ = lean_uint64_land(v_v352_727_, v_v351_726_);
v_v354_729_ = lean_uint64_land(v_v347_722_, v_v346_721_);
v_v355_730_ = lean_uint64_lor(v_v354_729_, v_v353_728_);
v_v356_731_ = lean_uint64_shift_right(v_v341_716_, v___x_381_);
v_v357_732_ = lean_uint64_add(v_v356_731_, v_v340_715_);
v_v358_733_ = lean_uint64_shift_right(v_v343_718_, v___x_381_);
v_v359_734_ = lean_uint64_add(v_v357_732_, v_v358_733_);
v_v360_735_ = lean_uint64_shift_right(v_v355_730_, v___x_440_);
v_v361_736_ = lean_uint64_add(v_v359_734_, v_v360_735_);
v_v362_737_ = lean_uint64_lor(v_v334_708_, v_v240_614_);
v_v363_738_ = lean_uint64_complement(v_v335_709_);
v_v364_739_ = lean_uint64_land(v_v363_738_, v_v362_737_);
v_v365_740_ = lean_uint64_land(v_v240_614_, v_v334_708_);
v_v366_741_ = lean_uint64_lor(v_v365_740_, v_v364_739_);
v_v367_742_ = lean_uint64_lor(v_v333_707_, v_v331_705_);
v_v368_743_ = lean_uint64_complement(v_v334_708_);
v_v369_744_ = lean_uint64_land(v_v368_743_, v_v367_742_);
v_v370_745_ = lean_uint64_land(v_v331_705_, v_v333_707_);
v_v371_746_ = lean_uint64_lor(v_v370_745_, v_v369_744_);
v_v372_747_ = lean_uint64_shift_right(v_v313_687_, v___x_381_);
v_v373_748_ = lean_uint64_mul(v_v28_401_, v_v205_579_);
v_v374_749_ = lean_uint64_add(v_v373_748_, v_v372_747_);
v_v375_750_ = lean_uint64_shift_right(v_v318_692_, v___x_381_);
v_v376_751_ = lean_uint64_add(v_v374_749_, v_v375_750_);
v_v377_752_ = lean_uint64_shift_right(v_v320_694_, v___x_381_);
v_v378_753_ = lean_uint64_add(v_v376_751_, v_v377_752_);
v_v379_754_ = lean_uint64_shift_right(v_v371_746_, v___x_440_);
v_v380_755_ = lean_uint64_add(v_v378_753_, v_v379_754_);
v_v381_756_ = lean_uint64_shift_right(v_v366_741_, v___x_440_);
v_v382_757_ = lean_uint64_add(v_v380_755_, v_v381_756_);
v_v383_758_ = lean_uint64_lor(v_v261_635_, v_v330_704_);
v_v384_759_ = lean_uint64_complement(v_v333_707_);
v_v385_760_ = lean_uint64_land(v_v384_759_, v_v383_758_);
v_v386_761_ = lean_uint64_land(v_v261_635_, v_v330_704_);
v_v387_762_ = lean_uint64_lor(v_v386_761_, v_v385_760_);
v_v388_763_ = lean_uint64_lor(v_v329_703_, v_v327_701_);
v_v389_764_ = lean_uint64_complement(v_v330_704_);
v_v390_765_ = lean_uint64_land(v_v389_764_, v_v388_763_);
v_v391_766_ = lean_uint64_land(v_v327_701_, v_v329_703_);
v_v392_767_ = lean_uint64_lor(v_v391_766_, v_v390_765_);
v_v393_768_ = lean_uint64_shift_right(v_v305_679_, v___x_381_);
v_v394_769_ = lean_uint64_mul(v_v84_458_, v_v107_481_);
v_v395_770_ = lean_uint64_add(v_v394_769_, v_v393_768_);
v_v396_771_ = lean_uint64_shift_right(v_v310_684_, v___x_381_);
v_v397_772_ = lean_uint64_add(v_v395_770_, v_v396_771_);
v_v398_773_ = lean_uint64_shift_right(v_v312_686_, v___x_381_);
v_v399_774_ = lean_uint64_add(v_v397_772_, v_v398_773_);
v_v400_775_ = lean_uint64_shift_right(v_v392_767_, v___x_440_);
v_v401_776_ = lean_uint64_add(v_v399_774_, v_v400_775_);
v_v402_777_ = lean_uint64_shift_right(v_v387_762_, v___x_440_);
v_v403_778_ = lean_uint64_add(v_v401_776_, v_v402_777_);
v_v404_779_ = lean_uint64_lor(v_v282_656_, v_v326_700_);
v_v405_780_ = lean_uint64_complement(v_v329_703_);
v_v406_781_ = lean_uint64_land(v_v405_780_, v_v404_779_);
v_v407_782_ = lean_uint64_land(v_v282_656_, v_v326_700_);
v_v408_783_ = lean_uint64_lor(v_v407_782_, v_v406_781_);
v_v409_784_ = lean_uint64_lor(v_v296_670_, v_v324_698_);
v_v410_785_ = lean_uint64_complement(v_v326_700_);
v_v411_786_ = lean_uint64_land(v_v410_785_, v_v409_784_);
v_v412_787_ = lean_uint64_land(v_v324_698_, v_v296_670_);
v_v413_788_ = lean_uint64_lor(v_v412_787_, v_v411_786_);
v_v414_789_ = lean_uint64_shift_right(v_v297_671_, v___x_381_);
v_v415_790_ = lean_uint64_mul(v_v43_416_, v_v174_548_);
v_v416_791_ = lean_uint64_add(v_v415_790_, v_v414_789_);
v_v417_792_ = lean_uint64_shift_right(v_v302_676_, v___x_381_);
v_v418_793_ = lean_uint64_add(v_v416_791_, v_v417_792_);
v_v419_794_ = lean_uint64_shift_right(v_v304_678_, v___x_381_);
v_v420_795_ = lean_uint64_add(v_v418_793_, v_v419_794_);
v_v421_796_ = lean_uint64_shift_right(v_v413_788_, v___x_440_);
v_v422_797_ = lean_uint64_add(v_v420_795_, v_v421_796_);
v_v423_798_ = lean_uint64_shift_right(v_v408_783_, v___x_440_);
v_v424_799_ = lean_uint64_add(v_v422_797_, v_v423_798_);
v_v425_800_ = lean_uint64_mul(v_v174_548_, v_v101_475_);
v_v426_801_ = lean_uint64_mul(v_v101_475_, v_v173_547_);
v_v427_802_ = lean_uint64_shift_right(v_v426_801_, v___x_381_);
v_v428_803_ = lean_uint64_land(v_v425_800_, v___x_379_);
v_v429_804_ = lean_uint64_add(v_v427_802_, v_v428_803_);
v_v430_805_ = lean_uint64_mul(v_v173_547_, v_v107_481_);
v_v431_806_ = lean_uint64_land(v_v430_805_, v___x_379_);
v_v432_807_ = lean_uint64_add(v_v429_804_, v_v431_806_);
v_v433_808_ = lean_uint64_mul(v_v84_458_, v_v199_573_);
v_v434_809_ = lean_uint64_mul(v_v83_457_, v_v199_573_);
v_v435_810_ = lean_uint64_shift_right(v_v434_809_, v___x_381_);
v_v436_811_ = lean_uint64_land(v_v433_808_, v___x_379_);
v_v437_812_ = lean_uint64_add(v_v435_810_, v_v436_811_);
v_v438_813_ = lean_uint64_mul(v_v83_457_, v_v205_579_);
v_v439_814_ = lean_uint64_land(v_v438_813_, v___x_379_);
v_v440_815_ = lean_uint64_add(v_v437_812_, v_v439_814_);
v_v441_816_ = lean_uint64_land(v_v426_801_, v___x_379_);
v_v442_817_ = lean_uint64_land(v_v434_809_, v___x_379_);
v_v443_818_ = lean_uint64_shift_left(v_v432_807_, v___x_381_);
v_v444_819_ = lean_uint64_lor(v_v441_816_, v_v443_818_);
v_v445_820_ = lean_uint64_add(v_v444_819_, v_v424_799_);
v_v446_821_ = lean_uint64_shift_left(v_v440_815_, v___x_381_);
v_v447_822_ = lean_uint64_lor(v_v442_817_, v_v446_821_);
v_v448_823_ = lean_uint64_add(v_v403_778_, v_v445_820_);
v_v449_824_ = lean_uint64_add(v_v447_822_, v_v448_823_);
v_v450_825_ = lean_uint64_add(v_v382_757_, v_v449_824_);
v_v451_826_ = lean_uint64_land(v_v450_825_, v___x_379_);
v_v452_827_ = lean_uint64_mul(v_v451_826_, v___x_711_);
v_v453_828_ = lean_uint64_shift_right(v_v452_827_, v___x_381_);
v_v454_829_ = lean_uint64_add(v_v453_828_, v_v451_826_);
v_v455_830_ = lean_uint64_shift_right(v_v450_825_, v___x_381_);
v_v456_831_ = lean_uint64_mul(v_v455_830_, v___x_711_);
v_v457_832_ = lean_uint64_land(v_v456_831_, v___x_379_);
v_v458_833_ = lean_uint64_add(v_v454_829_, v_v457_832_);
v_v459_834_ = lean_uint64_land(v_v452_827_, v___x_379_);
v_v460_835_ = lean_uint64_shift_left(v_v458_833_, v___x_381_);
v_v461_836_ = lean_uint64_lor(v_v459_834_, v_v460_835_);
v_v462_837_ = lean_uint64_add(v_v461_836_, v_v55_428_);
v_v463_838_ = lean_uint64_add(v_v462_837_, v_v361_736_);
v_v464_839_ = lean_uint64_lor(v_v361_736_, v_v462_837_);
v_v465_840_ = lean_uint64_complement(v_v463_838_);
v_v466_841_ = lean_uint64_land(v_v465_840_, v_v464_839_);
v_v467_842_ = lean_uint64_lor(v_v460_835_, v_v55_428_);
v_v468_843_ = lean_uint64_complement(v_v462_837_);
v_v469_844_ = lean_uint64_land(v_v468_843_, v_v467_842_);
v_v470_845_ = lean_uint64_land(v_v460_835_, v_v55_428_);
v_v471_846_ = lean_uint64_lor(v_v470_845_, v_v469_844_);
v_v472_847_ = lean_uint64_shift_right(v_v456_831_, v___x_381_);
v_v473_848_ = lean_uint64_add(v_v472_847_, v_v455_830_);
v_v474_849_ = lean_uint64_shift_right(v_v458_833_, v___x_381_);
v_v475_850_ = lean_uint64_add(v_v473_848_, v_v474_849_);
v_v476_851_ = lean_uint64_shift_right(v_v471_846_, v___x_440_);
v_v477_852_ = lean_uint64_add(v_v475_850_, v_v476_851_);
v_v478_853_ = lean_uint64_shift_right(v_v466_841_, v___x_440_);
v_v479_854_ = lean_uint64_add(v_v477_852_, v_v478_853_);
v_v480_855_ = lean_uint64_lor(v_v382_757_, v_v449_824_);
v_v481_856_ = lean_uint64_complement(v_v450_825_);
v_v482_857_ = lean_uint64_land(v_v481_856_, v_v480_855_);
v_v483_858_ = lean_uint64_land(v_v382_757_, v_v449_824_);
v_v484_859_ = lean_uint64_lor(v_v483_858_, v_v482_857_);
v_v485_860_ = lean_uint64_lor(v_v448_823_, v_v446_821_);
v_v486_861_ = lean_uint64_complement(v_v449_824_);
v_v487_862_ = lean_uint64_land(v_v486_861_, v_v485_860_);
v_v488_863_ = lean_uint64_land(v_v446_821_, v_v448_823_);
v_v489_864_ = lean_uint64_lor(v_v488_863_, v_v487_862_);
v_v490_865_ = lean_uint64_shift_right(v_v433_808_, v___x_381_);
v_v491_866_ = lean_uint64_mul(v_v84_458_, v_v205_579_);
v_v492_867_ = lean_uint64_add(v_v491_866_, v_v490_865_);
v_v493_868_ = lean_uint64_shift_right(v_v438_813_, v___x_381_);
v_v494_869_ = lean_uint64_add(v_v492_867_, v_v493_868_);
v_v495_870_ = lean_uint64_shift_right(v_v440_815_, v___x_381_);
v_v496_871_ = lean_uint64_add(v_v494_869_, v_v495_870_);
v_v497_872_ = lean_uint64_shift_right(v_v489_864_, v___x_440_);
v_v498_873_ = lean_uint64_add(v_v496_871_, v_v497_872_);
v_v499_874_ = lean_uint64_shift_right(v_v484_859_, v___x_440_);
v_v500_875_ = lean_uint64_add(v_v498_873_, v_v499_874_);
v_v501_876_ = lean_uint64_lor(v_v403_778_, v_v445_820_);
v_v502_877_ = lean_uint64_complement(v_v448_823_);
v_v503_878_ = lean_uint64_land(v_v502_877_, v_v501_876_);
v_v504_879_ = lean_uint64_land(v_v403_778_, v_v445_820_);
v_v505_880_ = lean_uint64_lor(v_v504_879_, v_v503_878_);
v_v506_881_ = lean_uint64_lor(v_v424_799_, v_v443_818_);
v_v507_882_ = lean_uint64_complement(v_v445_820_);
v_v508_883_ = lean_uint64_land(v_v507_882_, v_v506_881_);
v_v509_884_ = lean_uint64_land(v_v443_818_, v_v424_799_);
v_v510_885_ = lean_uint64_lor(v_v509_884_, v_v508_883_);
v_v511_886_ = lean_uint64_shift_right(v_v425_800_, v___x_381_);
v_v512_887_ = lean_uint64_mul(v_v107_481_, v_v174_548_);
v_v513_888_ = lean_uint64_add(v_v512_887_, v_v511_886_);
v_v514_889_ = lean_uint64_shift_right(v_v430_805_, v___x_381_);
v_v515_890_ = lean_uint64_add(v_v513_888_, v_v514_889_);
v_v516_891_ = lean_uint64_shift_right(v_v505_880_, v___x_440_);
v_v517_892_ = lean_uint64_shift_right(v_v510_885_, v___x_440_);
v_v518_893_ = lean_uint64_shift_right(v_v432_807_, v___x_381_);
v_v519_894_ = lean_uint64_add(v_v515_890_, v_v518_893_);
v_v520_895_ = lean_uint64_add(v_v519_894_, v_v517_892_);
v_v521_896_ = lean_uint64_add(v_v520_895_, v_v516_891_);
v_v522_897_ = lean_uint64_mul(v_v173_547_, v_v205_579_);
v_v523_898_ = lean_uint64_mul(v_v174_548_, v_v199_573_);
v_v524_899_ = lean_uint64_land(v_v523_898_, v___x_379_);
v_v525_900_ = lean_uint64_mul(v_v173_547_, v_v199_573_);
v_v526_901_ = lean_uint64_land(v_v525_900_, v___x_379_);
v_v527_902_ = lean_uint64_shift_right(v_v525_900_, v___x_381_);
v_v528_903_ = lean_uint64_add(v_v527_902_, v_v524_899_);
v_v529_904_ = lean_uint64_land(v_v522_897_, v___x_379_);
v_v530_905_ = lean_uint64_add(v_v528_903_, v_v529_904_);
v_v531_906_ = lean_uint64_shift_left(v_v530_905_, v___x_381_);
v_v532_907_ = lean_uint64_lor(v_v526_901_, v_v531_906_);
v_v533_908_ = lean_uint64_add(v_v532_907_, v_v521_896_);
v_v534_909_ = lean_uint64_add(v_v500_875_, v_v533_908_);
v_v535_910_ = lean_uint64_land(v_v534_909_, v___x_379_);
v_v536_911_ = lean_uint64_mul(v_v535_910_, v___x_711_);
v_v537_912_ = lean_uint64_shift_right(v_v536_911_, v___x_381_);
v_v538_913_ = lean_uint64_add(v_v537_912_, v_v535_910_);
v_v539_914_ = lean_uint64_shift_right(v_v534_909_, v___x_381_);
v_v540_915_ = lean_uint64_mul(v_v539_914_, v___x_711_);
v_v541_916_ = lean_uint64_land(v_v540_915_, v___x_379_);
v_v542_917_ = lean_uint64_add(v_v538_913_, v_v541_916_);
v_v543_918_ = lean_uint64_land(v_v536_911_, v___x_379_);
v_v544_919_ = lean_uint64_shift_left(v_v542_917_, v___x_381_);
v_v545_920_ = lean_uint64_lor(v_v543_918_, v_v544_919_);
v_v546_921_ = lean_uint64_add(v_v545_920_, v_v124_498_);
v_v547_922_ = lean_uint64_lor(v_v479_854_, v_v546_921_);
v_v548_923_ = lean_uint64_add(v_v479_854_, v_v546_921_);
v_v549_924_ = lean_uint64_complement(v_v548_923_);
v_v550_925_ = lean_uint64_land(v_v549_924_, v_v547_922_);
v_v551_926_ = lean_uint64_lor(v_v544_919_, v_v124_498_);
v_v552_927_ = lean_uint64_complement(v_v546_921_);
v_v553_928_ = lean_uint64_land(v_v552_927_, v_v551_926_);
v_v554_929_ = lean_uint64_land(v_v544_919_, v_v124_498_);
v_v555_930_ = lean_uint64_lor(v_v554_929_, v_v553_928_);
v_v556_931_ = lean_uint64_shift_right(v_v540_915_, v___x_381_);
v_v557_932_ = lean_uint64_add(v_v556_931_, v_v539_914_);
v_v558_933_ = lean_uint64_shift_right(v_v542_917_, v___x_381_);
v_v559_934_ = lean_uint64_add(v_v557_932_, v_v558_933_);
v_v560_935_ = lean_uint64_shift_right(v_v555_930_, v___x_440_);
v_v561_936_ = lean_uint64_add(v_v559_934_, v_v560_935_);
v_v562_937_ = lean_uint64_shift_right(v_v550_925_, v___x_440_);
v_v563_938_ = lean_uint64_add(v_v561_936_, v_v562_937_);
v_v564_939_ = lean_uint64_lor(v_v500_875_, v_v533_908_);
v_v565_940_ = lean_uint64_complement(v_v534_909_);
v_v566_941_ = lean_uint64_land(v_v565_940_, v_v564_939_);
v_v567_942_ = lean_uint64_land(v_v500_875_, v_v533_908_);
v_v568_943_ = lean_uint64_lor(v_v567_942_, v_v566_941_);
v_v569_944_ = lean_uint64_lor(v_v521_896_, v_v531_906_);
v_v570_945_ = lean_uint64_complement(v_v533_908_);
v_v571_946_ = lean_uint64_land(v_v570_945_, v_v569_944_);
v_v572_947_ = lean_uint64_land(v_v531_906_, v_v521_896_);
v_v573_948_ = lean_uint64_lor(v_v572_947_, v_v571_946_);
v_v574_949_ = lean_uint64_shift_right(v_v568_943_, v___x_440_);
v_v575_950_ = lean_uint64_shift_right(v_v573_948_, v___x_440_);
v_v576_951_ = lean_uint64_shift_right(v_v530_905_, v___x_381_);
v_v577_952_ = lean_uint64_shift_right(v_v522_897_, v___x_381_);
v_v578_953_ = lean_uint64_shift_right(v_v523_898_, v___x_381_);
v_v579_954_ = lean_uint64_mul(v_v205_579_, v_v174_548_);
v_v580_955_ = lean_uint64_add(v_v579_954_, v_v578_953_);
v_v581_956_ = lean_uint64_add(v_v580_955_, v_v577_952_);
v_v582_957_ = lean_uint64_add(v_v581_956_, v_v576_951_);
v_v583_958_ = lean_uint64_add(v_v582_957_, v_v575_950_);
v_v584_959_ = lean_uint64_add(v_v583_958_, v_v574_949_);
v_v585_960_ = lean_uint64_land(v_v584_959_, v___x_379_);
v_v586_961_ = lean_uint64_shift_right(v_v584_959_, v___x_381_);
v_v587_962_ = lean_uint64_mul(v_v586_961_, v___x_711_);
v_v588_963_ = lean_uint64_land(v_v587_962_, v___x_379_);
v_v589_964_ = lean_uint64_mul(v_v585_960_, v___x_711_);
v_v590_965_ = lean_uint64_land(v_v589_964_, v___x_379_);
v_v591_966_ = lean_uint64_shift_right(v_v589_964_, v___x_381_);
v_v592_967_ = lean_uint64_add(v_v591_966_, v_v585_960_);
v_v593_968_ = lean_uint64_add(v_v592_967_, v_v588_963_);
v_v594_969_ = lean_uint64_shift_left(v_v593_968_, v___x_381_);
v_v595_970_ = lean_uint64_lor(v_v590_965_, v_v594_969_);
v_v596_971_ = lean_uint64_add(v_v595_970_, v_v227_601_);
v_v597_972_ = lean_uint64_lor(v_v563_938_, v_v596_971_);
v_v598_973_ = lean_uint64_add(v_v563_938_, v_v596_971_);
v_v599_974_ = lean_uint64_complement(v_v598_973_);
v_v600_975_ = lean_uint64_land(v_v599_974_, v_v597_972_);
v_v601_976_ = lean_uint64_lor(v_v594_969_, v_v227_601_);
v_v602_977_ = lean_uint64_complement(v_v596_971_);
v_v603_978_ = lean_uint64_land(v_v602_977_, v_v601_976_);
v_v604_979_ = lean_uint64_land(v_v594_969_, v_v227_601_);
v_v605_980_ = lean_uint64_shift_right(v_v600_975_, v___x_440_);
v_v606_981_ = lean_uint64_lor(v_v604_979_, v_v603_978_);
v_v607_982_ = lean_uint64_shift_right(v_v606_981_, v___x_440_);
v_v608_983_ = lean_uint64_shift_right(v_v593_968_, v___x_381_);
v_v609_984_ = lean_uint64_shift_right(v_v587_962_, v___x_381_);
v_v610_985_ = lean_uint64_add(v_v609_984_, v_v586_961_);
v_v611_986_ = lean_uint64_add(v_v610_985_, v_v608_983_);
v_v612_987_ = lean_uint64_add(v_v611_986_, v_v607_982_);
v_v613_988_ = lean_uint64_add(v_v612_987_, v_v605_980_);
v_v614_989_ = lean_uint64_land(v_v613_988_, v___x_379_);
v_v615_990_ = lean_uint64_shift_right(v_v613_988_, v___x_381_);
v_v616_991_ = lean_uint64_mul(v_v615_990_, v___x_711_);
v_v618_992_ = lean_uint64_mul(v_v614_989_, v___x_711_);
v_v619_993_ = lean_uint64_land(v_v618_992_, v___x_379_);
v_v620_994_ = lean_uint64_shift_right(v_v618_992_, v___x_381_);
v_v621_995_ = lean_uint64_add(v_v616_991_, v_v614_989_);
v_v622_996_ = lean_uint64_add(v_v621_995_, v_v620_994_);
v_v623_997_ = lean_uint64_shift_left(v_v622_996_, v___x_381_);
v_v624_998_ = lean_uint64_lor(v_v623_997_, v_v350_725_);
v_v625_999_ = lean_uint64_lor(v_v619_993_, v_v623_997_);
v_v626_1000_ = lean_uint64_add(v_v625_999_, v_v350_725_);
v_v627_1001_ = lean_uint64_complement(v_v626_1000_);
v_v628_1002_ = lean_uint64_land(v_v627_1001_, v_v624_998_);
v_v629_1003_ = lean_uint64_land(v_v623_997_, v_v350_725_);
v_v630_1004_ = lean_uint64_lor(v_v629_1003_, v_v628_1002_);
v_v631_1005_ = lean_uint64_shift_right(v_v630_1004_, v___x_440_);
v_v632_1006_ = lean_uint64_shift_right(v_v622_996_, v___x_381_);
v_v633_1007_ = lean_uint64_add(v_v615_990_, v_v463_838_);
v_v634_1008_ = lean_uint64_add(v_v633_1007_, v_v632_1006_);
v_v635_1009_ = lean_uint64_add(v_v634_1008_, v_v631_1005_);
v_v636_1010_ = lean_uint64_complement(v_v635_1009_);
v_v637_1011_ = lean_uint64_land(v_v636_1010_, v_v463_838_);
v_v638_1012_ = lean_uint64_shift_right(v_v637_1011_, v___x_440_);
v_v639_1013_ = lean_uint64_add(v_v638_1012_, v_v548_923_);
v_v640_1014_ = lean_uint64_complement(v_v639_1013_);
v_v641_1015_ = lean_uint64_land(v_v640_1014_, v_v548_923_);
v_v642_1016_ = lean_uint64_shift_right(v_v641_1015_, v___x_440_);
v_v643_1017_ = lean_uint64_add(v_v642_1016_, v_v598_973_);
v_v644_1018_ = lean_uint64_complement(v_v643_1017_);
v_v645_1019_ = lean_uint64_land(v_v644_1018_, v_v598_973_);
v___x_1020_ = 0ULL;
v___x_1021_ = lean_uint64_shift_right(v_v645_1019_, v___x_440_);
v_v646_1022_ = lean_uint64_sub(v___x_1020_, v___x_1021_);
v___x_1023_ = 4294968273ULL;
v_v647_1024_ = lean_uint64_land(v_v646_1022_, v___x_1023_);
v_v648_1025_ = lean_uint64_add(v_v647_1024_, v_v626_1000_);
v_v649_1026_ = lean_uint64_complement(v_v648_1025_);
v_v650_1027_ = lean_uint64_land(v_v649_1026_, v_v626_1000_);
v_v651_1028_ = lean_uint64_shift_right(v_v650_1027_, v___x_440_);
v_v652_1029_ = lean_uint64_add(v_v651_1028_, v_v635_1009_);
v_v653_1030_ = lean_uint64_complement(v_v652_1029_);
v_v654_1031_ = lean_uint64_land(v_v653_1030_, v_v635_1009_);
v_v655_1032_ = lean_uint64_shift_right(v_v654_1031_, v___x_440_);
v_v656_1033_ = lean_uint64_add(v_v655_1032_, v_v639_1013_);
v_v657_1034_ = lean_uint64_complement(v_v656_1033_);
v_v658_1035_ = lean_uint64_land(v_v657_1034_, v_v639_1013_);
v_v659_1036_ = lean_uint64_shift_right(v_v658_1035_, v___x_440_);
v_v660_1037_ = lean_uint64_add(v_v659_1036_, v_v643_1017_);
v___x_1038_ = 18446744069414583342ULL;
v_v661_1039_ = lean_uint64_sub(v___x_1038_, v_v648_1025_);
v_v662_1040_ = lean_uint64_land(v_v661_1039_, v_v648_1025_);
v_v663_1041_ = lean_uint64_shift_right(v_v662_1040_, v___x_440_);
v_v664_1042_ = lean_uint64_add(v_v663_1041_, v_v652_1029_);
v_v665_1043_ = lean_uint64_complement(v_v664_1042_);
v_v666_1044_ = lean_uint64_land(v_v665_1043_, v_v652_1029_);
v_v667_1045_ = lean_uint64_shift_right(v_v666_1044_, v___x_440_);
v_v668_1046_ = lean_uint64_add(v_v667_1045_, v_v656_1033_);
v_v669_1047_ = lean_uint64_complement(v_v668_1046_);
v_v670_1048_ = lean_uint64_land(v_v669_1047_, v_v656_1033_);
v_v671_1049_ = lean_uint64_shift_right(v_v670_1048_, v___x_440_);
v_v672_1050_ = lean_uint64_add(v_v671_1049_, v_v660_1037_);
v_v673_1051_ = lean_uint64_complement(v_v672_1050_);
v_v674_1052_ = lean_uint64_add(v___x_1023_, v_v648_1025_);
v_v675_1053_ = lean_uint64_land(v_v660_1037_, v_v673_1051_);
v_v676_1054_ = lean_uint64_shift_right(v_v675_1053_, v___x_440_);
v___x_1055_ = 1ULL;
v_v677_1056_ = lean_uint64_land(v_v676_1054_, v___x_1055_);
v_v678_1057_ = lean_uint64_xor(v_v660_1037_, v_v672_1050_);
v_v679_1058_ = lean_uint64_xor(v_v677_1056_, v___x_1055_);
v_v680_1059_ = lean_uint64_sub(v___x_1020_, v_v679_1058_);
v_v681_1060_ = lean_uint64_land(v_v678_1057_, v_v680_1059_);
v_v682_1061_ = lean_uint64_xor(v_v672_1050_, v_v681_1060_);
v_v683_1062_ = lean_uint64_xor(v_v656_1033_, v_v668_1046_);
v_v684_1063_ = lean_uint64_land(v_v683_1062_, v_v680_1059_);
v_v685_1064_ = lean_uint64_xor(v_v668_1046_, v_v684_1063_);
v_v686_1065_ = lean_uint64_xor(v_v652_1029_, v_v664_1042_);
v_v687_1066_ = lean_uint64_land(v_v686_1065_, v_v680_1059_);
v_v688_1067_ = lean_uint64_xor(v_v664_1042_, v_v687_1066_);
v_v689_1068_ = lean_uint64_xor(v_v648_1025_, v_v674_1052_);
v_v690_1069_ = lean_uint64_land(v_v689_1068_, v_v680_1059_);
v_v691_1070_ = lean_uint64_xor(v_v674_1052_, v_v690_1069_);
if (v_isShared_378_ == 0)
{
v___x_1072_ = v___x_377_;
goto v_reusejp_1071_;
}
else
{
lean_object* v_reuseFailAlloc_1073_; 
v_reuseFailAlloc_1073_ = lean_alloc_ctor(0, 0, 32);
v___x_1072_ = v_reuseFailAlloc_1073_;
goto v_reusejp_1071_;
}
v_reusejp_1071_:
{
lean_ctor_set_uint64(v___x_1072_, 0, v_v691_1070_);
lean_ctor_set_uint64(v___x_1072_, 8, v_v688_1067_);
lean_ctor_set_uint64(v___x_1072_, 16, v_v685_1064_);
lean_ctor_set_uint64(v___x_1072_, 24, v_v682_1061_);
return v___x_1072_;
}
}
}
}
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O3__p1_feMulMaskO3P1___boxed(lean_object* v_a_1075_, lean_object* v_b_1076_){
_start:
{
lean_object* v_res_1077_; 
v_res_1077_ = l_RoundTripX64_mask__u64__O3__p1_feMulMaskO3P1(v_a_1075_, v_b_1076_);
lean_dec_ref(v_a_1075_);
return v_res_1077_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_siloasm_SecpCt_Field(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Gen__mask__u64__O3__p1(uint8_t builtin) {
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
