// Lean compiler output
// Module: Gen_mask_u64_O2_p1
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
uint64_t lean_uint64_complement(uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
uint64_t lean_uint64_mul(uint64_t, uint64_t);
uint64_t lean_uint64_add(uint64_t, uint64_t);
uint8_t lean_uint64_dec_eq(uint64_t, uint64_t);
LEAN_EXPORT uint64_t l_rtUlt64(uint64_t, uint64_t);
LEAN_EXPORT lean_object* l_rtUlt64___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_rtSlt64(uint64_t, uint64_t);
LEAN_EXPORT lean_object* l_rtSlt64___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_rtMulh64(uint64_t, uint64_t);
LEAN_EXPORT lean_object* l_rtMulh64___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_rtAshr64(uint64_t, uint64_t);
LEAN_EXPORT lean_object* l_rtAshr64___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O2__p1_feAddMaskO2P1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O2__p1_feAddMaskO2P1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O2__p1_feSubMaskO2P1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O2__p1_feSubMaskO2P1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O2__p1_feChooseMaskO2P1(uint64_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O2__p1_feChooseMaskO2P1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_RoundTripX64_mask__u64__O2__p1_feSameMaskO2P1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O2__p1_feSameMaskO2P1___boxed(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O2__p1_feAddMaskO2P1(lean_object* v_a_94_, lean_object* v_b_95_){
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
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O2__p1_feAddMaskO2P1___boxed(lean_object* v_a_193_, lean_object* v_b_194_){
_start:
{
lean_object* v_res_195_; 
v_res_195_ = l_RoundTripX64_mask__u64__O2__p1_feAddMaskO2P1(v_a_193_, v_b_194_);
lean_dec_ref(v_a_193_);
return v_res_195_;
}
}
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O2__p1_feSubMaskO2P1(lean_object* v_a_196_, lean_object* v_b_197_){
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
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O2__p1_feSubMaskO2P1___boxed(lean_object* v_a_268_, lean_object* v_b_269_){
_start:
{
lean_object* v_res_270_; 
v_res_270_ = l_RoundTripX64_mask__u64__O2__p1_feSubMaskO2P1(v_a_268_, v_b_269_);
lean_dec_ref(v_a_268_);
return v_res_270_;
}
}
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O2__p1_feChooseMaskO2P1(uint64_t v_m_271_, lean_object* v_a_272_, lean_object* v_b_273_){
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
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O2__p1_feChooseMaskO2P1___boxed(lean_object* v_m_302_, lean_object* v_a_303_, lean_object* v_b_304_){
_start:
{
uint64_t v_m_boxed_305_; lean_object* v_res_306_; 
v_m_boxed_305_ = lean_unbox_uint64(v_m_302_);
lean_dec_ref(v_m_302_);
v_res_306_ = l_RoundTripX64_mask__u64__O2__p1_feChooseMaskO2P1(v_m_boxed_305_, v_a_303_, v_b_304_);
lean_dec_ref(v_a_303_);
return v_res_306_;
}
}
LEAN_EXPORT uint8_t l_RoundTripX64_mask__u64__O2__p1_feSameMaskO2P1(lean_object* v_a_307_, lean_object* v_b_308_){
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
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O2__p1_feSameMaskO2P1___boxed(lean_object* v_a_362_, lean_object* v_b_363_){
_start:
{
uint8_t v_res_364_; lean_object* v_r_365_; 
v_res_364_ = l_RoundTripX64_mask__u64__O2__p1_feSameMaskO2P1(v_a_362_, v_b_363_);
lean_dec_ref(v_b_363_);
lean_dec_ref(v_a_362_);
v_r_365_ = lean_box(v_res_364_);
return v_r_365_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_siloasm_SecpCt_Field(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Gen__mask__u64__O2__p1(uint8_t builtin) {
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
