// Lean compiler output
// Module: Gen_ite_u64_O2_p3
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
uint64_t lean_uint64_xor(uint64_t, uint64_t);
uint64_t lean_uint64_complement(uint64_t);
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
LEAN_EXPORT lean_object* l_RoundTripX64_ite__u64__O2__p3_feAddIteO2P3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_RoundTripX64_ite__u64__O2__p3_feAddIteO2P3___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_RoundTripX64_ite__u64__O2__p3_feChooseIteO2P3(uint64_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_RoundTripX64_ite__u64__O2__p3_feChooseIteO2P3___boxed(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_RoundTripX64_ite__u64__O2__p3_feAddIteO2P3(lean_object* v_a_94_, lean_object* v_b_95_){
_start:
{
uint64_t v_a0_96_; uint64_t v_a1_97_; uint64_t v_a2_98_; uint64_t v_a3_99_; uint64_t v_a0_100_; uint64_t v_a1_101_; uint64_t v_a2_102_; uint64_t v_a3_103_; lean_object* v___x_105_; uint8_t v_isShared_106_; uint8_t v_isSharedCheck_182_; 
v_a0_96_ = lean_ctor_get_uint64(v_a_94_, 0);
v_a1_97_ = lean_ctor_get_uint64(v_a_94_, 8);
v_a2_98_ = lean_ctor_get_uint64(v_a_94_, 16);
v_a3_99_ = lean_ctor_get_uint64(v_a_94_, 24);
v_a0_100_ = lean_ctor_get_uint64(v_b_95_, 0);
v_a1_101_ = lean_ctor_get_uint64(v_b_95_, 8);
v_a2_102_ = lean_ctor_get_uint64(v_b_95_, 16);
v_a3_103_ = lean_ctor_get_uint64(v_b_95_, 24);
v_isSharedCheck_182_ = !lean_is_exclusive(v_b_95_);
if (v_isSharedCheck_182_ == 0)
{
v___x_105_ = v_b_95_;
v_isShared_106_ = v_isSharedCheck_182_;
goto v_resetjp_104_;
}
else
{
lean_dec(v_b_95_);
v___x_105_ = lean_box(0);
v_isShared_106_ = v_isSharedCheck_182_;
goto v_resetjp_104_;
}
v_resetjp_104_:
{
uint64_t v_v8_107_; uint64_t v_v9_108_; uint64_t v_v10_109_; uint64_t v_v11_110_; uint64_t v_v12_111_; uint64_t v_v13_112_; uint64_t v_v14_113_; uint64_t v___x_114_; uint64_t v_v15_115_; uint64_t v_v16_116_; uint64_t v_v17_117_; uint64_t v_v18_118_; uint64_t v_v19_119_; uint64_t v_v20_120_; uint64_t v_v21_121_; uint64_t v_v22_122_; uint64_t v_v23_123_; uint64_t v_v24_124_; uint64_t v_v25_125_; uint64_t v_v26_126_; uint64_t v_v27_127_; uint64_t v_v28_128_; uint64_t v_v29_129_; uint64_t v_v30_130_; uint64_t v_v31_131_; uint64_t v_v32_132_; uint64_t v_v33_133_; uint64_t v_v34_134_; uint64_t v_v35_135_; uint64_t v_v36_136_; uint64_t v_v37_137_; uint64_t v___x_138_; uint64_t v___x_139_; uint64_t v_v38_140_; uint64_t v___x_141_; uint64_t v_v39_142_; uint64_t v_v40_143_; uint64_t v_v41_144_; uint64_t v_v42_145_; uint64_t v_v43_146_; uint64_t v_v44_147_; uint64_t v_v45_148_; uint64_t v_v46_149_; uint64_t v_v47_150_; uint64_t v_v48_151_; uint64_t v_v49_152_; uint64_t v_v50_153_; uint64_t v_v51_154_; uint64_t v_v52_155_; uint64_t v___x_156_; uint64_t v_v53_157_; uint64_t v_v54_158_; uint64_t v_v55_159_; uint64_t v_v56_160_; uint64_t v_v57_161_; uint64_t v_v58_162_; uint64_t v_v59_163_; uint64_t v_v60_164_; uint64_t v_v61_165_; uint64_t v_v62_166_; uint64_t v_v63_167_; uint64_t v_v64_168_; uint64_t v_v65_169_; uint64_t v_v66_170_; uint64_t v_v67_171_; uint64_t v___x_172_; uint64_t v_v68_173_; uint8_t v___x_174_; 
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
v_v65_169_ = lean_uint64_complement(v_v52_155_);
v_v66_170_ = lean_uint64_lor(v_v65_169_, v_v64_168_);
v_v67_171_ = lean_uint64_shift_right(v_v66_170_, v___x_114_);
v___x_172_ = 1ULL;
v_v68_173_ = lean_uint64_land(v_v67_171_, v___x_172_);
v___x_174_ = lean_uint64_dec_eq(v_v68_173_, v___x_138_);
if (v___x_174_ == 0)
{
lean_object* v___x_176_; 
if (v_isShared_106_ == 0)
{
v___x_176_ = v___x_105_;
goto v_reusejp_175_;
}
else
{
lean_object* v_reuseFailAlloc_177_; 
v_reuseFailAlloc_177_ = lean_alloc_ctor(0, 0, 32);
v___x_176_ = v_reuseFailAlloc_177_;
goto v_reusejp_175_;
}
v_reusejp_175_:
{
lean_ctor_set_uint64(v___x_176_, 0, v_v40_143_);
lean_ctor_set_uint64(v___x_176_, 8, v_v44_147_);
lean_ctor_set_uint64(v___x_176_, 16, v_v48_151_);
lean_ctor_set_uint64(v___x_176_, 24, v_v52_155_);
return v___x_176_;
}
}
else
{
uint64_t v_v78_178_; lean_object* v___x_180_; 
v_v78_178_ = lean_uint64_add(v_v40_143_, v___x_141_);
if (v_isShared_106_ == 0)
{
v___x_180_ = v___x_105_;
goto v_reusejp_179_;
}
else
{
lean_object* v_reuseFailAlloc_181_; 
v_reuseFailAlloc_181_ = lean_alloc_ctor(0, 0, 32);
v___x_180_ = v_reuseFailAlloc_181_;
goto v_reusejp_179_;
}
v_reusejp_179_:
{
lean_ctor_set_uint64(v___x_180_, 0, v_v78_178_);
lean_ctor_set_uint64(v___x_180_, 8, v_v56_160_);
lean_ctor_set_uint64(v___x_180_, 16, v_v60_164_);
lean_ctor_set_uint64(v___x_180_, 24, v_v64_168_);
return v___x_180_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_RoundTripX64_ite__u64__O2__p3_feAddIteO2P3___boxed(lean_object* v_a_183_, lean_object* v_b_184_){
_start:
{
lean_object* v_res_185_; 
v_res_185_ = l_RoundTripX64_ite__u64__O2__p3_feAddIteO2P3(v_a_183_, v_b_184_);
lean_dec_ref(v_a_183_);
return v_res_185_;
}
}
LEAN_EXPORT lean_object* l_RoundTripX64_ite__u64__O2__p3_feChooseIteO2P3(uint64_t v_m_186_, lean_object* v_a_187_, lean_object* v_b_188_){
_start:
{
uint64_t v___x_189_; uint64_t v___x_190_; uint64_t v___x_191_; uint64_t v___x_192_; uint64_t v___x_193_; uint64_t v___x_194_; uint64_t v___x_195_; uint64_t v___x_196_; uint64_t v_v10_197_; uint64_t v___x_198_; uint8_t v___x_199_; 
v___x_189_ = 1ULL;
v___x_190_ = lean_uint64_complement(v_m_186_);
v___x_191_ = lean_uint64_land(v___x_190_, v___x_189_);
v___x_192_ = lean_uint64_lor(v___x_190_, v___x_189_);
v___x_193_ = lean_uint64_sub(v_m_186_, v___x_189_);
v___x_194_ = lean_uint64_land(v___x_192_, v___x_193_);
v___x_195_ = lean_uint64_lor(v___x_191_, v___x_194_);
v___x_196_ = 63ULL;
v_v10_197_ = lean_uint64_shift_right(v___x_195_, v___x_196_);
v___x_198_ = 0ULL;
v___x_199_ = lean_uint64_dec_eq(v_v10_197_, v___x_198_);
if (v___x_199_ == 0)
{
lean_inc_ref(v_b_188_);
return v_b_188_;
}
else
{
lean_inc_ref(v_a_187_);
return v_a_187_;
}
}
}
LEAN_EXPORT lean_object* l_RoundTripX64_ite__u64__O2__p3_feChooseIteO2P3___boxed(lean_object* v_m_200_, lean_object* v_a_201_, lean_object* v_b_202_){
_start:
{
uint64_t v_m_boxed_203_; lean_object* v_res_204_; 
v_m_boxed_203_ = lean_unbox_uint64(v_m_200_);
lean_dec_ref(v_m_200_);
v_res_204_ = l_RoundTripX64_ite__u64__O2__p3_feChooseIteO2P3(v_m_boxed_203_, v_a_201_, v_b_202_);
lean_dec_ref(v_b_202_);
lean_dec_ref(v_a_201_);
return v_res_204_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_siloasm_SecpCt_Field(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Gen__ite__u64__O2__p3(uint8_t builtin) {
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
