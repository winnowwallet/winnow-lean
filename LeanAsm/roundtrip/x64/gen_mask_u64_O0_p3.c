// Lean compiler output
// Module: Gen_mask_u64_O0_p3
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
uint8_t lean_uint64_dec_eq(uint64_t, uint64_t);
uint64_t lean_uint64_mul(uint64_t, uint64_t);
uint64_t lean_uint64_add(uint64_t, uint64_t);
LEAN_EXPORT uint64_t l_rtUlt64(uint64_t, uint64_t);
LEAN_EXPORT lean_object* l_rtUlt64___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_rtSlt64(uint64_t, uint64_t);
LEAN_EXPORT lean_object* l_rtSlt64___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_rtMulh64(uint64_t, uint64_t);
LEAN_EXPORT lean_object* l_rtMulh64___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_rtAshr64(uint64_t, uint64_t);
LEAN_EXPORT lean_object* l_rtAshr64___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O0__p3_feAddMaskO0P3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O0__p3_feAddMaskO0P3___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O0__p3_feSubMaskO0P3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O0__p3_feSubMaskO0P3___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O0__p3_feChooseMaskO0P3(uint64_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O0__p3_feChooseMaskO0P3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_RoundTripX64_mask__u64__O0__p3_feSameMaskO0P3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O0__p3_feSameMaskO0P3___boxed(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O0__p3_feAddMaskO0P3(lean_object* v_a_94_, lean_object* v_b_95_){
_start:
{
uint64_t v_a0_96_; uint64_t v_a1_97_; uint64_t v_a2_98_; uint64_t v_a3_99_; uint64_t v_a0_100_; uint64_t v_a1_101_; uint64_t v_a2_102_; uint64_t v_a3_103_; lean_object* v___x_105_; uint8_t v_isShared_106_; uint8_t v_isSharedCheck_195_; 
v_a0_96_ = lean_ctor_get_uint64(v_a_94_, 0);
v_a1_97_ = lean_ctor_get_uint64(v_a_94_, 8);
v_a2_98_ = lean_ctor_get_uint64(v_a_94_, 16);
v_a3_99_ = lean_ctor_get_uint64(v_a_94_, 24);
v_a0_100_ = lean_ctor_get_uint64(v_b_95_, 0);
v_a1_101_ = lean_ctor_get_uint64(v_b_95_, 8);
v_a2_102_ = lean_ctor_get_uint64(v_b_95_, 16);
v_a3_103_ = lean_ctor_get_uint64(v_b_95_, 24);
v_isSharedCheck_195_ = !lean_is_exclusive(v_b_95_);
if (v_isSharedCheck_195_ == 0)
{
v___x_105_ = v_b_95_;
v_isShared_106_ = v_isSharedCheck_195_;
goto v_resetjp_104_;
}
else
{
lean_dec(v_b_95_);
v___x_105_ = lean_box(0);
v_isShared_106_ = v_isSharedCheck_195_;
goto v_resetjp_104_;
}
v_resetjp_104_:
{
uint64_t v_v45_107_; uint64_t v_v55_108_; uint64_t v_v59_109_; uint64_t v_v63_110_; uint64_t v_v67_111_; uint64_t v_v71_112_; uint64_t v___x_113_; uint64_t v_v73_114_; uint64_t v_v82_115_; uint64_t v_v92_116_; uint64_t v_v102_117_; uint64_t v_v106_118_; uint64_t v_v110_119_; uint64_t v_v114_120_; uint64_t v_v118_121_; uint64_t v_v120_122_; uint64_t v_v129_123_; uint64_t v_v139_124_; uint64_t v_v149_125_; uint64_t v_v153_126_; uint64_t v_v157_127_; uint64_t v_v161_128_; uint64_t v_v165_129_; uint64_t v_v167_130_; uint64_t v_v176_131_; uint64_t v_v186_132_; uint64_t v_v196_133_; uint64_t v_v200_134_; uint64_t v_v204_135_; uint64_t v_v208_136_; uint64_t v_v212_137_; uint64_t v_v214_138_; uint64_t v___x_139_; uint64_t v_v223_140_; uint64_t v___x_141_; uint64_t v_v231_142_; uint64_t v_v235_143_; uint64_t v_v245_144_; uint64_t v_v249_145_; uint64_t v_v253_146_; uint64_t v_v257_147_; uint64_t v_v261_148_; uint64_t v_v263_149_; uint64_t v_v272_150_; uint64_t v_v282_151_; uint64_t v_v286_152_; uint64_t v_v288_153_; uint64_t v_v297_154_; uint64_t v_v307_155_; uint64_t v_v311_156_; uint64_t v_v313_157_; uint64_t v_v322_158_; uint64_t v_v332_159_; uint64_t v_v342_160_; uint64_t v_v346_161_; uint64_t v_v350_162_; uint64_t v_v354_163_; uint64_t v_v358_164_; uint64_t v_v360_165_; uint64_t v_v369_166_; uint64_t v_v379_167_; uint64_t v_v383_168_; uint64_t v_v385_169_; uint64_t v_v394_170_; uint64_t v_v404_171_; uint64_t v_v408_172_; uint64_t v_v410_173_; uint64_t v_v419_174_; uint64_t v_v429_175_; uint64_t v_v433_176_; uint64_t v_v435_177_; uint64_t v_v444_178_; uint64_t v_v452_179_; uint64_t v_v456_180_; uint64_t v_v460_181_; uint64_t v_v464_182_; uint64_t v_v468_183_; uint64_t v_v472_184_; uint64_t v_v476_185_; uint64_t v_v480_186_; uint64_t v_v484_187_; uint64_t v_v488_188_; uint64_t v_v492_189_; uint64_t v_v496_190_; uint64_t v_v500_191_; lean_object* v___x_193_; 
v_v45_107_ = lean_uint64_add(v_a0_96_, v_a0_100_);
v_v55_108_ = lean_uint64_land(v_a0_96_, v_a0_100_);
v_v59_109_ = lean_uint64_lor(v_a0_96_, v_a0_100_);
v_v63_110_ = lean_uint64_complement(v_v45_107_);
v_v67_111_ = lean_uint64_land(v_v59_109_, v_v63_110_);
v_v71_112_ = lean_uint64_lor(v_v55_108_, v_v67_111_);
v___x_113_ = 63ULL;
v_v73_114_ = lean_uint64_shift_right(v_v71_112_, v___x_113_);
v_v82_115_ = lean_uint64_add(v_a1_97_, v_a1_101_);
v_v92_116_ = lean_uint64_add(v_v82_115_, v_v73_114_);
v_v102_117_ = lean_uint64_land(v_a1_97_, v_a1_101_);
v_v106_118_ = lean_uint64_lor(v_a1_97_, v_a1_101_);
v_v110_119_ = lean_uint64_complement(v_v92_116_);
v_v114_120_ = lean_uint64_land(v_v106_118_, v_v110_119_);
v_v118_121_ = lean_uint64_lor(v_v102_117_, v_v114_120_);
v_v120_122_ = lean_uint64_shift_right(v_v118_121_, v___x_113_);
v_v129_123_ = lean_uint64_add(v_a2_98_, v_a2_102_);
v_v139_124_ = lean_uint64_add(v_v129_123_, v_v120_122_);
v_v149_125_ = lean_uint64_land(v_a2_98_, v_a2_102_);
v_v153_126_ = lean_uint64_lor(v_a2_98_, v_a2_102_);
v_v157_127_ = lean_uint64_complement(v_v139_124_);
v_v161_128_ = lean_uint64_land(v_v153_126_, v_v157_127_);
v_v165_129_ = lean_uint64_lor(v_v149_125_, v_v161_128_);
v_v167_130_ = lean_uint64_shift_right(v_v165_129_, v___x_113_);
v_v176_131_ = lean_uint64_add(v_a3_99_, v_a3_103_);
v_v186_132_ = lean_uint64_add(v_v176_131_, v_v167_130_);
v_v196_133_ = lean_uint64_land(v_a3_99_, v_a3_103_);
v_v200_134_ = lean_uint64_lor(v_a3_99_, v_a3_103_);
v_v204_135_ = lean_uint64_complement(v_v186_132_);
v_v208_136_ = lean_uint64_land(v_v200_134_, v_v204_135_);
v_v212_137_ = lean_uint64_lor(v_v196_133_, v_v208_136_);
v_v214_138_ = lean_uint64_shift_right(v_v212_137_, v___x_113_);
v___x_139_ = 0ULL;
v_v223_140_ = lean_uint64_sub(v___x_139_, v_v214_138_);
v___x_141_ = 4294968273ULL;
v_v231_142_ = lean_uint64_land(v___x_141_, v_v223_140_);
v_v235_143_ = lean_uint64_add(v_v45_107_, v_v231_142_);
v_v245_144_ = lean_uint64_land(v_v45_107_, v_v231_142_);
v_v249_145_ = lean_uint64_lor(v_v45_107_, v_v231_142_);
v_v253_146_ = lean_uint64_complement(v_v235_143_);
v_v257_147_ = lean_uint64_land(v_v249_145_, v_v253_146_);
v_v261_148_ = lean_uint64_lor(v_v245_144_, v_v257_147_);
v_v263_149_ = lean_uint64_shift_right(v_v261_148_, v___x_113_);
v_v272_150_ = lean_uint64_add(v_v92_116_, v_v263_149_);
v_v282_151_ = lean_uint64_complement(v_v272_150_);
v_v286_152_ = lean_uint64_land(v_v92_116_, v_v282_151_);
v_v288_153_ = lean_uint64_shift_right(v_v286_152_, v___x_113_);
v_v297_154_ = lean_uint64_add(v_v139_124_, v_v288_153_);
v_v307_155_ = lean_uint64_complement(v_v297_154_);
v_v311_156_ = lean_uint64_land(v_v139_124_, v_v307_155_);
v_v313_157_ = lean_uint64_shift_right(v_v311_156_, v___x_113_);
v_v322_158_ = lean_uint64_add(v_v186_132_, v_v313_157_);
v_v332_159_ = lean_uint64_add(v_v235_143_, v___x_141_);
v_v342_160_ = lean_uint64_land(v_v235_143_, v___x_141_);
v_v346_161_ = lean_uint64_lor(v_v235_143_, v___x_141_);
v_v350_162_ = lean_uint64_complement(v_v332_159_);
v_v354_163_ = lean_uint64_land(v_v346_161_, v_v350_162_);
v_v358_164_ = lean_uint64_lor(v_v342_160_, v_v354_163_);
v_v360_165_ = lean_uint64_shift_right(v_v358_164_, v___x_113_);
v_v369_166_ = lean_uint64_add(v_v272_150_, v_v360_165_);
v_v379_167_ = lean_uint64_complement(v_v369_166_);
v_v383_168_ = lean_uint64_land(v_v272_150_, v_v379_167_);
v_v385_169_ = lean_uint64_shift_right(v_v383_168_, v___x_113_);
v_v394_170_ = lean_uint64_add(v_v297_154_, v_v385_169_);
v_v404_171_ = lean_uint64_complement(v_v394_170_);
v_v408_172_ = lean_uint64_land(v_v297_154_, v_v404_171_);
v_v410_173_ = lean_uint64_shift_right(v_v408_172_, v___x_113_);
v_v419_174_ = lean_uint64_add(v_v322_158_, v_v410_173_);
v_v429_175_ = lean_uint64_complement(v_v419_174_);
v_v433_176_ = lean_uint64_land(v_v322_158_, v_v429_175_);
v_v435_177_ = lean_uint64_shift_right(v_v433_176_, v___x_113_);
v_v444_178_ = lean_uint64_sub(v___x_139_, v_v435_177_);
v_v452_179_ = lean_uint64_land(v_v332_159_, v_v444_178_);
v_v456_180_ = lean_uint64_complement(v_v444_178_);
v_v460_181_ = lean_uint64_land(v_v235_143_, v_v456_180_);
v_v464_182_ = lean_uint64_lor(v_v452_179_, v_v460_181_);
v_v468_183_ = lean_uint64_land(v_v369_166_, v_v444_178_);
v_v472_184_ = lean_uint64_land(v_v272_150_, v_v456_180_);
v_v476_185_ = lean_uint64_lor(v_v468_183_, v_v472_184_);
v_v480_186_ = lean_uint64_land(v_v394_170_, v_v444_178_);
v_v484_187_ = lean_uint64_land(v_v297_154_, v_v456_180_);
v_v488_188_ = lean_uint64_lor(v_v480_186_, v_v484_187_);
v_v492_189_ = lean_uint64_land(v_v419_174_, v_v444_178_);
v_v496_190_ = lean_uint64_land(v_v322_158_, v_v456_180_);
v_v500_191_ = lean_uint64_lor(v_v492_189_, v_v496_190_);
if (v_isShared_106_ == 0)
{
v___x_193_ = v___x_105_;
goto v_reusejp_192_;
}
else
{
lean_object* v_reuseFailAlloc_194_; 
v_reuseFailAlloc_194_ = lean_alloc_ctor(0, 0, 32);
v___x_193_ = v_reuseFailAlloc_194_;
goto v_reusejp_192_;
}
v_reusejp_192_:
{
lean_ctor_set_uint64(v___x_193_, 0, v_v464_182_);
lean_ctor_set_uint64(v___x_193_, 8, v_v476_185_);
lean_ctor_set_uint64(v___x_193_, 16, v_v488_188_);
lean_ctor_set_uint64(v___x_193_, 24, v_v500_191_);
return v___x_193_;
}
}
}
}
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O0__p3_feAddMaskO0P3___boxed(lean_object* v_a_196_, lean_object* v_b_197_){
_start:
{
lean_object* v_res_198_; 
v_res_198_ = l_RoundTripX64_mask__u64__O0__p3_feAddMaskO0P3(v_a_196_, v_b_197_);
lean_dec_ref(v_a_196_);
return v_res_198_;
}
}
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O0__p3_feSubMaskO0P3(lean_object* v_a_199_, lean_object* v_b_200_){
_start:
{
uint64_t v_a0_201_; uint64_t v_a1_202_; uint64_t v_a2_203_; uint64_t v_a3_204_; uint64_t v_a0_205_; uint64_t v_a1_206_; uint64_t v_a2_207_; uint64_t v_a3_208_; lean_object* v___x_210_; uint8_t v_isShared_211_; uint8_t v_isSharedCheck_267_; 
v_a0_201_ = lean_ctor_get_uint64(v_a_199_, 0);
v_a1_202_ = lean_ctor_get_uint64(v_a_199_, 8);
v_a2_203_ = lean_ctor_get_uint64(v_a_199_, 16);
v_a3_204_ = lean_ctor_get_uint64(v_a_199_, 24);
v_a0_205_ = lean_ctor_get_uint64(v_b_200_, 0);
v_a1_206_ = lean_ctor_get_uint64(v_b_200_, 8);
v_a2_207_ = lean_ctor_get_uint64(v_b_200_, 16);
v_a3_208_ = lean_ctor_get_uint64(v_b_200_, 24);
v_isSharedCheck_267_ = !lean_is_exclusive(v_b_200_);
if (v_isSharedCheck_267_ == 0)
{
v___x_210_ = v_b_200_;
v_isShared_211_ = v_isSharedCheck_267_;
goto v_resetjp_209_;
}
else
{
lean_dec(v_b_200_);
v___x_210_ = lean_box(0);
v_isShared_211_ = v_isSharedCheck_267_;
goto v_resetjp_209_;
}
v_resetjp_209_:
{
uint64_t v_v45_212_; uint64_t v_v55_213_; uint64_t v_v59_214_; uint64_t v_v63_215_; uint64_t v_v67_216_; uint64_t v_v71_217_; uint64_t v___x_218_; uint64_t v_v73_219_; uint64_t v_v82_220_; uint64_t v_v92_221_; uint64_t v_v102_222_; uint64_t v_v106_223_; uint64_t v_v110_224_; uint64_t v_v114_225_; uint64_t v_v118_226_; uint64_t v_v120_227_; uint64_t v_v129_228_; uint64_t v_v139_229_; uint64_t v_v149_230_; uint64_t v_v153_231_; uint64_t v_v157_232_; uint64_t v_v161_233_; uint64_t v_v165_234_; uint64_t v_v167_235_; uint64_t v_v176_236_; uint64_t v_v186_237_; uint64_t v_v196_238_; uint64_t v_v200_239_; uint64_t v_v204_240_; uint64_t v_v208_241_; uint64_t v_v212_242_; uint64_t v_v214_243_; uint64_t v___x_244_; uint64_t v_v223_245_; uint64_t v___x_246_; uint64_t v_v231_247_; uint64_t v_v235_248_; uint64_t v_v245_249_; uint64_t v_v249_250_; uint64_t v_v253_251_; uint64_t v_v257_252_; uint64_t v_v261_253_; uint64_t v_v263_254_; uint64_t v_v272_255_; uint64_t v_v282_256_; uint64_t v_v286_257_; uint64_t v_v288_258_; uint64_t v_v297_259_; uint64_t v_v307_260_; uint64_t v_v311_261_; uint64_t v_v313_262_; uint64_t v_v322_263_; lean_object* v___x_265_; 
v_v45_212_ = lean_uint64_sub(v_a0_201_, v_a0_205_);
v_v55_213_ = lean_uint64_complement(v_a0_201_);
v_v59_214_ = lean_uint64_land(v_v55_213_, v_a0_205_);
v_v63_215_ = lean_uint64_lor(v_v55_213_, v_a0_205_);
v_v67_216_ = lean_uint64_land(v_v63_215_, v_v45_212_);
v_v71_217_ = lean_uint64_lor(v_v59_214_, v_v67_216_);
v___x_218_ = 63ULL;
v_v73_219_ = lean_uint64_shift_right(v_v71_217_, v___x_218_);
v_v82_220_ = lean_uint64_sub(v_a1_202_, v_a1_206_);
v_v92_221_ = lean_uint64_sub(v_v82_220_, v_v73_219_);
v_v102_222_ = lean_uint64_complement(v_a1_202_);
v_v106_223_ = lean_uint64_land(v_v102_222_, v_a1_206_);
v_v110_224_ = lean_uint64_lor(v_v102_222_, v_a1_206_);
v_v114_225_ = lean_uint64_land(v_v110_224_, v_v92_221_);
v_v118_226_ = lean_uint64_lor(v_v106_223_, v_v114_225_);
v_v120_227_ = lean_uint64_shift_right(v_v118_226_, v___x_218_);
v_v129_228_ = lean_uint64_sub(v_a2_203_, v_a2_207_);
v_v139_229_ = lean_uint64_sub(v_v129_228_, v_v120_227_);
v_v149_230_ = lean_uint64_complement(v_a2_203_);
v_v153_231_ = lean_uint64_land(v_v149_230_, v_a2_207_);
v_v157_232_ = lean_uint64_lor(v_v149_230_, v_a2_207_);
v_v161_233_ = lean_uint64_land(v_v157_232_, v_v139_229_);
v_v165_234_ = lean_uint64_lor(v_v153_231_, v_v161_233_);
v_v167_235_ = lean_uint64_shift_right(v_v165_234_, v___x_218_);
v_v176_236_ = lean_uint64_sub(v_a3_204_, v_a3_208_);
v_v186_237_ = lean_uint64_sub(v_v176_236_, v_v167_235_);
v_v196_238_ = lean_uint64_complement(v_a3_204_);
v_v200_239_ = lean_uint64_land(v_v196_238_, v_a3_208_);
v_v204_240_ = lean_uint64_lor(v_v196_238_, v_a3_208_);
v_v208_241_ = lean_uint64_land(v_v204_240_, v_v186_237_);
v_v212_242_ = lean_uint64_lor(v_v200_239_, v_v208_241_);
v_v214_243_ = lean_uint64_shift_right(v_v212_242_, v___x_218_);
v___x_244_ = 0ULL;
v_v223_245_ = lean_uint64_sub(v___x_244_, v_v214_243_);
v___x_246_ = 4294968273ULL;
v_v231_247_ = lean_uint64_land(v___x_246_, v_v223_245_);
v_v235_248_ = lean_uint64_sub(v_v45_212_, v_v231_247_);
v_v245_249_ = lean_uint64_complement(v_v45_212_);
v_v249_250_ = lean_uint64_land(v_v245_249_, v_v231_247_);
v_v253_251_ = lean_uint64_lor(v_v245_249_, v_v231_247_);
v_v257_252_ = lean_uint64_land(v_v253_251_, v_v235_248_);
v_v261_253_ = lean_uint64_lor(v_v249_250_, v_v257_252_);
v_v263_254_ = lean_uint64_shift_right(v_v261_253_, v___x_218_);
v_v272_255_ = lean_uint64_sub(v_v92_221_, v_v263_254_);
v_v282_256_ = lean_uint64_complement(v_v92_221_);
v_v286_257_ = lean_uint64_land(v_v282_256_, v_v272_255_);
v_v288_258_ = lean_uint64_shift_right(v_v286_257_, v___x_218_);
v_v297_259_ = lean_uint64_sub(v_v139_229_, v_v288_258_);
v_v307_260_ = lean_uint64_complement(v_v139_229_);
v_v311_261_ = lean_uint64_land(v_v307_260_, v_v297_259_);
v_v313_262_ = lean_uint64_shift_right(v_v311_261_, v___x_218_);
v_v322_263_ = lean_uint64_sub(v_v186_237_, v_v313_262_);
if (v_isShared_211_ == 0)
{
v___x_265_ = v___x_210_;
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
lean_ctor_set_uint64(v___x_265_, 0, v_v235_248_);
lean_ctor_set_uint64(v___x_265_, 8, v_v272_255_);
lean_ctor_set_uint64(v___x_265_, 16, v_v297_259_);
lean_ctor_set_uint64(v___x_265_, 24, v_v322_263_);
return v___x_265_;
}
}
}
}
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O0__p3_feSubMaskO0P3___boxed(lean_object* v_a_268_, lean_object* v_b_269_){
_start:
{
lean_object* v_res_270_; 
v_res_270_ = l_RoundTripX64_mask__u64__O0__p3_feSubMaskO0P3(v_a_268_, v_b_269_);
lean_dec_ref(v_a_268_);
return v_res_270_;
}
}
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O0__p3_feChooseMaskO0P3(uint64_t v_m_271_, lean_object* v_a_272_, lean_object* v_b_273_){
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
uint64_t v_v46_285_; uint64_t v_v50_286_; uint64_t v_v54_287_; uint64_t v_v58_288_; uint64_t v_v62_289_; uint64_t v_v66_290_; uint64_t v_v70_291_; uint64_t v_v74_292_; uint64_t v_v78_293_; uint64_t v_v82_294_; uint64_t v_v86_295_; uint64_t v_v90_296_; uint64_t v_v94_297_; lean_object* v___x_299_; 
v_v46_285_ = lean_uint64_land(v_a0_274_, v_m_271_);
v_v50_286_ = lean_uint64_complement(v_m_271_);
v_v54_287_ = lean_uint64_land(v_a0_278_, v_v50_286_);
v_v58_288_ = lean_uint64_lor(v_v46_285_, v_v54_287_);
v_v62_289_ = lean_uint64_land(v_a1_275_, v_m_271_);
v_v66_290_ = lean_uint64_land(v_a1_279_, v_v50_286_);
v_v70_291_ = lean_uint64_lor(v_v62_289_, v_v66_290_);
v_v74_292_ = lean_uint64_land(v_a2_276_, v_m_271_);
v_v78_293_ = lean_uint64_land(v_a2_280_, v_v50_286_);
v_v82_294_ = lean_uint64_lor(v_v74_292_, v_v78_293_);
v_v86_295_ = lean_uint64_land(v_a3_277_, v_m_271_);
v_v90_296_ = lean_uint64_land(v_a3_281_, v_v50_286_);
v_v94_297_ = lean_uint64_lor(v_v86_295_, v_v90_296_);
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
lean_ctor_set_uint64(v___x_299_, 0, v_v58_288_);
lean_ctor_set_uint64(v___x_299_, 8, v_v70_291_);
lean_ctor_set_uint64(v___x_299_, 16, v_v82_294_);
lean_ctor_set_uint64(v___x_299_, 24, v_v94_297_);
return v___x_299_;
}
}
}
}
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O0__p3_feChooseMaskO0P3___boxed(lean_object* v_m_302_, lean_object* v_a_303_, lean_object* v_b_304_){
_start:
{
uint64_t v_m_boxed_305_; lean_object* v_res_306_; 
v_m_boxed_305_ = lean_unbox_uint64(v_m_302_);
lean_dec_ref(v_m_302_);
v_res_306_ = l_RoundTripX64_mask__u64__O0__p3_feChooseMaskO0P3(v_m_boxed_305_, v_a_303_, v_b_304_);
lean_dec_ref(v_a_303_);
return v_res_306_;
}
}
LEAN_EXPORT uint8_t l_RoundTripX64_mask__u64__O0__p3_feSameMaskO0P3(lean_object* v_a_307_, lean_object* v_b_308_){
_start:
{
uint64_t v_a0_309_; uint64_t v_a1_310_; uint64_t v_a2_311_; uint64_t v_a3_312_; uint64_t v_a0_313_; uint64_t v_a1_314_; uint64_t v_a2_315_; uint64_t v_a3_316_; uint64_t v_v44_317_; uint64_t v_v54_318_; uint64_t v___x_319_; uint64_t v_v58_320_; uint64_t v_v62_321_; uint64_t v_v66_322_; uint64_t v_v75_323_; uint64_t v_v79_324_; uint64_t v___x_325_; uint64_t v_v81_326_; uint64_t v___x_327_; uint64_t v_v90_328_; uint64_t v_v94_329_; uint64_t v_v98_330_; uint64_t v___x_331_; uint64_t v_v102_332_; uint64_t v_v106_333_; uint64_t v_v110_334_; uint64_t v_v114_335_; uint64_t v_v118_336_; uint64_t v_v127_337_; uint64_t v_v131_338_; uint64_t v_v133_339_; uint64_t v_v142_340_; uint64_t v_v146_341_; uint64_t v_v150_342_; uint64_t v_v154_343_; uint64_t v_v163_344_; uint64_t v_v167_345_; uint64_t v_v169_346_; uint64_t v_v178_347_; uint64_t v_v188_348_; uint64_t v_v192_349_; uint64_t v_v196_350_; uint64_t v_v200_351_; uint64_t v_v209_352_; uint64_t v_v213_353_; uint64_t v_v215_354_; uint64_t v_v224_355_; uint64_t v_v228_356_; uint64_t v_v232_357_; uint64_t v_v236_358_; uint64_t v_v240_359_; uint64_t v_v244_360_; uint64_t v_v248_361_; uint64_t v_v252_362_; uint64_t v_v261_363_; uint64_t v_v271_364_; uint64_t v_v275_365_; uint64_t v_v279_366_; uint64_t v_v283_367_; uint64_t v_v292_368_; uint64_t v_v296_369_; uint64_t v_v298_370_; uint64_t v_v307_371_; uint64_t v_v311_372_; uint64_t v_v315_373_; uint64_t v_v319_374_; uint64_t v_v323_375_; uint64_t v_v327_376_; uint64_t v_v331_377_; uint64_t v_v335_378_; uint64_t v_v344_379_; uint64_t v_v354_380_; uint64_t v_v358_381_; uint64_t v_v362_382_; uint64_t v_v366_383_; uint64_t v_v375_384_; uint64_t v_v379_385_; uint64_t v_v381_386_; uint64_t v_v390_387_; uint64_t v_v394_388_; uint64_t v_v398_389_; uint64_t v___x_390_; uint64_t v_v402_391_; uint64_t v_v406_392_; uint64_t v_v410_393_; uint64_t v_v414_394_; uint64_t v_v418_395_; uint64_t v_v422_396_; uint64_t v_v426_397_; uint64_t v_v430_398_; uint64_t v_v434_399_; uint64_t v_v438_400_; uint64_t v_v442_401_; uint64_t v_v446_402_; uint64_t v_v450_403_; uint64_t v_v454_404_; uint64_t v_v458_405_; uint64_t v_v462_406_; uint64_t v_v466_407_; uint64_t v_v475_408_; uint64_t v_v479_409_; uint64_t v_v481_410_; uint64_t v___x_411_; uint64_t v___x_412_; uint64_t v___x_413_; uint64_t v___x_414_; uint64_t v___x_415_; uint64_t v___x_416_; uint64_t v_v485_417_; uint64_t v_v490_418_; uint64_t v_v494_419_; uint64_t v_v496_420_; uint64_t v_v505_421_; uint64_t v_v509_422_; uint64_t v_v513_423_; uint64_t v_v517_424_; uint64_t v_v526_425_; uint64_t v_v530_426_; uint64_t v_v532_427_; uint64_t v_v541_428_; uint64_t v_v545_429_; uint64_t v_v549_430_; uint64_t v_v553_431_; uint64_t v_v557_432_; uint64_t v_v561_433_; uint64_t v_v565_434_; uint64_t v_v569_435_; uint64_t v_v578_436_; uint64_t v_v582_437_; uint64_t v_v584_438_; uint64_t v_v593_439_; uint64_t v_v597_440_; uint64_t v_v601_441_; uint64_t v_v605_442_; uint64_t v_v614_443_; uint64_t v_v618_444_; uint64_t v_v620_445_; uint64_t v_v629_446_; uint64_t v_v633_447_; uint64_t v_v637_448_; uint64_t v_v641_449_; uint64_t v_v645_450_; uint64_t v_v649_451_; uint64_t v_v653_452_; uint64_t v_v657_453_; uint64_t v_v666_454_; uint64_t v_v670_455_; uint64_t v_v674_456_; uint64_t v_v678_457_; uint64_t v_v682_458_; uint64_t v_v686_459_; uint64_t v_v695_460_; uint64_t v_v699_461_; uint64_t v_v701_462_; uint64_t v_v710_463_; uint64_t v_v714_464_; uint64_t v_v718_465_; uint64_t v_v722_466_; uint64_t v_v726_467_; uint64_t v_v730_468_; uint64_t v_v734_469_; uint64_t v_v738_470_; uint64_t v_v747_471_; uint64_t v_v751_472_; uint64_t v_v755_473_; uint64_t v_v759_474_; uint64_t v_v763_475_; uint64_t v_v767_476_; uint64_t v_v771_477_; uint64_t v_v775_478_; uint64_t v_v779_479_; uint64_t v_v783_480_; uint64_t v_v787_481_; uint64_t v_v796_482_; uint64_t v_v800_483_; uint64_t v_v802_484_; uint64_t v_v811_485_; uint64_t v_v815_486_; uint64_t v_v819_487_; uint64_t v_v823_488_; uint64_t v_v827_489_; uint64_t v_v831_490_; uint64_t v_v835_491_; uint64_t v_v839_492_; uint64_t v_v848_493_; uint64_t v_v852_494_; uint64_t v_v856_495_; uint64_t v_v860_496_; uint64_t v_v864_497_; uint64_t v_v868_498_; uint64_t v_v872_499_; uint64_t v_v876_500_; uint64_t v_v880_501_; uint64_t v_v884_502_; uint64_t v_v888_503_; uint64_t v_v892_504_; uint64_t v_v901_505_; uint64_t v_v905_506_; uint64_t v_v907_507_; uint64_t v_v916_508_; uint64_t v_v920_509_; uint64_t v_v924_510_; uint64_t v_v928_511_; uint64_t v_v932_512_; uint64_t v_v936_513_; uint64_t v_v940_514_; uint64_t v_v944_515_; uint64_t v_v953_516_; uint64_t v_v957_517_; uint64_t v_v961_518_; uint64_t v_v965_519_; uint64_t v_v969_520_; uint64_t v_v973_521_; uint64_t v_v977_522_; uint64_t v_v981_523_; uint64_t v_v985_524_; uint64_t v_v989_525_; uint64_t v_v993_526_; uint64_t v_v997_527_; uint64_t v_v1001_528_; uint64_t v_v1005_529_; uint64_t v_v1009_530_; uint64_t v_v1018_531_; uint64_t v_v1022_532_; uint64_t v_v1024_533_; uint64_t v_v1033_534_; uint64_t v_v1037_535_; uint64_t v_v1041_536_; uint64_t v_v1045_537_; uint64_t v_v1049_538_; uint64_t v_v1053_539_; uint64_t v_v1057_540_; uint64_t v_v1063_541_; uint64_t v_v1064_542_; uint64_t v_v1070_543_; uint64_t v_v1071_544_; uint64_t v___x_545_; uint64_t v___x_546_; uint64_t v___x_547_; uint64_t v___x_548_; uint64_t v___x_549_; uint64_t v___x_550_; uint64_t v_v1073_551_; uint64_t v_v1076_552_; uint64_t v_v1080_553_; uint64_t v_v1082_554_; uint64_t v___x_555_; uint64_t v___x_556_; uint64_t v___x_557_; uint64_t v___x_558_; uint64_t v___x_559_; uint64_t v___x_560_; uint64_t v_v1086_561_; uint64_t v_v1093_562_; uint64_t v_v1094_563_; uint64_t v_v1100_564_; uint64_t v_v1101_565_; uint64_t v___x_566_; uint64_t v___x_567_; uint64_t v___x_568_; uint64_t v___x_569_; uint64_t v_v1106_570_; uint64_t v_v1110_571_; uint64_t v_v1112_572_; uint64_t v___x_573_; uint64_t v___x_574_; uint64_t v___x_575_; uint64_t v___x_576_; uint64_t v___x_577_; uint64_t v___x_578_; uint64_t v_v1116_579_; uint64_t v_v1123_580_; uint64_t v_v1124_581_; uint64_t v_v1130_582_; uint64_t v_v1131_583_; uint64_t v___x_584_; uint64_t v___x_585_; uint64_t v___x_586_; uint64_t v___x_587_; uint64_t v_v1136_588_; uint64_t v_v1140_589_; uint64_t v_v1142_590_; uint64_t v___x_591_; uint64_t v___x_592_; uint64_t v___x_593_; uint64_t v___x_594_; uint64_t v___x_595_; uint64_t v___x_596_; uint64_t v_v1146_597_; uint64_t v_v1153_598_; uint64_t v_v1154_599_; uint64_t v_v1160_600_; uint64_t v_v1161_601_; uint64_t v___x_602_; uint64_t v___x_603_; uint64_t v___x_604_; uint64_t v___x_605_; uint64_t v_v1166_606_; uint64_t v___x_607_; uint64_t v___x_608_; uint64_t v___x_609_; uint64_t v___x_610_; uint64_t v___x_611_; uint64_t v___x_612_; uint64_t v_v1167_613_; uint64_t v_v1172_614_; uint64_t v_v1173_615_; uint64_t v_v1179_616_; uint64_t v_v1180_617_; uint64_t v___x_618_; uint64_t v___x_619_; uint64_t v___x_620_; uint64_t v___x_621_; uint64_t v_v1182_622_; uint64_t v_v1183_623_; uint64_t v_v1193_624_; uint64_t v_v1194_625_; uint64_t v_v1195_626_; uint64_t v_v1196_627_; uint64_t v___x_628_; uint64_t v___x_629_; uint64_t v___x_630_; uint64_t v___x_631_; uint64_t v___x_632_; uint64_t v___x_633_; uint64_t v_v1197_634_; uint64_t v_v1202_635_; uint64_t v_v1203_636_; uint64_t v_v1209_637_; uint64_t v_v1210_638_; uint64_t v___x_639_; uint64_t v___x_640_; uint64_t v___x_641_; uint64_t v___x_642_; uint64_t v_v1212_643_; uint64_t v_v1213_644_; uint64_t v_v1214_645_; uint64_t v_v1216_646_; uint64_t v_v1217_647_; uint64_t v_v1218_648_; uint64_t v_v1219_649_; uint64_t v_v1223_650_; uint64_t v_v1225_651_; uint64_t v___x_652_; uint64_t v___x_653_; uint64_t v___x_654_; uint64_t v___x_655_; uint64_t v___x_656_; uint64_t v___x_657_; uint64_t v_v1229_658_; uint64_t v_v1236_659_; uint64_t v_v1237_660_; uint64_t v_v1243_661_; uint64_t v_v1244_662_; uint64_t v___x_663_; uint64_t v___x_664_; uint64_t v___x_665_; uint64_t v___x_666_; uint64_t v_v1249_667_; uint64_t v_v1253_668_; uint64_t v___x_669_; uint64_t v___x_670_; uint64_t v___x_671_; uint64_t v___x_672_; uint64_t v___x_673_; uint64_t v___x_674_; uint64_t v_v1254_675_; uint64_t v_v1259_676_; uint64_t v_v1260_677_; uint64_t v_v1266_678_; uint64_t v_v1267_679_; uint64_t v___x_680_; uint64_t v___x_681_; uint64_t v___x_682_; uint64_t v___x_683_; uint64_t v_v1269_684_; uint64_t v_v1270_685_; uint64_t v_v1271_686_; uint64_t v_v1273_687_; uint64_t v_v1274_688_; uint64_t v_v1275_689_; uint64_t v_v1276_690_; uint64_t v___x_691_; uint64_t v___x_692_; uint64_t v___x_693_; uint64_t v___x_694_; uint64_t v___x_695_; uint64_t v___x_696_; uint64_t v_v1277_697_; uint64_t v_v1282_698_; uint64_t v_v1283_699_; uint64_t v_v1289_700_; uint64_t v_v1290_701_; uint64_t v___x_702_; uint64_t v___x_703_; uint64_t v___x_704_; uint64_t v___x_705_; uint64_t v_v1292_706_; uint64_t v_v1293_707_; uint64_t v_v1294_708_; uint64_t v_v1296_709_; uint64_t v_v1297_710_; uint64_t v_v1298_711_; uint64_t v_v1299_712_; uint64_t v_v1303_713_; uint64_t v_v1305_714_; uint64_t v___x_715_; uint64_t v___x_716_; uint64_t v___x_717_; uint64_t v___x_718_; uint64_t v___x_719_; uint64_t v___x_720_; uint64_t v_v1309_721_; uint64_t v_v1316_722_; uint64_t v_v1317_723_; uint64_t v_v1323_724_; uint64_t v_v1324_725_; uint64_t v___x_726_; uint64_t v___x_727_; uint64_t v___x_728_; uint64_t v___x_729_; uint64_t v_v1329_730_; uint64_t v_v1333_731_; uint64_t v___x_732_; uint64_t v___x_733_; uint64_t v___x_734_; uint64_t v___x_735_; uint64_t v___x_736_; uint64_t v___x_737_; uint64_t v_v1334_738_; uint64_t v_v1339_739_; uint64_t v_v1340_740_; uint64_t v_v1346_741_; uint64_t v_v1347_742_; uint64_t v___x_743_; uint64_t v___x_744_; uint64_t v___x_745_; uint64_t v___x_746_; uint64_t v_v1349_747_; uint64_t v_v1350_748_; uint64_t v_v1351_749_; uint64_t v_v1353_750_; uint64_t v_v1354_751_; uint64_t v_v1355_752_; uint64_t v_v1356_753_; uint64_t v___x_754_; uint64_t v___x_755_; uint64_t v___x_756_; uint64_t v___x_757_; uint64_t v___x_758_; uint64_t v___x_759_; uint64_t v_v1357_760_; uint64_t v_v1362_761_; uint64_t v_v1363_762_; uint64_t v_v1369_763_; uint64_t v_v1370_764_; uint64_t v___x_765_; uint64_t v___x_766_; uint64_t v___x_767_; uint64_t v___x_768_; uint64_t v_v1372_769_; uint64_t v_v1373_770_; uint64_t v_v1374_771_; uint64_t v_v1376_772_; uint64_t v_v1377_773_; uint64_t v_v1378_774_; uint64_t v_v1379_775_; uint64_t v_v1388_776_; uint64_t v_v1392_777_; uint64_t v_v1396_778_; uint64_t v_v1398_779_; uint64_t v___x_780_; uint64_t v___x_781_; uint64_t v___x_782_; uint64_t v___x_783_; uint64_t v___x_784_; uint64_t v___x_785_; uint64_t v_v1402_786_; uint64_t v_v1409_787_; uint64_t v_v1410_788_; uint64_t v_v1416_789_; uint64_t v_v1417_790_; uint64_t v___x_791_; uint64_t v___x_792_; uint64_t v___x_793_; uint64_t v___x_794_; uint64_t v_v1422_795_; uint64_t v_v1426_796_; uint64_t v_v1430_797_; uint64_t v_v1434_798_; uint64_t v___x_799_; uint64_t v___x_800_; uint64_t v___x_801_; uint64_t v___x_802_; uint64_t v___x_803_; uint64_t v___x_804_; uint64_t v_v1435_805_; uint64_t v_v1440_806_; uint64_t v_v1441_807_; uint64_t v_v1447_808_; uint64_t v_v1448_809_; uint64_t v___x_810_; uint64_t v___x_811_; uint64_t v___x_812_; uint64_t v___x_813_; uint64_t v_v1450_814_; uint64_t v_v1451_815_; uint64_t v_v1452_816_; uint64_t v_v1454_817_; uint64_t v_v1455_818_; uint64_t v_v1456_819_; uint64_t v_v1457_820_; uint64_t v_v1461_821_; uint64_t v_v1465_822_; uint64_t v_v1469_823_; uint64_t v___x_824_; uint64_t v___x_825_; uint64_t v___x_826_; uint64_t v___x_827_; uint64_t v___x_828_; uint64_t v___x_829_; uint64_t v_v1470_830_; uint64_t v_v1475_831_; uint64_t v_v1476_832_; uint64_t v_v1482_833_; uint64_t v_v1483_834_; uint64_t v___x_835_; uint64_t v___x_836_; uint64_t v___x_837_; uint64_t v___x_838_; uint8_t v___x_839_; 
v_a0_309_ = lean_ctor_get_uint64(v_a_307_, 0);
v_a1_310_ = lean_ctor_get_uint64(v_a_307_, 8);
v_a2_311_ = lean_ctor_get_uint64(v_a_307_, 16);
v_a3_312_ = lean_ctor_get_uint64(v_a_307_, 24);
v_a0_313_ = lean_ctor_get_uint64(v_b_308_, 0);
v_a1_314_ = lean_ctor_get_uint64(v_b_308_, 8);
v_a2_315_ = lean_ctor_get_uint64(v_b_308_, 16);
v_a3_316_ = lean_ctor_get_uint64(v_b_308_, 24);
v_v44_317_ = lean_uint64_sub(v_a0_309_, v_a0_313_);
v_v54_318_ = lean_uint64_complement(v_v44_317_);
v___x_319_ = 1ULL;
v_v58_320_ = lean_uint64_land(v_v54_318_, v___x_319_);
v_v62_321_ = lean_uint64_lor(v_v54_318_, v___x_319_);
v_v66_322_ = lean_uint64_sub(v_v44_317_, v___x_319_);
v_v75_323_ = lean_uint64_land(v_v62_321_, v_v66_322_);
v_v79_324_ = lean_uint64_lor(v_v58_320_, v_v75_323_);
v___x_325_ = 63ULL;
v_v81_326_ = lean_uint64_shift_right(v_v79_324_, v___x_325_);
v___x_327_ = 255ULL;
v_v90_328_ = lean_uint64_land(v_v81_326_, v___x_327_);
v_v94_329_ = lean_uint64_land(v_v90_328_, v___x_319_);
v_v98_330_ = lean_uint64_land(v_v94_329_, v___x_327_);
v___x_331_ = 4294967295ULL;
v_v102_332_ = lean_uint64_land(v_v98_330_, v___x_331_);
v_v106_333_ = lean_uint64_complement(v_v102_332_);
v_v110_334_ = lean_uint64_land(v_v106_333_, v___x_319_);
v_v114_335_ = lean_uint64_lor(v_v106_333_, v___x_319_);
v_v118_336_ = lean_uint64_sub(v_v102_332_, v___x_319_);
v_v127_337_ = lean_uint64_land(v_v114_335_, v_v118_336_);
v_v131_338_ = lean_uint64_lor(v_v110_334_, v_v127_337_);
v_v133_339_ = lean_uint64_shift_right(v_v131_338_, v___x_325_);
v_v142_340_ = lean_uint64_complement(v_v133_339_);
v_v146_341_ = lean_uint64_land(v_v142_340_, v___x_319_);
v_v150_342_ = lean_uint64_lor(v_v142_340_, v___x_319_);
v_v154_343_ = lean_uint64_sub(v_v133_339_, v___x_319_);
v_v163_344_ = lean_uint64_land(v_v150_342_, v_v154_343_);
v_v167_345_ = lean_uint64_lor(v_v146_341_, v_v163_344_);
v_v169_346_ = lean_uint64_shift_right(v_v167_345_, v___x_325_);
v_v178_347_ = lean_uint64_sub(v_a1_310_, v_a1_314_);
v_v188_348_ = lean_uint64_complement(v_v178_347_);
v_v192_349_ = lean_uint64_land(v_v188_348_, v___x_319_);
v_v196_350_ = lean_uint64_lor(v_v188_348_, v___x_319_);
v_v200_351_ = lean_uint64_sub(v_v178_347_, v___x_319_);
v_v209_352_ = lean_uint64_land(v_v196_350_, v_v200_351_);
v_v213_353_ = lean_uint64_lor(v_v192_349_, v_v209_352_);
v_v215_354_ = lean_uint64_shift_right(v_v213_353_, v___x_325_);
v_v224_355_ = lean_uint64_land(v_v215_354_, v___x_327_);
v_v228_356_ = lean_uint64_land(v_v224_355_, v___x_319_);
v_v232_357_ = lean_uint64_land(v_v228_356_, v___x_327_);
v_v236_358_ = lean_uint64_land(v_v232_357_, v___x_331_);
v_v240_359_ = lean_uint64_complement(v_v236_358_);
v_v244_360_ = lean_uint64_land(v_v240_359_, v___x_319_);
v_v248_361_ = lean_uint64_lor(v_v240_359_, v___x_319_);
v_v252_362_ = lean_uint64_sub(v_v236_358_, v___x_319_);
v_v261_363_ = lean_uint64_sub(v_a2_311_, v_a2_315_);
v_v271_364_ = lean_uint64_complement(v_v261_363_);
v_v275_365_ = lean_uint64_land(v_v271_364_, v___x_319_);
v_v279_366_ = lean_uint64_lor(v_v271_364_, v___x_319_);
v_v283_367_ = lean_uint64_sub(v_v261_363_, v___x_319_);
v_v292_368_ = lean_uint64_land(v_v279_366_, v_v283_367_);
v_v296_369_ = lean_uint64_lor(v_v275_365_, v_v292_368_);
v_v298_370_ = lean_uint64_shift_right(v_v296_369_, v___x_325_);
v_v307_371_ = lean_uint64_land(v_v298_370_, v___x_327_);
v_v311_372_ = lean_uint64_land(v_v307_371_, v___x_319_);
v_v315_373_ = lean_uint64_land(v_v311_372_, v___x_327_);
v_v319_374_ = lean_uint64_land(v_v315_373_, v___x_331_);
v_v323_375_ = lean_uint64_complement(v_v319_374_);
v_v327_376_ = lean_uint64_land(v_v323_375_, v___x_319_);
v_v331_377_ = lean_uint64_lor(v_v323_375_, v___x_319_);
v_v335_378_ = lean_uint64_sub(v_v319_374_, v___x_319_);
v_v344_379_ = lean_uint64_sub(v_a3_312_, v_a3_316_);
v_v354_380_ = lean_uint64_complement(v_v344_379_);
v_v358_381_ = lean_uint64_land(v_v354_380_, v___x_319_);
v_v362_382_ = lean_uint64_lor(v_v354_380_, v___x_319_);
v_v366_383_ = lean_uint64_sub(v_v344_379_, v___x_319_);
v_v375_384_ = lean_uint64_land(v_v362_382_, v_v366_383_);
v_v379_385_ = lean_uint64_lor(v_v358_381_, v_v375_384_);
v_v381_386_ = lean_uint64_shift_right(v_v379_385_, v___x_325_);
v_v390_387_ = lean_uint64_land(v_v381_386_, v___x_327_);
v_v394_388_ = lean_uint64_land(v_v390_387_, v___x_319_);
v_v398_389_ = lean_uint64_land(v_v394_388_, v___x_327_);
v___x_390_ = 18446744073709551360ULL;
v_v402_391_ = lean_uint64_land(v_v398_389_, v___x_390_);
v_v406_392_ = lean_uint64_lor(v_v402_391_, v_v398_389_);
v_v410_393_ = lean_uint64_land(v_v406_392_, v___x_390_);
v_v414_394_ = lean_uint64_land(v_v315_373_, v___x_390_);
v_v418_395_ = lean_uint64_lor(v_v414_394_, v_v315_373_);
v_v422_396_ = lean_uint64_land(v_v418_395_, v___x_390_);
v_v426_397_ = lean_uint64_land(v_v232_357_, v___x_390_);
v_v430_398_ = lean_uint64_lor(v_v426_397_, v_v232_357_);
v_v434_399_ = lean_uint64_land(v_v430_398_, v___x_390_);
v_v438_400_ = lean_uint64_land(v_v169_346_, v___x_327_);
v_v442_401_ = lean_uint64_land(v_v438_400_, v___x_319_);
v_v446_402_ = lean_uint64_land(v_v442_401_, v___x_327_);
v_v450_403_ = lean_uint64_land(v_v446_402_, v___x_331_);
v_v454_404_ = lean_uint64_complement(v_v450_403_);
v_v458_405_ = lean_uint64_land(v_v454_404_, v___x_319_);
v_v462_406_ = lean_uint64_lor(v_v454_404_, v___x_319_);
v_v466_407_ = lean_uint64_sub(v_v450_403_, v___x_319_);
v_v475_408_ = lean_uint64_land(v_v462_406_, v_v466_407_);
v_v479_409_ = lean_uint64_lor(v_v458_405_, v_v475_408_);
v_v481_410_ = lean_uint64_shift_right(v_v479_409_, v___x_325_);
v___x_411_ = lean_uint64_complement(v_v481_410_);
v___x_412_ = lean_uint64_land(v___x_411_, v___x_319_);
v___x_413_ = lean_uint64_lor(v___x_411_, v___x_319_);
v___x_414_ = lean_uint64_sub(v_v481_410_, v___x_319_);
v___x_415_ = lean_uint64_land(v___x_413_, v___x_414_);
v___x_416_ = lean_uint64_lor(v___x_412_, v___x_415_);
v_v485_417_ = lean_uint64_shift_right(v___x_416_, v___x_325_);
v_v490_418_ = lean_uint64_land(v_v248_361_, v_v252_362_);
v_v494_419_ = lean_uint64_lor(v_v244_360_, v_v490_418_);
v_v496_420_ = lean_uint64_shift_right(v_v494_419_, v___x_325_);
v_v505_421_ = lean_uint64_complement(v_v496_420_);
v_v509_422_ = lean_uint64_land(v_v505_421_, v___x_319_);
v_v513_423_ = lean_uint64_lor(v_v505_421_, v___x_319_);
v_v517_424_ = lean_uint64_sub(v_v496_420_, v___x_319_);
v_v526_425_ = lean_uint64_land(v_v513_423_, v_v517_424_);
v_v530_426_ = lean_uint64_lor(v_v509_422_, v_v526_425_);
v_v532_427_ = lean_uint64_shift_right(v_v530_426_, v___x_325_);
v_v541_428_ = lean_uint64_land(v_v532_427_, v___x_327_);
v_v545_429_ = lean_uint64_land(v_v541_428_, v___x_319_);
v_v549_430_ = lean_uint64_land(v_v545_429_, v___x_327_);
v_v553_431_ = lean_uint64_land(v_v549_430_, v___x_331_);
v_v557_432_ = lean_uint64_complement(v_v553_431_);
v_v561_433_ = lean_uint64_land(v_v557_432_, v___x_319_);
v_v565_434_ = lean_uint64_lor(v_v557_432_, v___x_319_);
v_v569_435_ = lean_uint64_sub(v_v553_431_, v___x_319_);
v_v578_436_ = lean_uint64_land(v_v331_377_, v_v335_378_);
v_v582_437_ = lean_uint64_lor(v_v327_376_, v_v578_436_);
v_v584_438_ = lean_uint64_shift_right(v_v582_437_, v___x_325_);
v_v593_439_ = lean_uint64_complement(v_v584_438_);
v_v597_440_ = lean_uint64_land(v_v593_439_, v___x_319_);
v_v601_441_ = lean_uint64_lor(v_v593_439_, v___x_319_);
v_v605_442_ = lean_uint64_sub(v_v584_438_, v___x_319_);
v_v614_443_ = lean_uint64_land(v_v601_441_, v_v605_442_);
v_v618_444_ = lean_uint64_lor(v_v597_440_, v_v614_443_);
v_v620_445_ = lean_uint64_shift_right(v_v618_444_, v___x_325_);
v_v629_446_ = lean_uint64_land(v_v620_445_, v___x_327_);
v_v633_447_ = lean_uint64_land(v_v629_446_, v___x_319_);
v_v637_448_ = lean_uint64_land(v_v633_447_, v___x_327_);
v_v641_449_ = lean_uint64_land(v_v637_448_, v___x_331_);
v_v645_450_ = lean_uint64_complement(v_v641_449_);
v_v649_451_ = lean_uint64_land(v_v645_450_, v___x_319_);
v_v653_452_ = lean_uint64_lor(v_v645_450_, v___x_319_);
v_v657_453_ = lean_uint64_sub(v_v641_449_, v___x_319_);
v_v666_454_ = lean_uint64_lor(v_v410_393_, v_v398_389_);
v_v670_455_ = lean_uint64_land(v_v666_454_, v___x_319_);
v_v674_456_ = lean_uint64_complement(v_v670_455_);
v_v678_457_ = lean_uint64_land(v_v674_456_, v___x_319_);
v_v682_458_ = lean_uint64_lor(v_v674_456_, v___x_319_);
v_v686_459_ = lean_uint64_sub(v_v670_455_, v___x_319_);
v_v695_460_ = lean_uint64_land(v_v682_458_, v_v686_459_);
v_v699_461_ = lean_uint64_lor(v_v678_457_, v_v695_460_);
v_v701_462_ = lean_uint64_shift_right(v_v699_461_, v___x_325_);
v_v710_463_ = lean_uint64_land(v_v701_462_, v___x_327_);
v_v714_464_ = lean_uint64_land(v_v710_463_, v___x_319_);
v_v718_465_ = lean_uint64_land(v_v714_464_, v___x_327_);
v_v722_466_ = lean_uint64_land(v_v718_465_, v___x_331_);
v_v726_467_ = lean_uint64_complement(v_v722_466_);
v_v730_468_ = lean_uint64_land(v_v726_467_, v___x_319_);
v_v734_469_ = lean_uint64_lor(v_v726_467_, v___x_319_);
v_v738_470_ = lean_uint64_sub(v_v722_466_, v___x_319_);
v_v747_471_ = lean_uint64_land(v_v718_465_, v___x_390_);
v_v751_472_ = lean_uint64_land(v_v747_471_, v___x_390_);
v_v755_473_ = lean_uint64_lor(v_v747_471_, v_v637_448_);
v_v759_474_ = lean_uint64_land(v_v755_473_, v___x_390_);
v_v763_475_ = lean_uint64_lor(v_v759_474_, v_v637_448_);
v_v767_476_ = lean_uint64_lor(v_v422_396_, v_v315_373_);
v_v771_477_ = lean_uint64_land(v_v767_476_, v___x_319_);
v_v775_478_ = lean_uint64_complement(v_v771_477_);
v_v779_479_ = lean_uint64_land(v_v775_478_, v___x_319_);
v_v783_480_ = lean_uint64_lor(v_v775_478_, v___x_319_);
v_v787_481_ = lean_uint64_sub(v_v771_477_, v___x_319_);
v_v796_482_ = lean_uint64_land(v_v783_480_, v_v787_481_);
v_v800_483_ = lean_uint64_lor(v_v779_479_, v_v796_482_);
v_v802_484_ = lean_uint64_shift_right(v_v800_483_, v___x_325_);
v_v811_485_ = lean_uint64_land(v_v802_484_, v___x_327_);
v_v815_486_ = lean_uint64_land(v_v811_485_, v___x_319_);
v_v819_487_ = lean_uint64_land(v_v815_486_, v___x_327_);
v_v823_488_ = lean_uint64_land(v_v819_487_, v___x_331_);
v_v827_489_ = lean_uint64_complement(v_v823_488_);
v_v831_490_ = lean_uint64_land(v_v827_489_, v___x_319_);
v_v835_491_ = lean_uint64_lor(v_v827_489_, v___x_319_);
v_v839_492_ = lean_uint64_sub(v_v823_488_, v___x_319_);
v_v848_493_ = lean_uint64_land(v_v819_487_, v___x_390_);
v_v852_494_ = lean_uint64_lor(v_v848_493_, v_v637_448_);
v_v856_495_ = lean_uint64_land(v_v852_494_, v___x_390_);
v_v860_496_ = lean_uint64_lor(v_v848_493_, v_v549_430_);
v_v864_497_ = lean_uint64_land(v_v860_496_, v___x_390_);
v_v868_498_ = lean_uint64_lor(v_v864_497_, v_v549_430_);
v_v872_499_ = lean_uint64_lor(v_v434_399_, v_v232_357_);
v_v876_500_ = lean_uint64_land(v_v872_499_, v___x_319_);
v_v880_501_ = lean_uint64_complement(v_v876_500_);
v_v884_502_ = lean_uint64_land(v_v880_501_, v___x_319_);
v_v888_503_ = lean_uint64_lor(v_v880_501_, v___x_319_);
v_v892_504_ = lean_uint64_sub(v_v876_500_, v___x_319_);
v_v901_505_ = lean_uint64_land(v_v888_503_, v_v892_504_);
v_v905_506_ = lean_uint64_lor(v_v884_502_, v_v901_505_);
v_v907_507_ = lean_uint64_shift_right(v_v905_506_, v___x_325_);
v_v916_508_ = lean_uint64_land(v_v907_507_, v___x_327_);
v_v920_509_ = lean_uint64_land(v_v916_508_, v___x_319_);
v_v924_510_ = lean_uint64_land(v_v920_509_, v___x_327_);
v_v928_511_ = lean_uint64_land(v_v924_510_, v___x_331_);
v_v932_512_ = lean_uint64_complement(v_v928_511_);
v_v936_513_ = lean_uint64_land(v_v932_512_, v___x_319_);
v_v940_514_ = lean_uint64_lor(v_v932_512_, v___x_319_);
v_v944_515_ = lean_uint64_sub(v_v928_511_, v___x_319_);
v_v953_516_ = lean_uint64_land(v_v924_510_, v___x_390_);
v_v957_517_ = lean_uint64_lor(v_v953_516_, v_v549_430_);
v_v961_518_ = lean_uint64_land(v_v957_517_, v___x_390_);
v_v965_519_ = lean_uint64_lor(v_v953_516_, v_v446_402_);
v_v969_520_ = lean_uint64_land(v_v965_519_, v___x_390_);
v_v973_521_ = lean_uint64_lor(v_v969_520_, v_v446_402_);
v_v977_522_ = lean_uint64_land(v_v98_330_, v___x_390_);
v_v981_523_ = lean_uint64_lor(v_v977_522_, v_v98_330_);
v_v985_524_ = lean_uint64_land(v_v981_523_, v___x_390_);
v_v989_525_ = lean_uint64_lor(v_v985_524_, v_v98_330_);
v_v993_526_ = lean_uint64_land(v_v989_525_, v___x_319_);
v_v997_527_ = lean_uint64_complement(v_v993_526_);
v_v1001_528_ = lean_uint64_land(v_v997_527_, v___x_319_);
v_v1005_529_ = lean_uint64_lor(v_v997_527_, v___x_319_);
v_v1009_530_ = lean_uint64_sub(v_v993_526_, v___x_319_);
v_v1018_531_ = lean_uint64_land(v_v1005_529_, v_v1009_530_);
v_v1022_532_ = lean_uint64_lor(v_v1001_528_, v_v1018_531_);
v_v1024_533_ = lean_uint64_shift_right(v_v1022_532_, v___x_325_);
v_v1033_534_ = lean_uint64_land(v_v1024_533_, v___x_327_);
v_v1037_535_ = lean_uint64_land(v_v1033_534_, v___x_319_);
v_v1041_536_ = lean_uint64_land(v_v1037_535_, v___x_327_);
v_v1045_537_ = lean_uint64_land(v_v1041_536_, v___x_331_);
v_v1049_538_ = lean_uint64_complement(v_v1045_537_);
v_v1053_539_ = lean_uint64_land(v_v1049_538_, v___x_319_);
v_v1057_540_ = lean_uint64_lor(v_v1049_538_, v___x_319_);
v_v1063_541_ = lean_uint64_land(v_v485_417_, v___x_327_);
v_v1064_542_ = lean_uint64_land(v_v1063_541_, v___x_319_);
v_v1070_543_ = lean_uint64_land(v_v1064_542_, v___x_327_);
v_v1071_544_ = lean_uint64_land(v_v1070_543_, v___x_331_);
v___x_545_ = lean_uint64_complement(v_v1071_544_);
v___x_546_ = lean_uint64_land(v___x_545_, v___x_319_);
v___x_547_ = lean_uint64_lor(v___x_545_, v___x_319_);
v___x_548_ = lean_uint64_sub(v_v1071_544_, v___x_319_);
v___x_549_ = lean_uint64_land(v___x_547_, v___x_548_);
v___x_550_ = lean_uint64_lor(v___x_546_, v___x_549_);
v_v1073_551_ = lean_uint64_shift_right(v___x_550_, v___x_325_);
v_v1076_552_ = lean_uint64_land(v_v565_434_, v_v569_435_);
v_v1080_553_ = lean_uint64_lor(v_v561_433_, v_v1076_552_);
v_v1082_554_ = lean_uint64_shift_right(v_v1080_553_, v___x_325_);
v___x_555_ = lean_uint64_complement(v_v1082_554_);
v___x_556_ = lean_uint64_land(v___x_555_, v___x_319_);
v___x_557_ = lean_uint64_lor(v___x_555_, v___x_319_);
v___x_558_ = lean_uint64_sub(v_v1082_554_, v___x_319_);
v___x_559_ = lean_uint64_land(v___x_557_, v___x_558_);
v___x_560_ = lean_uint64_lor(v___x_556_, v___x_559_);
v_v1086_561_ = lean_uint64_shift_right(v___x_560_, v___x_325_);
v_v1093_562_ = lean_uint64_land(v_v1086_561_, v___x_327_);
v_v1094_563_ = lean_uint64_land(v_v1093_562_, v___x_319_);
v_v1100_564_ = lean_uint64_land(v_v1094_563_, v___x_327_);
v_v1101_565_ = lean_uint64_land(v_v1100_564_, v___x_331_);
v___x_566_ = lean_uint64_complement(v_v1101_565_);
v___x_567_ = lean_uint64_land(v___x_566_, v___x_319_);
v___x_568_ = lean_uint64_lor(v___x_566_, v___x_319_);
v___x_569_ = lean_uint64_sub(v_v1101_565_, v___x_319_);
v_v1106_570_ = lean_uint64_land(v_v653_452_, v_v657_453_);
v_v1110_571_ = lean_uint64_lor(v_v649_451_, v_v1106_570_);
v_v1112_572_ = lean_uint64_shift_right(v_v1110_571_, v___x_325_);
v___x_573_ = lean_uint64_complement(v_v1112_572_);
v___x_574_ = lean_uint64_land(v___x_573_, v___x_319_);
v___x_575_ = lean_uint64_lor(v___x_573_, v___x_319_);
v___x_576_ = lean_uint64_sub(v_v1112_572_, v___x_319_);
v___x_577_ = lean_uint64_land(v___x_575_, v___x_576_);
v___x_578_ = lean_uint64_lor(v___x_574_, v___x_577_);
v_v1116_579_ = lean_uint64_shift_right(v___x_578_, v___x_325_);
v_v1123_580_ = lean_uint64_land(v_v1116_579_, v___x_327_);
v_v1124_581_ = lean_uint64_land(v_v1123_580_, v___x_319_);
v_v1130_582_ = lean_uint64_land(v_v1124_581_, v___x_327_);
v_v1131_583_ = lean_uint64_land(v_v1130_582_, v___x_331_);
v___x_584_ = lean_uint64_complement(v_v1131_583_);
v___x_585_ = lean_uint64_land(v___x_584_, v___x_319_);
v___x_586_ = lean_uint64_lor(v___x_584_, v___x_319_);
v___x_587_ = lean_uint64_sub(v_v1131_583_, v___x_319_);
v_v1136_588_ = lean_uint64_land(v_v734_469_, v_v738_470_);
v_v1140_589_ = lean_uint64_lor(v_v730_468_, v_v1136_588_);
v_v1142_590_ = lean_uint64_shift_right(v_v1140_589_, v___x_325_);
v___x_591_ = lean_uint64_complement(v_v1142_590_);
v___x_592_ = lean_uint64_land(v___x_591_, v___x_319_);
v___x_593_ = lean_uint64_lor(v___x_591_, v___x_319_);
v___x_594_ = lean_uint64_sub(v_v1142_590_, v___x_319_);
v___x_595_ = lean_uint64_land(v___x_593_, v___x_594_);
v___x_596_ = lean_uint64_lor(v___x_592_, v___x_595_);
v_v1146_597_ = lean_uint64_shift_right(v___x_596_, v___x_325_);
v_v1153_598_ = lean_uint64_land(v_v1146_597_, v___x_327_);
v_v1154_599_ = lean_uint64_land(v_v1153_598_, v___x_319_);
v_v1160_600_ = lean_uint64_land(v_v1154_599_, v___x_327_);
v_v1161_601_ = lean_uint64_land(v_v1160_600_, v___x_331_);
v___x_602_ = lean_uint64_complement(v_v1161_601_);
v___x_603_ = lean_uint64_land(v___x_602_, v___x_319_);
v___x_604_ = lean_uint64_lor(v___x_602_, v___x_319_);
v___x_605_ = lean_uint64_sub(v_v1161_601_, v___x_319_);
v_v1166_606_ = lean_uint64_land(v_v751_472_, v___x_319_);
v___x_607_ = lean_uint64_complement(v_v1166_606_);
v___x_608_ = lean_uint64_land(v___x_607_, v___x_319_);
v___x_609_ = lean_uint64_lor(v___x_607_, v___x_319_);
v___x_610_ = lean_uint64_sub(v_v1166_606_, v___x_319_);
v___x_611_ = lean_uint64_land(v___x_609_, v___x_610_);
v___x_612_ = lean_uint64_lor(v___x_608_, v___x_611_);
v_v1167_613_ = lean_uint64_shift_right(v___x_612_, v___x_325_);
v_v1172_614_ = lean_uint64_land(v_v1167_613_, v___x_327_);
v_v1173_615_ = lean_uint64_land(v_v1172_614_, v___x_319_);
v_v1179_616_ = lean_uint64_land(v_v1173_615_, v___x_327_);
v_v1180_617_ = lean_uint64_land(v_v1179_616_, v___x_331_);
v___x_618_ = lean_uint64_complement(v_v1180_617_);
v___x_619_ = lean_uint64_land(v___x_618_, v___x_319_);
v___x_620_ = lean_uint64_lor(v___x_618_, v___x_319_);
v___x_621_ = lean_uint64_sub(v_v1180_617_, v___x_319_);
v_v1182_622_ = lean_uint64_land(v_v1179_616_, v___x_390_);
v_v1183_623_ = lean_uint64_land(v_v1182_622_, v___x_390_);
v_v1193_624_ = lean_uint64_lor(v_v1182_622_, v_v1160_600_);
v_v1194_625_ = lean_uint64_land(v_v1193_624_, v___x_390_);
v_v1195_626_ = lean_uint64_lor(v_v1194_625_, v_v1160_600_);
v_v1196_627_ = lean_uint64_land(v_v763_475_, v___x_319_);
v___x_628_ = lean_uint64_complement(v_v1196_627_);
v___x_629_ = lean_uint64_land(v___x_628_, v___x_319_);
v___x_630_ = lean_uint64_lor(v___x_628_, v___x_319_);
v___x_631_ = lean_uint64_sub(v_v1196_627_, v___x_319_);
v___x_632_ = lean_uint64_land(v___x_630_, v___x_631_);
v___x_633_ = lean_uint64_lor(v___x_629_, v___x_632_);
v_v1197_634_ = lean_uint64_shift_right(v___x_633_, v___x_325_);
v_v1202_635_ = lean_uint64_land(v_v1197_634_, v___x_327_);
v_v1203_636_ = lean_uint64_land(v_v1202_635_, v___x_319_);
v_v1209_637_ = lean_uint64_land(v_v1203_636_, v___x_327_);
v_v1210_638_ = lean_uint64_land(v_v1209_637_, v___x_331_);
v___x_639_ = lean_uint64_complement(v_v1210_638_);
v___x_640_ = lean_uint64_land(v___x_639_, v___x_319_);
v___x_641_ = lean_uint64_lor(v___x_639_, v___x_319_);
v___x_642_ = lean_uint64_sub(v_v1210_638_, v___x_319_);
v_v1212_643_ = lean_uint64_land(v_v1209_637_, v___x_390_);
v_v1213_644_ = lean_uint64_lor(v_v1212_643_, v_v1160_600_);
v_v1214_645_ = lean_uint64_land(v_v1213_644_, v___x_390_);
v_v1216_646_ = lean_uint64_lor(v_v1212_643_, v_v1130_582_);
v_v1217_647_ = lean_uint64_land(v_v1216_646_, v___x_390_);
v_v1218_648_ = lean_uint64_lor(v_v1217_647_, v_v1130_582_);
v_v1219_649_ = lean_uint64_land(v_v835_491_, v_v839_492_);
v_v1223_650_ = lean_uint64_lor(v_v831_490_, v_v1219_649_);
v_v1225_651_ = lean_uint64_shift_right(v_v1223_650_, v___x_325_);
v___x_652_ = lean_uint64_complement(v_v1225_651_);
v___x_653_ = lean_uint64_land(v___x_652_, v___x_319_);
v___x_654_ = lean_uint64_lor(v___x_652_, v___x_319_);
v___x_655_ = lean_uint64_sub(v_v1225_651_, v___x_319_);
v___x_656_ = lean_uint64_land(v___x_654_, v___x_655_);
v___x_657_ = lean_uint64_lor(v___x_653_, v___x_656_);
v_v1229_658_ = lean_uint64_shift_right(v___x_657_, v___x_325_);
v_v1236_659_ = lean_uint64_land(v_v1229_658_, v___x_327_);
v_v1237_660_ = lean_uint64_land(v_v1236_659_, v___x_319_);
v_v1243_661_ = lean_uint64_land(v_v1237_660_, v___x_327_);
v_v1244_662_ = lean_uint64_land(v_v1243_661_, v___x_331_);
v___x_663_ = lean_uint64_complement(v_v1244_662_);
v___x_664_ = lean_uint64_land(v___x_663_, v___x_319_);
v___x_665_ = lean_uint64_lor(v___x_663_, v___x_319_);
v___x_666_ = lean_uint64_sub(v_v1244_662_, v___x_319_);
v_v1249_667_ = lean_uint64_lor(v_v856_495_, v_v637_448_);
v_v1253_668_ = lean_uint64_land(v_v1249_667_, v___x_319_);
v___x_669_ = lean_uint64_complement(v_v1253_668_);
v___x_670_ = lean_uint64_land(v___x_669_, v___x_319_);
v___x_671_ = lean_uint64_lor(v___x_669_, v___x_319_);
v___x_672_ = lean_uint64_sub(v_v1253_668_, v___x_319_);
v___x_673_ = lean_uint64_land(v___x_671_, v___x_672_);
v___x_674_ = lean_uint64_lor(v___x_670_, v___x_673_);
v_v1254_675_ = lean_uint64_shift_right(v___x_674_, v___x_325_);
v_v1259_676_ = lean_uint64_land(v_v1254_675_, v___x_327_);
v_v1260_677_ = lean_uint64_land(v_v1259_676_, v___x_319_);
v_v1266_678_ = lean_uint64_land(v_v1260_677_, v___x_327_);
v_v1267_679_ = lean_uint64_land(v_v1266_678_, v___x_331_);
v___x_680_ = lean_uint64_complement(v_v1267_679_);
v___x_681_ = lean_uint64_land(v___x_680_, v___x_319_);
v___x_682_ = lean_uint64_lor(v___x_680_, v___x_319_);
v___x_683_ = lean_uint64_sub(v_v1267_679_, v___x_319_);
v_v1269_684_ = lean_uint64_land(v_v1266_678_, v___x_390_);
v_v1270_685_ = lean_uint64_lor(v_v1269_684_, v_v1130_582_);
v_v1271_686_ = lean_uint64_land(v_v1270_685_, v___x_390_);
v_v1273_687_ = lean_uint64_lor(v_v1269_684_, v_v1243_661_);
v_v1274_688_ = lean_uint64_land(v_v1273_687_, v___x_390_);
v_v1275_689_ = lean_uint64_lor(v_v1274_688_, v_v1243_661_);
v_v1276_690_ = lean_uint64_land(v_v868_498_, v___x_319_);
v___x_691_ = lean_uint64_complement(v_v1276_690_);
v___x_692_ = lean_uint64_land(v___x_691_, v___x_319_);
v___x_693_ = lean_uint64_lor(v___x_691_, v___x_319_);
v___x_694_ = lean_uint64_sub(v_v1276_690_, v___x_319_);
v___x_695_ = lean_uint64_land(v___x_693_, v___x_694_);
v___x_696_ = lean_uint64_lor(v___x_692_, v___x_695_);
v_v1277_697_ = lean_uint64_shift_right(v___x_696_, v___x_325_);
v_v1282_698_ = lean_uint64_land(v_v1277_697_, v___x_327_);
v_v1283_699_ = lean_uint64_land(v_v1282_698_, v___x_319_);
v_v1289_700_ = lean_uint64_land(v_v1283_699_, v___x_327_);
v_v1290_701_ = lean_uint64_land(v_v1289_700_, v___x_331_);
v___x_702_ = lean_uint64_complement(v_v1290_701_);
v___x_703_ = lean_uint64_land(v___x_702_, v___x_319_);
v___x_704_ = lean_uint64_lor(v___x_702_, v___x_319_);
v___x_705_ = lean_uint64_sub(v_v1290_701_, v___x_319_);
v_v1292_706_ = lean_uint64_land(v_v1289_700_, v___x_390_);
v_v1293_707_ = lean_uint64_lor(v_v1292_706_, v_v1243_661_);
v_v1294_708_ = lean_uint64_land(v_v1293_707_, v___x_390_);
v_v1296_709_ = lean_uint64_lor(v_v1292_706_, v_v1100_564_);
v_v1297_710_ = lean_uint64_land(v_v1296_709_, v___x_390_);
v_v1298_711_ = lean_uint64_lor(v_v1297_710_, v_v1100_564_);
v_v1299_712_ = lean_uint64_land(v_v940_514_, v_v944_515_);
v_v1303_713_ = lean_uint64_lor(v_v936_513_, v_v1299_712_);
v_v1305_714_ = lean_uint64_shift_right(v_v1303_713_, v___x_325_);
v___x_715_ = lean_uint64_complement(v_v1305_714_);
v___x_716_ = lean_uint64_land(v___x_715_, v___x_319_);
v___x_717_ = lean_uint64_lor(v___x_715_, v___x_319_);
v___x_718_ = lean_uint64_sub(v_v1305_714_, v___x_319_);
v___x_719_ = lean_uint64_land(v___x_717_, v___x_718_);
v___x_720_ = lean_uint64_lor(v___x_716_, v___x_719_);
v_v1309_721_ = lean_uint64_shift_right(v___x_720_, v___x_325_);
v_v1316_722_ = lean_uint64_land(v_v1309_721_, v___x_327_);
v_v1317_723_ = lean_uint64_land(v_v1316_722_, v___x_319_);
v_v1323_724_ = lean_uint64_land(v_v1317_723_, v___x_327_);
v_v1324_725_ = lean_uint64_land(v_v1323_724_, v___x_331_);
v___x_726_ = lean_uint64_complement(v_v1324_725_);
v___x_727_ = lean_uint64_land(v___x_726_, v___x_319_);
v___x_728_ = lean_uint64_lor(v___x_726_, v___x_319_);
v___x_729_ = lean_uint64_sub(v_v1324_725_, v___x_319_);
v_v1329_730_ = lean_uint64_lor(v_v961_518_, v_v549_430_);
v_v1333_731_ = lean_uint64_land(v_v1329_730_, v___x_319_);
v___x_732_ = lean_uint64_complement(v_v1333_731_);
v___x_733_ = lean_uint64_land(v___x_732_, v___x_319_);
v___x_734_ = lean_uint64_lor(v___x_732_, v___x_319_);
v___x_735_ = lean_uint64_sub(v_v1333_731_, v___x_319_);
v___x_736_ = lean_uint64_land(v___x_734_, v___x_735_);
v___x_737_ = lean_uint64_lor(v___x_733_, v___x_736_);
v_v1334_738_ = lean_uint64_shift_right(v___x_737_, v___x_325_);
v_v1339_739_ = lean_uint64_land(v_v1334_738_, v___x_327_);
v_v1340_740_ = lean_uint64_land(v_v1339_739_, v___x_319_);
v_v1346_741_ = lean_uint64_land(v_v1340_740_, v___x_327_);
v_v1347_742_ = lean_uint64_land(v_v1346_741_, v___x_331_);
v___x_743_ = lean_uint64_complement(v_v1347_742_);
v___x_744_ = lean_uint64_land(v___x_743_, v___x_319_);
v___x_745_ = lean_uint64_lor(v___x_743_, v___x_319_);
v___x_746_ = lean_uint64_sub(v_v1347_742_, v___x_319_);
v_v1349_747_ = lean_uint64_land(v_v1346_741_, v___x_390_);
v_v1350_748_ = lean_uint64_lor(v_v1349_747_, v_v1100_564_);
v_v1351_749_ = lean_uint64_land(v_v1350_748_, v___x_390_);
v_v1353_750_ = lean_uint64_lor(v_v1349_747_, v_v1323_724_);
v_v1354_751_ = lean_uint64_land(v_v1353_750_, v___x_390_);
v_v1355_752_ = lean_uint64_lor(v_v1354_751_, v_v1323_724_);
v_v1356_753_ = lean_uint64_land(v_v973_521_, v___x_319_);
v___x_754_ = lean_uint64_complement(v_v1356_753_);
v___x_755_ = lean_uint64_land(v___x_754_, v___x_319_);
v___x_756_ = lean_uint64_lor(v___x_754_, v___x_319_);
v___x_757_ = lean_uint64_sub(v_v1356_753_, v___x_319_);
v___x_758_ = lean_uint64_land(v___x_756_, v___x_757_);
v___x_759_ = lean_uint64_lor(v___x_755_, v___x_758_);
v_v1357_760_ = lean_uint64_shift_right(v___x_759_, v___x_325_);
v_v1362_761_ = lean_uint64_land(v_v1357_760_, v___x_327_);
v_v1363_762_ = lean_uint64_land(v_v1362_761_, v___x_319_);
v_v1369_763_ = lean_uint64_land(v_v1363_762_, v___x_327_);
v_v1370_764_ = lean_uint64_land(v_v1369_763_, v___x_331_);
v___x_765_ = lean_uint64_complement(v_v1370_764_);
v___x_766_ = lean_uint64_land(v___x_765_, v___x_319_);
v___x_767_ = lean_uint64_lor(v___x_765_, v___x_319_);
v___x_768_ = lean_uint64_sub(v_v1370_764_, v___x_319_);
v_v1372_769_ = lean_uint64_land(v_v1369_763_, v___x_390_);
v_v1373_770_ = lean_uint64_lor(v_v1372_769_, v_v1323_724_);
v_v1374_771_ = lean_uint64_land(v_v1373_770_, v___x_390_);
v_v1376_772_ = lean_uint64_lor(v_v1372_769_, v_v1070_543_);
v_v1377_773_ = lean_uint64_land(v_v1376_772_, v___x_390_);
v_v1378_774_ = lean_uint64_lor(v_v1377_773_, v_v1070_543_);
v_v1379_775_ = lean_uint64_sub(v_v1045_537_, v___x_319_);
v_v1388_776_ = lean_uint64_land(v_v1041_536_, v___x_390_);
v_v1392_777_ = lean_uint64_land(v_v1057_540_, v_v1379_775_);
v_v1396_778_ = lean_uint64_lor(v_v1053_539_, v_v1392_777_);
v_v1398_779_ = lean_uint64_shift_right(v_v1396_778_, v___x_325_);
v___x_780_ = lean_uint64_complement(v_v1398_779_);
v___x_781_ = lean_uint64_land(v___x_780_, v___x_319_);
v___x_782_ = lean_uint64_lor(v___x_780_, v___x_319_);
v___x_783_ = lean_uint64_sub(v_v1398_779_, v___x_319_);
v___x_784_ = lean_uint64_land(v___x_782_, v___x_783_);
v___x_785_ = lean_uint64_lor(v___x_781_, v___x_784_);
v_v1402_786_ = lean_uint64_shift_right(v___x_785_, v___x_325_);
v_v1409_787_ = lean_uint64_land(v_v1402_786_, v___x_327_);
v_v1410_788_ = lean_uint64_land(v_v1409_787_, v___x_319_);
v_v1416_789_ = lean_uint64_land(v_v1410_788_, v___x_327_);
v_v1417_790_ = lean_uint64_land(v_v1416_789_, v___x_331_);
v___x_791_ = lean_uint64_complement(v_v1417_790_);
v___x_792_ = lean_uint64_land(v___x_791_, v___x_319_);
v___x_793_ = lean_uint64_lor(v___x_791_, v___x_319_);
v___x_794_ = lean_uint64_sub(v_v1417_790_, v___x_319_);
v_v1422_795_ = lean_uint64_lor(v_v1388_776_, v_v446_402_);
v_v1426_796_ = lean_uint64_land(v_v1422_795_, v___x_390_);
v_v1430_797_ = lean_uint64_lor(v_v1426_796_, v_v446_402_);
v_v1434_798_ = lean_uint64_land(v_v1430_797_, v___x_319_);
v___x_799_ = lean_uint64_complement(v_v1434_798_);
v___x_800_ = lean_uint64_land(v___x_799_, v___x_319_);
v___x_801_ = lean_uint64_lor(v___x_799_, v___x_319_);
v___x_802_ = lean_uint64_sub(v_v1434_798_, v___x_319_);
v___x_803_ = lean_uint64_land(v___x_801_, v___x_802_);
v___x_804_ = lean_uint64_lor(v___x_800_, v___x_803_);
v_v1435_805_ = lean_uint64_shift_right(v___x_804_, v___x_325_);
v_v1440_806_ = lean_uint64_land(v_v1435_805_, v___x_327_);
v_v1441_807_ = lean_uint64_land(v_v1440_806_, v___x_319_);
v_v1447_808_ = lean_uint64_land(v_v1441_807_, v___x_327_);
v_v1448_809_ = lean_uint64_land(v_v1447_808_, v___x_331_);
v___x_810_ = lean_uint64_complement(v_v1448_809_);
v___x_811_ = lean_uint64_land(v___x_810_, v___x_319_);
v___x_812_ = lean_uint64_lor(v___x_810_, v___x_319_);
v___x_813_ = lean_uint64_sub(v_v1448_809_, v___x_319_);
v_v1450_814_ = lean_uint64_land(v_v1447_808_, v___x_390_);
v_v1451_815_ = lean_uint64_lor(v_v1450_814_, v_v1070_543_);
v_v1452_816_ = lean_uint64_land(v_v1451_815_, v___x_390_);
v_v1454_817_ = lean_uint64_lor(v_v1450_814_, v_v1416_789_);
v_v1455_818_ = lean_uint64_land(v_v1454_817_, v___x_390_);
v_v1456_819_ = lean_uint64_lor(v_v1455_818_, v_v1416_789_);
v_v1457_820_ = lean_uint64_lor(v_v1388_776_, v___x_319_);
v_v1461_821_ = lean_uint64_land(v_v1457_820_, v___x_390_);
v_v1465_822_ = lean_uint64_lor(v_v1461_821_, v___x_319_);
v_v1469_823_ = lean_uint64_land(v_v1465_822_, v___x_319_);
v___x_824_ = lean_uint64_complement(v_v1469_823_);
v___x_825_ = lean_uint64_land(v___x_824_, v___x_319_);
v___x_826_ = lean_uint64_lor(v___x_824_, v___x_319_);
v___x_827_ = lean_uint64_sub(v_v1469_823_, v___x_319_);
v___x_828_ = lean_uint64_land(v___x_826_, v___x_827_);
v___x_829_ = lean_uint64_lor(v___x_825_, v___x_828_);
v_v1470_830_ = lean_uint64_shift_right(v___x_829_, v___x_325_);
v_v1475_831_ = lean_uint64_land(v_v1470_830_, v___x_327_);
v_v1476_832_ = lean_uint64_land(v_v1475_831_, v___x_319_);
v_v1482_833_ = lean_uint64_land(v_v1476_832_, v___x_327_);
v_v1483_834_ = lean_uint64_land(v_v1482_833_, v___x_331_);
v___x_835_ = lean_uint64_complement(v_v1483_834_);
v___x_836_ = lean_uint64_land(v___x_835_, v___x_319_);
v___x_837_ = lean_uint64_lor(v___x_835_, v___x_319_);
v___x_838_ = 0ULL;
v___x_839_ = lean_uint64_dec_eq(v_v1073_551_, v___x_838_);
if (v___x_839_ == 0)
{
uint64_t v___x_840_; uint64_t v___x_841_; uint64_t v_v1419_842_; uint8_t v___x_843_; 
v___x_840_ = lean_uint64_land(v___x_793_, v___x_794_);
v___x_841_ = lean_uint64_lor(v___x_792_, v___x_840_);
v_v1419_842_ = lean_uint64_shift_right(v___x_841_, v___x_325_);
v___x_843_ = lean_uint64_dec_eq(v_v1419_842_, v___x_838_);
if (v___x_843_ == 0)
{
uint64_t v___x_844_; uint64_t v_v1485_845_; uint64_t v___x_846_; uint64_t v___x_847_; uint64_t v_v1484_848_; uint8_t v___x_849_; 
v___x_844_ = lean_uint64_sub(v_v1483_834_, v___x_319_);
v_v1485_845_ = lean_uint64_land(v_v1482_833_, v___x_390_);
v___x_846_ = lean_uint64_land(v___x_837_, v___x_844_);
v___x_847_ = lean_uint64_lor(v___x_836_, v___x_846_);
v_v1484_848_ = lean_uint64_shift_right(v___x_847_, v___x_325_);
v___x_849_ = lean_uint64_dec_eq(v_v1484_848_, v___x_838_);
if (v___x_849_ == 0)
{
uint64_t v_v1489_850_; uint64_t v_v1490_851_; uint64_t v_v1491_852_; uint64_t v___x_853_; uint8_t v___x_854_; 
v_v1489_850_ = lean_uint64_lor(v_v1485_845_, v___x_319_);
v_v1490_851_ = lean_uint64_land(v_v1489_850_, v___x_390_);
v_v1491_852_ = lean_uint64_lor(v_v1490_851_, v___x_319_);
v___x_853_ = lean_uint64_land(v_v1491_852_, v___x_319_);
v___x_854_ = lean_uint64_dec_eq(v___x_853_, v___x_838_);
if (v___x_854_ == 0)
{
uint8_t v___x_855_; 
v___x_855_ = 1;
return v___x_855_;
}
else
{
return v___x_849_;
}
}
else
{
uint64_t v_v1486_856_; uint64_t v_v1487_857_; uint64_t v_v1488_858_; uint64_t v___x_859_; uint8_t v___x_860_; 
v_v1486_856_ = lean_uint64_lor(v_v1485_845_, v_v1416_789_);
v_v1487_857_ = lean_uint64_land(v_v1486_856_, v___x_390_);
v_v1488_858_ = lean_uint64_lor(v_v1487_857_, v_v1416_789_);
v___x_859_ = lean_uint64_land(v_v1488_858_, v___x_319_);
v___x_860_ = lean_uint64_dec_eq(v___x_859_, v___x_838_);
if (v___x_860_ == 0)
{
return v___x_849_;
}
else
{
return v___x_843_;
}
}
}
else
{
uint64_t v___x_861_; uint64_t v___x_862_; uint64_t v_v1449_863_; uint8_t v___x_864_; 
v___x_861_ = lean_uint64_land(v___x_812_, v___x_813_);
v___x_862_ = lean_uint64_lor(v___x_811_, v___x_861_);
v_v1449_863_ = lean_uint64_shift_right(v___x_862_, v___x_325_);
v___x_864_ = lean_uint64_dec_eq(v_v1449_863_, v___x_838_);
if (v___x_864_ == 0)
{
uint64_t v___x_865_; uint8_t v___x_866_; 
v___x_865_ = lean_uint64_land(v_v1456_819_, v___x_319_);
v___x_866_ = lean_uint64_dec_eq(v___x_865_, v___x_838_);
if (v___x_866_ == 0)
{
return v___x_843_;
}
else
{
return v___x_864_;
}
}
else
{
uint64_t v_v1453_867_; uint64_t v___x_868_; uint8_t v___x_869_; 
v_v1453_867_ = lean_uint64_lor(v_v1452_816_, v_v1070_543_);
v___x_868_ = lean_uint64_land(v_v1453_867_, v___x_319_);
v___x_869_ = lean_uint64_dec_eq(v___x_868_, v___x_838_);
if (v___x_869_ == 0)
{
return v___x_864_;
}
else
{
return v___x_839_;
}
}
}
}
else
{
uint64_t v___x_870_; uint64_t v___x_871_; uint64_t v_v1103_872_; uint8_t v___x_873_; 
v___x_870_ = lean_uint64_land(v___x_568_, v___x_569_);
v___x_871_ = lean_uint64_lor(v___x_567_, v___x_870_);
v_v1103_872_ = lean_uint64_shift_right(v___x_871_, v___x_325_);
v___x_873_ = lean_uint64_dec_eq(v_v1103_872_, v___x_838_);
if (v___x_873_ == 0)
{
uint64_t v___x_874_; uint64_t v___x_875_; uint64_t v_v1326_876_; uint8_t v___x_877_; 
v___x_874_ = lean_uint64_land(v___x_728_, v___x_729_);
v___x_875_ = lean_uint64_lor(v___x_727_, v___x_874_);
v_v1326_876_ = lean_uint64_shift_right(v___x_875_, v___x_325_);
v___x_877_ = lean_uint64_dec_eq(v_v1326_876_, v___x_838_);
if (v___x_877_ == 0)
{
uint64_t v___x_878_; uint64_t v___x_879_; uint64_t v_v1371_880_; uint8_t v___x_881_; 
v___x_878_ = lean_uint64_land(v___x_767_, v___x_768_);
v___x_879_ = lean_uint64_lor(v___x_766_, v___x_878_);
v_v1371_880_ = lean_uint64_shift_right(v___x_879_, v___x_325_);
v___x_881_ = lean_uint64_dec_eq(v_v1371_880_, v___x_838_);
if (v___x_881_ == 0)
{
uint64_t v___x_882_; uint8_t v___x_883_; 
v___x_882_ = lean_uint64_land(v_v1378_774_, v___x_319_);
v___x_883_ = lean_uint64_dec_eq(v___x_882_, v___x_838_);
if (v___x_883_ == 0)
{
return v___x_839_;
}
else
{
return v___x_881_;
}
}
else
{
uint64_t v_v1375_884_; uint64_t v___x_885_; uint8_t v___x_886_; 
v_v1375_884_ = lean_uint64_lor(v_v1374_771_, v_v1323_724_);
v___x_885_ = lean_uint64_land(v_v1375_884_, v___x_319_);
v___x_886_ = lean_uint64_dec_eq(v___x_885_, v___x_838_);
if (v___x_886_ == 0)
{
return v___x_881_;
}
else
{
return v___x_877_;
}
}
}
else
{
uint64_t v___x_887_; uint64_t v___x_888_; uint64_t v_v1348_889_; uint8_t v___x_890_; 
v___x_887_ = lean_uint64_land(v___x_745_, v___x_746_);
v___x_888_ = lean_uint64_lor(v___x_744_, v___x_887_);
v_v1348_889_ = lean_uint64_shift_right(v___x_888_, v___x_325_);
v___x_890_ = lean_uint64_dec_eq(v_v1348_889_, v___x_838_);
if (v___x_890_ == 0)
{
uint64_t v___x_891_; uint8_t v___x_892_; 
v___x_891_ = lean_uint64_land(v_v1355_752_, v___x_319_);
v___x_892_ = lean_uint64_dec_eq(v___x_891_, v___x_838_);
if (v___x_892_ == 0)
{
return v___x_877_;
}
else
{
return v___x_890_;
}
}
else
{
uint64_t v_v1352_893_; uint64_t v___x_894_; uint8_t v___x_895_; 
v_v1352_893_ = lean_uint64_lor(v_v1351_749_, v_v1100_564_);
v___x_894_ = lean_uint64_land(v_v1352_893_, v___x_319_);
v___x_895_ = lean_uint64_dec_eq(v___x_894_, v___x_838_);
if (v___x_895_ == 0)
{
return v___x_890_;
}
else
{
return v___x_873_;
}
}
}
}
else
{
uint64_t v___x_896_; uint64_t v___x_897_; uint64_t v_v1133_898_; uint8_t v___x_899_; 
v___x_896_ = lean_uint64_land(v___x_586_, v___x_587_);
v___x_897_ = lean_uint64_lor(v___x_585_, v___x_896_);
v_v1133_898_ = lean_uint64_shift_right(v___x_897_, v___x_325_);
v___x_899_ = lean_uint64_dec_eq(v_v1133_898_, v___x_838_);
if (v___x_899_ == 0)
{
uint64_t v___x_900_; uint64_t v___x_901_; uint64_t v_v1246_902_; uint8_t v___x_903_; 
v___x_900_ = lean_uint64_land(v___x_665_, v___x_666_);
v___x_901_ = lean_uint64_lor(v___x_664_, v___x_900_);
v_v1246_902_ = lean_uint64_shift_right(v___x_901_, v___x_325_);
v___x_903_ = lean_uint64_dec_eq(v_v1246_902_, v___x_838_);
if (v___x_903_ == 0)
{
uint64_t v___x_904_; uint64_t v___x_905_; uint64_t v_v1291_906_; uint8_t v___x_907_; 
v___x_904_ = lean_uint64_land(v___x_704_, v___x_705_);
v___x_905_ = lean_uint64_lor(v___x_703_, v___x_904_);
v_v1291_906_ = lean_uint64_shift_right(v___x_905_, v___x_325_);
v___x_907_ = lean_uint64_dec_eq(v_v1291_906_, v___x_838_);
if (v___x_907_ == 0)
{
uint64_t v___x_908_; uint8_t v___x_909_; 
v___x_908_ = lean_uint64_land(v_v1298_711_, v___x_319_);
v___x_909_ = lean_uint64_dec_eq(v___x_908_, v___x_838_);
if (v___x_909_ == 0)
{
return v___x_873_;
}
else
{
return v___x_907_;
}
}
else
{
uint64_t v_v1295_910_; uint64_t v___x_911_; uint8_t v___x_912_; 
v_v1295_910_ = lean_uint64_lor(v_v1294_708_, v_v1243_661_);
v___x_911_ = lean_uint64_land(v_v1295_910_, v___x_319_);
v___x_912_ = lean_uint64_dec_eq(v___x_911_, v___x_838_);
if (v___x_912_ == 0)
{
return v___x_907_;
}
else
{
return v___x_903_;
}
}
}
else
{
uint64_t v___x_913_; uint64_t v___x_914_; uint64_t v_v1268_915_; uint8_t v___x_916_; 
v___x_913_ = lean_uint64_land(v___x_682_, v___x_683_);
v___x_914_ = lean_uint64_lor(v___x_681_, v___x_913_);
v_v1268_915_ = lean_uint64_shift_right(v___x_914_, v___x_325_);
v___x_916_ = lean_uint64_dec_eq(v_v1268_915_, v___x_838_);
if (v___x_916_ == 0)
{
uint64_t v___x_917_; uint8_t v___x_918_; 
v___x_917_ = lean_uint64_land(v_v1275_689_, v___x_319_);
v___x_918_ = lean_uint64_dec_eq(v___x_917_, v___x_838_);
if (v___x_918_ == 0)
{
return v___x_903_;
}
else
{
return v___x_916_;
}
}
else
{
uint64_t v_v1272_919_; uint64_t v___x_920_; uint8_t v___x_921_; 
v_v1272_919_ = lean_uint64_lor(v_v1271_686_, v_v1130_582_);
v___x_920_ = lean_uint64_land(v_v1272_919_, v___x_319_);
v___x_921_ = lean_uint64_dec_eq(v___x_920_, v___x_838_);
if (v___x_921_ == 0)
{
return v___x_916_;
}
else
{
return v___x_899_;
}
}
}
}
else
{
uint64_t v___x_922_; uint64_t v___x_923_; uint64_t v_v1163_924_; uint8_t v___x_925_; 
v___x_922_ = lean_uint64_land(v___x_604_, v___x_605_);
v___x_923_ = lean_uint64_lor(v___x_603_, v___x_922_);
v_v1163_924_ = lean_uint64_shift_right(v___x_923_, v___x_325_);
v___x_925_ = lean_uint64_dec_eq(v_v1163_924_, v___x_838_);
if (v___x_925_ == 0)
{
uint64_t v___x_926_; uint64_t v___x_927_; uint64_t v_v1211_928_; uint8_t v___x_929_; 
v___x_926_ = lean_uint64_land(v___x_641_, v___x_642_);
v___x_927_ = lean_uint64_lor(v___x_640_, v___x_926_);
v_v1211_928_ = lean_uint64_shift_right(v___x_927_, v___x_325_);
v___x_929_ = lean_uint64_dec_eq(v_v1211_928_, v___x_838_);
if (v___x_929_ == 0)
{
uint64_t v___x_930_; uint8_t v___x_931_; 
v___x_930_ = lean_uint64_land(v_v1218_648_, v___x_319_);
v___x_931_ = lean_uint64_dec_eq(v___x_930_, v___x_838_);
if (v___x_931_ == 0)
{
return v___x_899_;
}
else
{
return v___x_929_;
}
}
else
{
uint64_t v_v1215_932_; uint64_t v___x_933_; uint8_t v___x_934_; 
v_v1215_932_ = lean_uint64_lor(v_v1214_645_, v_v1160_600_);
v___x_933_ = lean_uint64_land(v_v1215_932_, v___x_319_);
v___x_934_ = lean_uint64_dec_eq(v___x_933_, v___x_838_);
if (v___x_934_ == 0)
{
return v___x_929_;
}
else
{
return v___x_925_;
}
}
}
else
{
uint64_t v___x_935_; uint64_t v___x_936_; uint64_t v_v1181_937_; uint8_t v___x_938_; 
v___x_935_ = lean_uint64_land(v___x_620_, v___x_621_);
v___x_936_ = lean_uint64_lor(v___x_619_, v___x_935_);
v_v1181_937_ = lean_uint64_shift_right(v___x_936_, v___x_325_);
v___x_938_ = lean_uint64_dec_eq(v_v1181_937_, v___x_838_);
if (v___x_938_ == 0)
{
uint64_t v___x_939_; uint8_t v___x_940_; 
v___x_939_ = lean_uint64_land(v_v1195_626_, v___x_319_);
v___x_940_ = lean_uint64_dec_eq(v___x_939_, v___x_838_);
if (v___x_940_ == 0)
{
return v___x_925_;
}
else
{
return v___x_938_;
}
}
else
{
uint64_t v___x_941_; uint8_t v___x_942_; 
v___x_941_ = lean_uint64_land(v_v1183_623_, v___x_319_);
v___x_942_ = lean_uint64_dec_eq(v___x_941_, v___x_838_);
if (v___x_942_ == 0)
{
return v___x_938_;
}
else
{
uint8_t v___x_943_; 
v___x_943_ = 0;
return v___x_943_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O0__p3_feSameMaskO0P3___boxed(lean_object* v_a_944_, lean_object* v_b_945_){
_start:
{
uint8_t v_res_946_; lean_object* v_r_947_; 
v_res_946_ = l_RoundTripX64_mask__u64__O0__p3_feSameMaskO0P3(v_a_944_, v_b_945_);
lean_dec_ref(v_b_945_);
lean_dec_ref(v_a_944_);
v_r_947_ = lean_box(v_res_946_);
return v_r_947_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_siloasm_SecpCt_Field(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Gen__mask__u64__O0__p3(uint8_t builtin) {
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
