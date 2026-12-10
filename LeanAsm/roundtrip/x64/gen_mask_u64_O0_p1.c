// Lean compiler output
// Module: Gen_mask_u64_O0_p1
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
uint64_t lean_uint64_complement(uint64_t);
uint64_t lean_uint64_lor(uint64_t, uint64_t);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_sub(uint64_t, uint64_t);
uint64_t lean_uint64_shift_left(uint64_t, uint64_t);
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
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O0__p1_feAddMaskO0P1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O0__p1_feAddMaskO0P1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O0__p1_feSubMaskO0P1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O0__p1_feSubMaskO0P1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O0__p1_feChooseMaskO0P1(uint64_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O0__p1_feChooseMaskO0P1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_RoundTripX64_mask__u64__O0__p1_feSameMaskO0P1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O0__p1_feSameMaskO0P1___boxed(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O0__p1_feAddMaskO0P1(lean_object* v_a_94_, lean_object* v_b_95_){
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
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O0__p1_feAddMaskO0P1___boxed(lean_object* v_a_196_, lean_object* v_b_197_){
_start:
{
lean_object* v_res_198_; 
v_res_198_ = l_RoundTripX64_mask__u64__O0__p1_feAddMaskO0P1(v_a_196_, v_b_197_);
lean_dec_ref(v_a_196_);
return v_res_198_;
}
}
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O0__p1_feSubMaskO0P1(lean_object* v_a_199_, lean_object* v_b_200_){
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
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O0__p1_feSubMaskO0P1___boxed(lean_object* v_a_268_, lean_object* v_b_269_){
_start:
{
lean_object* v_res_270_; 
v_res_270_ = l_RoundTripX64_mask__u64__O0__p1_feSubMaskO0P1(v_a_268_, v_b_269_);
lean_dec_ref(v_a_268_);
return v_res_270_;
}
}
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O0__p1_feChooseMaskO0P1(uint64_t v_m_271_, lean_object* v_a_272_, lean_object* v_b_273_){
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
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O0__p1_feChooseMaskO0P1___boxed(lean_object* v_m_302_, lean_object* v_a_303_, lean_object* v_b_304_){
_start:
{
uint64_t v_m_boxed_305_; lean_object* v_res_306_; 
v_m_boxed_305_ = lean_unbox_uint64(v_m_302_);
lean_dec_ref(v_m_302_);
v_res_306_ = l_RoundTripX64_mask__u64__O0__p1_feChooseMaskO0P1(v_m_boxed_305_, v_a_303_, v_b_304_);
lean_dec_ref(v_a_303_);
return v_res_306_;
}
}
LEAN_EXPORT uint8_t l_RoundTripX64_mask__u64__O0__p1_feSameMaskO0P1(lean_object* v_a_307_, lean_object* v_b_308_){
_start:
{
uint64_t v_a0_309_; uint64_t v_a1_310_; uint64_t v_a2_311_; uint64_t v_a3_312_; uint64_t v_a0_313_; uint64_t v_a1_314_; uint64_t v_a2_315_; uint64_t v_a3_316_; uint64_t v_v44_317_; uint64_t v___x_318_; uint64_t v___x_319_; uint64_t v___x_320_; uint64_t v___x_321_; uint64_t v___x_322_; uint64_t v___x_323_; uint64_t v___x_324_; uint64_t v___x_325_; uint64_t v_v45_326_; uint64_t v___x_327_; uint64_t v_v48_328_; uint64_t v_v49_329_; uint64_t v_v55_330_; uint64_t v___x_331_; uint64_t v_v56_332_; uint64_t v___x_333_; uint64_t v___x_334_; uint64_t v___x_335_; uint64_t v___x_336_; uint64_t v___x_337_; uint64_t v___x_338_; uint64_t v_v58_339_; uint64_t v_v61_340_; uint64_t v___x_341_; uint64_t v___x_342_; uint64_t v___x_343_; uint64_t v___x_344_; uint64_t v___x_345_; uint64_t v___x_346_; uint64_t v_v62_347_; uint64_t v_v65_348_; uint64_t v_v66_349_; uint64_t v_v72_350_; uint64_t v_v73_351_; uint64_t v___x_352_; uint64_t v___x_353_; uint64_t v___x_354_; uint64_t v___x_355_; uint64_t v_v78_356_; uint64_t v___x_357_; uint64_t v___x_358_; uint64_t v___x_359_; uint64_t v___x_360_; uint64_t v___x_361_; uint64_t v___x_362_; uint64_t v_v79_363_; uint64_t v_v82_364_; uint64_t v_v83_365_; uint64_t v_v89_366_; uint64_t v_v90_367_; uint64_t v___x_368_; uint64_t v___x_369_; uint64_t v___x_370_; uint64_t v___x_371_; uint64_t v_v95_372_; uint64_t v___x_373_; uint64_t v___x_374_; uint64_t v___x_375_; uint64_t v___x_376_; uint64_t v___x_377_; uint64_t v___x_378_; uint64_t v_v96_379_; uint64_t v_v99_380_; uint64_t v_v100_381_; uint64_t v_v106_382_; uint64_t v___x_383_; uint64_t v_v107_384_; uint64_t v_v108_385_; uint64_t v_v109_386_; uint64_t v_v120_387_; uint64_t v_v121_388_; uint64_t v_v122_389_; uint64_t v_v124_390_; uint64_t v_v125_391_; uint64_t v_v126_392_; uint64_t v___x_393_; uint8_t v___x_394_; 
v_a0_309_ = lean_ctor_get_uint64(v_a_307_, 0);
v_a1_310_ = lean_ctor_get_uint64(v_a_307_, 8);
v_a2_311_ = lean_ctor_get_uint64(v_a_307_, 16);
v_a3_312_ = lean_ctor_get_uint64(v_a_307_, 24);
v_a0_313_ = lean_ctor_get_uint64(v_b_308_, 0);
v_a1_314_ = lean_ctor_get_uint64(v_b_308_, 8);
v_a2_315_ = lean_ctor_get_uint64(v_b_308_, 16);
v_a3_316_ = lean_ctor_get_uint64(v_b_308_, 24);
v_v44_317_ = lean_uint64_sub(v_a0_309_, v_a0_313_);
v___x_318_ = 1ULL;
v___x_319_ = lean_uint64_complement(v_v44_317_);
v___x_320_ = lean_uint64_land(v___x_319_, v___x_318_);
v___x_321_ = lean_uint64_lor(v___x_319_, v___x_318_);
v___x_322_ = lean_uint64_sub(v_v44_317_, v___x_318_);
v___x_323_ = lean_uint64_land(v___x_321_, v___x_322_);
v___x_324_ = lean_uint64_lor(v___x_320_, v___x_323_);
v___x_325_ = 63ULL;
v_v45_326_ = lean_uint64_shift_right(v___x_324_, v___x_325_);
v___x_327_ = 255ULL;
v_v48_328_ = lean_uint64_land(v_v45_326_, v___x_327_);
v_v49_329_ = lean_uint64_land(v_v48_328_, v___x_318_);
v_v55_330_ = lean_uint64_land(v_v49_329_, v___x_327_);
v___x_331_ = 4294967295ULL;
v_v56_332_ = lean_uint64_land(v_v55_330_, v___x_331_);
v___x_333_ = lean_uint64_complement(v_v56_332_);
v___x_334_ = lean_uint64_land(v___x_333_, v___x_318_);
v___x_335_ = lean_uint64_lor(v___x_333_, v___x_318_);
v___x_336_ = lean_uint64_sub(v_v56_332_, v___x_318_);
v___x_337_ = lean_uint64_land(v___x_335_, v___x_336_);
v___x_338_ = lean_uint64_lor(v___x_334_, v___x_337_);
v_v58_339_ = lean_uint64_shift_right(v___x_338_, v___x_325_);
v_v61_340_ = lean_uint64_sub(v_a1_310_, v_a1_314_);
v___x_341_ = lean_uint64_complement(v_v61_340_);
v___x_342_ = lean_uint64_land(v___x_341_, v___x_318_);
v___x_343_ = lean_uint64_lor(v___x_341_, v___x_318_);
v___x_344_ = lean_uint64_sub(v_v61_340_, v___x_318_);
v___x_345_ = lean_uint64_land(v___x_343_, v___x_344_);
v___x_346_ = lean_uint64_lor(v___x_342_, v___x_345_);
v_v62_347_ = lean_uint64_shift_right(v___x_346_, v___x_325_);
v_v65_348_ = lean_uint64_land(v_v62_347_, v___x_327_);
v_v66_349_ = lean_uint64_land(v_v65_348_, v___x_318_);
v_v72_350_ = lean_uint64_land(v_v66_349_, v___x_327_);
v_v73_351_ = lean_uint64_land(v_v72_350_, v___x_331_);
v___x_352_ = lean_uint64_complement(v_v73_351_);
v___x_353_ = lean_uint64_land(v___x_352_, v___x_318_);
v___x_354_ = lean_uint64_lor(v___x_352_, v___x_318_);
v___x_355_ = lean_uint64_sub(v_v73_351_, v___x_318_);
v_v78_356_ = lean_uint64_sub(v_a2_311_, v_a2_315_);
v___x_357_ = lean_uint64_complement(v_v78_356_);
v___x_358_ = lean_uint64_land(v___x_357_, v___x_318_);
v___x_359_ = lean_uint64_lor(v___x_357_, v___x_318_);
v___x_360_ = lean_uint64_sub(v_v78_356_, v___x_318_);
v___x_361_ = lean_uint64_land(v___x_359_, v___x_360_);
v___x_362_ = lean_uint64_lor(v___x_358_, v___x_361_);
v_v79_363_ = lean_uint64_shift_right(v___x_362_, v___x_325_);
v_v82_364_ = lean_uint64_land(v_v79_363_, v___x_327_);
v_v83_365_ = lean_uint64_land(v_v82_364_, v___x_318_);
v_v89_366_ = lean_uint64_land(v_v83_365_, v___x_327_);
v_v90_367_ = lean_uint64_land(v_v89_366_, v___x_331_);
v___x_368_ = lean_uint64_complement(v_v90_367_);
v___x_369_ = lean_uint64_land(v___x_368_, v___x_318_);
v___x_370_ = lean_uint64_lor(v___x_368_, v___x_318_);
v___x_371_ = lean_uint64_sub(v_v90_367_, v___x_318_);
v_v95_372_ = lean_uint64_sub(v_a3_312_, v_a3_316_);
v___x_373_ = lean_uint64_complement(v_v95_372_);
v___x_374_ = lean_uint64_land(v___x_373_, v___x_318_);
v___x_375_ = lean_uint64_lor(v___x_373_, v___x_318_);
v___x_376_ = lean_uint64_sub(v_v95_372_, v___x_318_);
v___x_377_ = lean_uint64_land(v___x_375_, v___x_376_);
v___x_378_ = lean_uint64_lor(v___x_374_, v___x_377_);
v_v96_379_ = lean_uint64_shift_right(v___x_378_, v___x_325_);
v_v99_380_ = lean_uint64_land(v_v96_379_, v___x_327_);
v_v100_381_ = lean_uint64_land(v_v99_380_, v___x_318_);
v_v106_382_ = lean_uint64_land(v_v100_381_, v___x_327_);
v___x_383_ = 18446744073709551360ULL;
v_v107_384_ = lean_uint64_land(v_v106_382_, v___x_383_);
v_v108_385_ = lean_uint64_lor(v_v107_384_, v_v106_382_);
v_v109_386_ = lean_uint64_land(v_v108_385_, v___x_383_);
v_v120_387_ = lean_uint64_land(v_v89_366_, v___x_383_);
v_v121_388_ = lean_uint64_lor(v_v120_387_, v_v89_366_);
v_v122_389_ = lean_uint64_land(v_v121_388_, v___x_383_);
v_v124_390_ = lean_uint64_land(v_v72_350_, v___x_383_);
v_v125_391_ = lean_uint64_lor(v_v124_390_, v_v72_350_);
v_v126_392_ = lean_uint64_land(v_v125_391_, v___x_383_);
v___x_393_ = 0ULL;
v___x_394_ = lean_uint64_dec_eq(v_v58_339_, v___x_393_);
if (v___x_394_ == 0)
{
uint64_t v_v128_395_; uint64_t v_v129_396_; uint64_t v_v130_397_; uint64_t v_v131_398_; uint64_t v___x_399_; uint8_t v___x_400_; 
v_v128_395_ = lean_uint64_land(v_v55_330_, v___x_383_);
v_v129_396_ = lean_uint64_lor(v_v128_395_, v_v55_330_);
v_v130_397_ = lean_uint64_land(v_v129_396_, v___x_383_);
v_v131_398_ = lean_uint64_lor(v_v130_397_, v_v55_330_);
v___x_399_ = lean_uint64_land(v_v131_398_, v___x_318_);
v___x_400_ = lean_uint64_dec_eq(v___x_399_, v___x_393_);
if (v___x_400_ == 0)
{
uint8_t v___x_401_; 
v___x_401_ = 1;
return v___x_401_;
}
else
{
return v___x_394_;
}
}
else
{
uint64_t v___x_402_; uint64_t v___x_403_; uint64_t v_v75_404_; uint8_t v___x_405_; 
v___x_402_ = lean_uint64_land(v___x_354_, v___x_355_);
v___x_403_ = lean_uint64_lor(v___x_353_, v___x_402_);
v_v75_404_ = lean_uint64_shift_right(v___x_403_, v___x_325_);
v___x_405_ = lean_uint64_dec_eq(v_v75_404_, v___x_393_);
if (v___x_405_ == 0)
{
uint64_t v_v127_406_; uint64_t v___x_407_; uint8_t v___x_408_; 
v_v127_406_ = lean_uint64_lor(v_v126_392_, v_v72_350_);
v___x_407_ = lean_uint64_land(v_v127_406_, v___x_318_);
v___x_408_ = lean_uint64_dec_eq(v___x_407_, v___x_393_);
if (v___x_408_ == 0)
{
return v___x_394_;
}
else
{
return v___x_405_;
}
}
else
{
uint64_t v___x_409_; uint64_t v___x_410_; uint64_t v_v92_411_; uint8_t v___x_412_; 
v___x_409_ = lean_uint64_land(v___x_370_, v___x_371_);
v___x_410_ = lean_uint64_lor(v___x_369_, v___x_409_);
v_v92_411_ = lean_uint64_shift_right(v___x_410_, v___x_325_);
v___x_412_ = lean_uint64_dec_eq(v_v92_411_, v___x_393_);
if (v___x_412_ == 0)
{
uint64_t v_v123_413_; uint64_t v___x_414_; uint8_t v___x_415_; 
v_v123_413_ = lean_uint64_lor(v_v122_389_, v_v89_366_);
v___x_414_ = lean_uint64_land(v_v123_413_, v___x_318_);
v___x_415_ = lean_uint64_dec_eq(v___x_414_, v___x_393_);
if (v___x_415_ == 0)
{
return v___x_405_;
}
else
{
return v___x_412_;
}
}
else
{
uint64_t v_v110_416_; uint64_t v___x_417_; uint8_t v___x_418_; 
v_v110_416_ = lean_uint64_lor(v_v109_386_, v_v106_382_);
v___x_417_ = lean_uint64_land(v_v110_416_, v___x_318_);
v___x_418_ = lean_uint64_dec_eq(v___x_417_, v___x_393_);
if (v___x_418_ == 0)
{
return v___x_412_;
}
else
{
uint8_t v___x_419_; 
v___x_419_ = 0;
return v___x_419_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O0__p1_feSameMaskO0P1___boxed(lean_object* v_a_420_, lean_object* v_b_421_){
_start:
{
uint8_t v_res_422_; lean_object* v_r_423_; 
v_res_422_ = l_RoundTripX64_mask__u64__O0__p1_feSameMaskO0P1(v_a_420_, v_b_421_);
lean_dec_ref(v_b_421_);
lean_dec_ref(v_a_420_);
v_r_423_ = lean_box(v_res_422_);
return v_r_423_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_siloasm_SecpCt_Field(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Gen__mask__u64__O0__p1(uint8_t builtin) {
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
