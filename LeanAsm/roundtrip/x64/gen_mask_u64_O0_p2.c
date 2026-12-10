// Lean compiler output
// Module: Gen_mask_u64_O0_p2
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
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O0__p2_feAddMaskO0P2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O0__p2_feAddMaskO0P2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O0__p2_feSubMaskO0P2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O0__p2_feSubMaskO0P2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O0__p2_feChooseMaskO0P2(uint64_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O0__p2_feChooseMaskO0P2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_RoundTripX64_mask__u64__O0__p2_feSameMaskO0P2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O0__p2_feSameMaskO0P2___boxed(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O0__p2_feAddMaskO0P2(lean_object* v_a_94_, lean_object* v_b_95_){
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
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O0__p2_feAddMaskO0P2___boxed(lean_object* v_a_196_, lean_object* v_b_197_){
_start:
{
lean_object* v_res_198_; 
v_res_198_ = l_RoundTripX64_mask__u64__O0__p2_feAddMaskO0P2(v_a_196_, v_b_197_);
lean_dec_ref(v_a_196_);
return v_res_198_;
}
}
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O0__p2_feSubMaskO0P2(lean_object* v_a_199_, lean_object* v_b_200_){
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
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O0__p2_feSubMaskO0P2___boxed(lean_object* v_a_268_, lean_object* v_b_269_){
_start:
{
lean_object* v_res_270_; 
v_res_270_ = l_RoundTripX64_mask__u64__O0__p2_feSubMaskO0P2(v_a_268_, v_b_269_);
lean_dec_ref(v_a_268_);
return v_res_270_;
}
}
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O0__p2_feChooseMaskO0P2(uint64_t v_m_271_, lean_object* v_a_272_, lean_object* v_b_273_){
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
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O0__p2_feChooseMaskO0P2___boxed(lean_object* v_m_302_, lean_object* v_a_303_, lean_object* v_b_304_){
_start:
{
uint64_t v_m_boxed_305_; lean_object* v_res_306_; 
v_m_boxed_305_ = lean_unbox_uint64(v_m_302_);
lean_dec_ref(v_m_302_);
v_res_306_ = l_RoundTripX64_mask__u64__O0__p2_feChooseMaskO0P2(v_m_boxed_305_, v_a_303_, v_b_304_);
lean_dec_ref(v_a_303_);
return v_res_306_;
}
}
LEAN_EXPORT uint8_t l_RoundTripX64_mask__u64__O0__p2_feSameMaskO0P2(lean_object* v_a_307_, lean_object* v_b_308_){
_start:
{
uint64_t v_a0_309_; uint64_t v_a1_310_; uint64_t v_a2_311_; uint64_t v_a3_312_; uint64_t v_a0_313_; uint64_t v_a1_314_; uint64_t v_a2_315_; uint64_t v_a3_316_; uint64_t v_v44_317_; uint64_t v_v54_318_; uint64_t v___x_319_; uint64_t v_v58_320_; uint64_t v_v62_321_; uint64_t v_v66_322_; uint64_t v_v75_323_; uint64_t v_v79_324_; uint64_t v___x_325_; uint64_t v_v81_326_; uint64_t v___x_327_; uint64_t v_v90_328_; uint64_t v_v94_329_; uint64_t v_v98_330_; uint64_t v___x_331_; uint64_t v_v102_332_; uint64_t v_v106_333_; uint64_t v_v110_334_; uint64_t v_v114_335_; uint64_t v_v118_336_; uint64_t v_v127_337_; uint64_t v_v131_338_; uint64_t v_v133_339_; uint64_t v___x_340_; uint64_t v___x_341_; uint64_t v___x_342_; uint64_t v___x_343_; uint64_t v___x_344_; uint64_t v___x_345_; uint64_t v_v137_346_; uint64_t v_v142_347_; uint64_t v_v152_348_; uint64_t v_v156_349_; uint64_t v_v160_350_; uint64_t v_v164_351_; uint64_t v_v173_352_; uint64_t v_v177_353_; uint64_t v_v179_354_; uint64_t v_v188_355_; uint64_t v_v192_356_; uint64_t v_v196_357_; uint64_t v_v200_358_; uint64_t v_v204_359_; uint64_t v_v208_360_; uint64_t v_v212_361_; uint64_t v_v216_362_; uint64_t v_v225_363_; uint64_t v_v235_364_; uint64_t v_v239_365_; uint64_t v_v243_366_; uint64_t v_v247_367_; uint64_t v_v256_368_; uint64_t v_v260_369_; uint64_t v_v262_370_; uint64_t v_v271_371_; uint64_t v_v275_372_; uint64_t v_v279_373_; uint64_t v_v283_374_; uint64_t v_v287_375_; uint64_t v_v291_376_; uint64_t v_v295_377_; uint64_t v_v299_378_; uint64_t v_v308_379_; uint64_t v_v318_380_; uint64_t v_v322_381_; uint64_t v_v326_382_; uint64_t v_v330_383_; uint64_t v_v339_384_; uint64_t v_v343_385_; uint64_t v_v345_386_; uint64_t v_v354_387_; uint64_t v_v358_388_; uint64_t v_v362_389_; uint64_t v___x_390_; uint64_t v_v366_391_; uint64_t v_v370_392_; uint64_t v_v374_393_; uint64_t v_v378_394_; uint64_t v_v382_395_; uint64_t v_v386_396_; uint64_t v_v390_397_; uint64_t v_v394_398_; uint64_t v_v398_399_; uint64_t v_v404_400_; uint64_t v_v405_401_; uint64_t v_v411_402_; uint64_t v_v412_403_; uint64_t v___x_404_; uint64_t v___x_405_; uint64_t v___x_406_; uint64_t v___x_407_; uint64_t v___x_408_; uint64_t v___x_409_; uint64_t v_v414_410_; uint64_t v_v417_411_; uint64_t v_v421_412_; uint64_t v_v423_413_; uint64_t v___x_414_; uint64_t v___x_415_; uint64_t v___x_416_; uint64_t v___x_417_; uint64_t v___x_418_; uint64_t v___x_419_; uint64_t v_v427_420_; uint64_t v_v434_421_; uint64_t v_v435_422_; uint64_t v_v441_423_; uint64_t v_v442_424_; uint64_t v___x_425_; uint64_t v___x_426_; uint64_t v___x_427_; uint64_t v___x_428_; uint64_t v_v447_429_; uint64_t v_v451_430_; uint64_t v_v453_431_; uint64_t v___x_432_; uint64_t v___x_433_; uint64_t v___x_434_; uint64_t v___x_435_; uint64_t v___x_436_; uint64_t v___x_437_; uint64_t v_v457_438_; uint64_t v_v464_439_; uint64_t v_v465_440_; uint64_t v_v471_441_; uint64_t v_v472_442_; uint64_t v___x_443_; uint64_t v___x_444_; uint64_t v___x_445_; uint64_t v___x_446_; uint64_t v_v477_447_; uint64_t v_v481_448_; uint64_t v___x_449_; uint64_t v___x_450_; uint64_t v___x_451_; uint64_t v___x_452_; uint64_t v___x_453_; uint64_t v___x_454_; uint64_t v_v482_455_; uint64_t v_v487_456_; uint64_t v_v488_457_; uint64_t v_v494_458_; uint64_t v_v495_459_; uint64_t v___x_460_; uint64_t v___x_461_; uint64_t v___x_462_; uint64_t v___x_463_; uint64_t v_v497_464_; uint64_t v_v498_465_; uint64_t v_v508_466_; uint64_t v_v509_467_; uint64_t v_v510_468_; uint64_t v_v511_469_; uint64_t v_v515_470_; uint64_t v___x_471_; uint64_t v___x_472_; uint64_t v___x_473_; uint64_t v___x_474_; uint64_t v___x_475_; uint64_t v___x_476_; uint64_t v_v516_477_; uint64_t v_v521_478_; uint64_t v_v522_479_; uint64_t v_v528_480_; uint64_t v_v529_481_; uint64_t v___x_482_; uint64_t v___x_483_; uint64_t v___x_484_; uint64_t v___x_485_; uint64_t v_v531_486_; uint64_t v_v532_487_; uint64_t v_v533_488_; uint64_t v_v535_489_; uint64_t v_v536_490_; uint64_t v_v537_491_; uint64_t v_v538_492_; uint64_t v_v542_493_; uint64_t v___x_494_; uint64_t v___x_495_; uint64_t v___x_496_; uint64_t v___x_497_; uint64_t v___x_498_; uint64_t v___x_499_; uint64_t v_v543_500_; uint64_t v_v548_501_; uint64_t v_v549_502_; uint64_t v_v555_503_; uint64_t v_v556_504_; uint64_t v___x_505_; uint64_t v___x_506_; uint64_t v___x_507_; uint64_t v___x_508_; uint64_t v_v558_509_; uint64_t v_v559_510_; uint64_t v_v560_511_; uint64_t v_v562_512_; uint64_t v_v563_513_; uint64_t v_v564_514_; uint64_t v_v565_515_; uint64_t v_v569_516_; uint64_t v_v573_517_; uint64_t v_v577_518_; uint64_t v_v581_519_; uint64_t v___x_520_; uint64_t v___x_521_; uint64_t v___x_522_; uint64_t v___x_523_; uint64_t v___x_524_; uint64_t v___x_525_; uint64_t v_v582_526_; uint64_t v_v587_527_; uint64_t v_v588_528_; uint64_t v_v594_529_; uint64_t v_v595_530_; uint64_t v___x_531_; uint64_t v___x_532_; uint64_t v___x_533_; uint64_t v___x_534_; uint8_t v___x_535_; 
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
v___x_340_ = lean_uint64_complement(v_v133_339_);
v___x_341_ = lean_uint64_land(v___x_340_, v___x_319_);
v___x_342_ = lean_uint64_lor(v___x_340_, v___x_319_);
v___x_343_ = lean_uint64_sub(v_v133_339_, v___x_319_);
v___x_344_ = lean_uint64_land(v___x_342_, v___x_343_);
v___x_345_ = lean_uint64_lor(v___x_341_, v___x_344_);
v_v137_346_ = lean_uint64_shift_right(v___x_345_, v___x_325_);
v_v142_347_ = lean_uint64_sub(v_a1_310_, v_a1_314_);
v_v152_348_ = lean_uint64_complement(v_v142_347_);
v_v156_349_ = lean_uint64_land(v_v152_348_, v___x_319_);
v_v160_350_ = lean_uint64_lor(v_v152_348_, v___x_319_);
v_v164_351_ = lean_uint64_sub(v_v142_347_, v___x_319_);
v_v173_352_ = lean_uint64_land(v_v160_350_, v_v164_351_);
v_v177_353_ = lean_uint64_lor(v_v156_349_, v_v173_352_);
v_v179_354_ = lean_uint64_shift_right(v_v177_353_, v___x_325_);
v_v188_355_ = lean_uint64_land(v_v179_354_, v___x_327_);
v_v192_356_ = lean_uint64_land(v_v188_355_, v___x_319_);
v_v196_357_ = lean_uint64_land(v_v192_356_, v___x_327_);
v_v200_358_ = lean_uint64_land(v_v196_357_, v___x_331_);
v_v204_359_ = lean_uint64_complement(v_v200_358_);
v_v208_360_ = lean_uint64_land(v_v204_359_, v___x_319_);
v_v212_361_ = lean_uint64_lor(v_v204_359_, v___x_319_);
v_v216_362_ = lean_uint64_sub(v_v200_358_, v___x_319_);
v_v225_363_ = lean_uint64_sub(v_a2_311_, v_a2_315_);
v_v235_364_ = lean_uint64_complement(v_v225_363_);
v_v239_365_ = lean_uint64_land(v_v235_364_, v___x_319_);
v_v243_366_ = lean_uint64_lor(v_v235_364_, v___x_319_);
v_v247_367_ = lean_uint64_sub(v_v225_363_, v___x_319_);
v_v256_368_ = lean_uint64_land(v_v243_366_, v_v247_367_);
v_v260_369_ = lean_uint64_lor(v_v239_365_, v_v256_368_);
v_v262_370_ = lean_uint64_shift_right(v_v260_369_, v___x_325_);
v_v271_371_ = lean_uint64_land(v_v262_370_, v___x_327_);
v_v275_372_ = lean_uint64_land(v_v271_371_, v___x_319_);
v_v279_373_ = lean_uint64_land(v_v275_372_, v___x_327_);
v_v283_374_ = lean_uint64_land(v_v279_373_, v___x_331_);
v_v287_375_ = lean_uint64_complement(v_v283_374_);
v_v291_376_ = lean_uint64_land(v_v287_375_, v___x_319_);
v_v295_377_ = lean_uint64_lor(v_v287_375_, v___x_319_);
v_v299_378_ = lean_uint64_sub(v_v283_374_, v___x_319_);
v_v308_379_ = lean_uint64_sub(v_a3_312_, v_a3_316_);
v_v318_380_ = lean_uint64_complement(v_v308_379_);
v_v322_381_ = lean_uint64_land(v_v318_380_, v___x_319_);
v_v326_382_ = lean_uint64_lor(v_v318_380_, v___x_319_);
v_v330_383_ = lean_uint64_sub(v_v308_379_, v___x_319_);
v_v339_384_ = lean_uint64_land(v_v326_382_, v_v330_383_);
v_v343_385_ = lean_uint64_lor(v_v322_381_, v_v339_384_);
v_v345_386_ = lean_uint64_shift_right(v_v343_385_, v___x_325_);
v_v354_387_ = lean_uint64_land(v_v345_386_, v___x_327_);
v_v358_388_ = lean_uint64_land(v_v354_387_, v___x_319_);
v_v362_389_ = lean_uint64_land(v_v358_388_, v___x_327_);
v___x_390_ = 18446744073709551360ULL;
v_v366_391_ = lean_uint64_land(v_v362_389_, v___x_390_);
v_v370_392_ = lean_uint64_lor(v_v366_391_, v_v362_389_);
v_v374_393_ = lean_uint64_land(v_v370_392_, v___x_390_);
v_v378_394_ = lean_uint64_land(v_v279_373_, v___x_390_);
v_v382_395_ = lean_uint64_lor(v_v378_394_, v_v279_373_);
v_v386_396_ = lean_uint64_land(v_v382_395_, v___x_390_);
v_v390_397_ = lean_uint64_land(v_v196_357_, v___x_390_);
v_v394_398_ = lean_uint64_lor(v_v390_397_, v_v196_357_);
v_v398_399_ = lean_uint64_land(v_v394_398_, v___x_390_);
v_v404_400_ = lean_uint64_land(v_v137_346_, v___x_327_);
v_v405_401_ = lean_uint64_land(v_v404_400_, v___x_319_);
v_v411_402_ = lean_uint64_land(v_v405_401_, v___x_327_);
v_v412_403_ = lean_uint64_land(v_v411_402_, v___x_331_);
v___x_404_ = lean_uint64_complement(v_v412_403_);
v___x_405_ = lean_uint64_land(v___x_404_, v___x_319_);
v___x_406_ = lean_uint64_lor(v___x_404_, v___x_319_);
v___x_407_ = lean_uint64_sub(v_v412_403_, v___x_319_);
v___x_408_ = lean_uint64_land(v___x_406_, v___x_407_);
v___x_409_ = lean_uint64_lor(v___x_405_, v___x_408_);
v_v414_410_ = lean_uint64_shift_right(v___x_409_, v___x_325_);
v_v417_411_ = lean_uint64_land(v_v212_361_, v_v216_362_);
v_v421_412_ = lean_uint64_lor(v_v208_360_, v_v417_411_);
v_v423_413_ = lean_uint64_shift_right(v_v421_412_, v___x_325_);
v___x_414_ = lean_uint64_complement(v_v423_413_);
v___x_415_ = lean_uint64_land(v___x_414_, v___x_319_);
v___x_416_ = lean_uint64_lor(v___x_414_, v___x_319_);
v___x_417_ = lean_uint64_sub(v_v423_413_, v___x_319_);
v___x_418_ = lean_uint64_land(v___x_416_, v___x_417_);
v___x_419_ = lean_uint64_lor(v___x_415_, v___x_418_);
v_v427_420_ = lean_uint64_shift_right(v___x_419_, v___x_325_);
v_v434_421_ = lean_uint64_land(v_v427_420_, v___x_327_);
v_v435_422_ = lean_uint64_land(v_v434_421_, v___x_319_);
v_v441_423_ = lean_uint64_land(v_v435_422_, v___x_327_);
v_v442_424_ = lean_uint64_land(v_v441_423_, v___x_331_);
v___x_425_ = lean_uint64_complement(v_v442_424_);
v___x_426_ = lean_uint64_land(v___x_425_, v___x_319_);
v___x_427_ = lean_uint64_lor(v___x_425_, v___x_319_);
v___x_428_ = lean_uint64_sub(v_v442_424_, v___x_319_);
v_v447_429_ = lean_uint64_land(v_v295_377_, v_v299_378_);
v_v451_430_ = lean_uint64_lor(v_v291_376_, v_v447_429_);
v_v453_431_ = lean_uint64_shift_right(v_v451_430_, v___x_325_);
v___x_432_ = lean_uint64_complement(v_v453_431_);
v___x_433_ = lean_uint64_land(v___x_432_, v___x_319_);
v___x_434_ = lean_uint64_lor(v___x_432_, v___x_319_);
v___x_435_ = lean_uint64_sub(v_v453_431_, v___x_319_);
v___x_436_ = lean_uint64_land(v___x_434_, v___x_435_);
v___x_437_ = lean_uint64_lor(v___x_433_, v___x_436_);
v_v457_438_ = lean_uint64_shift_right(v___x_437_, v___x_325_);
v_v464_439_ = lean_uint64_land(v_v457_438_, v___x_327_);
v_v465_440_ = lean_uint64_land(v_v464_439_, v___x_319_);
v_v471_441_ = lean_uint64_land(v_v465_440_, v___x_327_);
v_v472_442_ = lean_uint64_land(v_v471_441_, v___x_331_);
v___x_443_ = lean_uint64_complement(v_v472_442_);
v___x_444_ = lean_uint64_land(v___x_443_, v___x_319_);
v___x_445_ = lean_uint64_lor(v___x_443_, v___x_319_);
v___x_446_ = lean_uint64_sub(v_v472_442_, v___x_319_);
v_v477_447_ = lean_uint64_lor(v_v374_393_, v_v362_389_);
v_v481_448_ = lean_uint64_land(v_v477_447_, v___x_319_);
v___x_449_ = lean_uint64_complement(v_v481_448_);
v___x_450_ = lean_uint64_land(v___x_449_, v___x_319_);
v___x_451_ = lean_uint64_lor(v___x_449_, v___x_319_);
v___x_452_ = lean_uint64_sub(v_v481_448_, v___x_319_);
v___x_453_ = lean_uint64_land(v___x_451_, v___x_452_);
v___x_454_ = lean_uint64_lor(v___x_450_, v___x_453_);
v_v482_455_ = lean_uint64_shift_right(v___x_454_, v___x_325_);
v_v487_456_ = lean_uint64_land(v_v482_455_, v___x_327_);
v_v488_457_ = lean_uint64_land(v_v487_456_, v___x_319_);
v_v494_458_ = lean_uint64_land(v_v488_457_, v___x_327_);
v_v495_459_ = lean_uint64_land(v_v494_458_, v___x_331_);
v___x_460_ = lean_uint64_complement(v_v495_459_);
v___x_461_ = lean_uint64_land(v___x_460_, v___x_319_);
v___x_462_ = lean_uint64_lor(v___x_460_, v___x_319_);
v___x_463_ = lean_uint64_sub(v_v495_459_, v___x_319_);
v_v497_464_ = lean_uint64_land(v_v494_458_, v___x_390_);
v_v498_465_ = lean_uint64_land(v_v497_464_, v___x_390_);
v_v508_466_ = lean_uint64_lor(v_v497_464_, v_v471_441_);
v_v509_467_ = lean_uint64_land(v_v508_466_, v___x_390_);
v_v510_468_ = lean_uint64_lor(v_v509_467_, v_v471_441_);
v_v511_469_ = lean_uint64_lor(v_v386_396_, v_v279_373_);
v_v515_470_ = lean_uint64_land(v_v511_469_, v___x_319_);
v___x_471_ = lean_uint64_complement(v_v515_470_);
v___x_472_ = lean_uint64_land(v___x_471_, v___x_319_);
v___x_473_ = lean_uint64_lor(v___x_471_, v___x_319_);
v___x_474_ = lean_uint64_sub(v_v515_470_, v___x_319_);
v___x_475_ = lean_uint64_land(v___x_473_, v___x_474_);
v___x_476_ = lean_uint64_lor(v___x_472_, v___x_475_);
v_v516_477_ = lean_uint64_shift_right(v___x_476_, v___x_325_);
v_v521_478_ = lean_uint64_land(v_v516_477_, v___x_327_);
v_v522_479_ = lean_uint64_land(v_v521_478_, v___x_319_);
v_v528_480_ = lean_uint64_land(v_v522_479_, v___x_327_);
v_v529_481_ = lean_uint64_land(v_v528_480_, v___x_331_);
v___x_482_ = lean_uint64_complement(v_v529_481_);
v___x_483_ = lean_uint64_land(v___x_482_, v___x_319_);
v___x_484_ = lean_uint64_lor(v___x_482_, v___x_319_);
v___x_485_ = lean_uint64_sub(v_v529_481_, v___x_319_);
v_v531_486_ = lean_uint64_land(v_v528_480_, v___x_390_);
v_v532_487_ = lean_uint64_lor(v_v531_486_, v_v471_441_);
v_v533_488_ = lean_uint64_land(v_v532_487_, v___x_390_);
v_v535_489_ = lean_uint64_lor(v_v531_486_, v_v441_423_);
v_v536_490_ = lean_uint64_land(v_v535_489_, v___x_390_);
v_v537_491_ = lean_uint64_lor(v_v536_490_, v_v441_423_);
v_v538_492_ = lean_uint64_lor(v_v398_399_, v_v196_357_);
v_v542_493_ = lean_uint64_land(v_v538_492_, v___x_319_);
v___x_494_ = lean_uint64_complement(v_v542_493_);
v___x_495_ = lean_uint64_land(v___x_494_, v___x_319_);
v___x_496_ = lean_uint64_lor(v___x_494_, v___x_319_);
v___x_497_ = lean_uint64_sub(v_v542_493_, v___x_319_);
v___x_498_ = lean_uint64_land(v___x_496_, v___x_497_);
v___x_499_ = lean_uint64_lor(v___x_495_, v___x_498_);
v_v543_500_ = lean_uint64_shift_right(v___x_499_, v___x_325_);
v_v548_501_ = lean_uint64_land(v_v543_500_, v___x_327_);
v_v549_502_ = lean_uint64_land(v_v548_501_, v___x_319_);
v_v555_503_ = lean_uint64_land(v_v549_502_, v___x_327_);
v_v556_504_ = lean_uint64_land(v_v555_503_, v___x_331_);
v___x_505_ = lean_uint64_complement(v_v556_504_);
v___x_506_ = lean_uint64_land(v___x_505_, v___x_319_);
v___x_507_ = lean_uint64_lor(v___x_505_, v___x_319_);
v___x_508_ = lean_uint64_sub(v_v556_504_, v___x_319_);
v_v558_509_ = lean_uint64_land(v_v555_503_, v___x_390_);
v_v559_510_ = lean_uint64_lor(v_v558_509_, v_v441_423_);
v_v560_511_ = lean_uint64_land(v_v559_510_, v___x_390_);
v_v562_512_ = lean_uint64_lor(v_v558_509_, v_v411_402_);
v_v563_513_ = lean_uint64_land(v_v562_512_, v___x_390_);
v_v564_514_ = lean_uint64_lor(v_v563_513_, v_v411_402_);
v_v565_515_ = lean_uint64_land(v_v98_330_, v___x_390_);
v_v569_516_ = lean_uint64_lor(v_v565_515_, v_v98_330_);
v_v573_517_ = lean_uint64_land(v_v569_516_, v___x_390_);
v_v577_518_ = lean_uint64_lor(v_v573_517_, v_v98_330_);
v_v581_519_ = lean_uint64_land(v_v577_518_, v___x_319_);
v___x_520_ = lean_uint64_complement(v_v581_519_);
v___x_521_ = lean_uint64_land(v___x_520_, v___x_319_);
v___x_522_ = lean_uint64_lor(v___x_520_, v___x_319_);
v___x_523_ = lean_uint64_sub(v_v581_519_, v___x_319_);
v___x_524_ = lean_uint64_land(v___x_522_, v___x_523_);
v___x_525_ = lean_uint64_lor(v___x_521_, v___x_524_);
v_v582_526_ = lean_uint64_shift_right(v___x_525_, v___x_325_);
v_v587_527_ = lean_uint64_land(v_v582_526_, v___x_327_);
v_v588_528_ = lean_uint64_land(v_v587_527_, v___x_319_);
v_v594_529_ = lean_uint64_land(v_v588_528_, v___x_327_);
v_v595_530_ = lean_uint64_land(v_v594_529_, v___x_331_);
v___x_531_ = lean_uint64_complement(v_v595_530_);
v___x_532_ = lean_uint64_land(v___x_531_, v___x_319_);
v___x_533_ = lean_uint64_lor(v___x_531_, v___x_319_);
v___x_534_ = 0ULL;
v___x_535_ = lean_uint64_dec_eq(v_v414_410_, v___x_534_);
if (v___x_535_ == 0)
{
uint64_t v___x_536_; uint64_t v_v597_537_; uint64_t v___x_538_; uint64_t v___x_539_; uint64_t v_v596_540_; uint8_t v___x_541_; 
v___x_536_ = lean_uint64_sub(v_v595_530_, v___x_319_);
v_v597_537_ = lean_uint64_land(v_v594_529_, v___x_390_);
v___x_538_ = lean_uint64_land(v___x_533_, v___x_536_);
v___x_539_ = lean_uint64_lor(v___x_532_, v___x_538_);
v_v596_540_ = lean_uint64_shift_right(v___x_539_, v___x_325_);
v___x_541_ = lean_uint64_dec_eq(v_v596_540_, v___x_534_);
if (v___x_541_ == 0)
{
uint64_t v_v601_542_; uint64_t v_v602_543_; uint64_t v_v603_544_; uint64_t v___x_545_; uint8_t v___x_546_; 
v_v601_542_ = lean_uint64_lor(v_v597_537_, v___x_319_);
v_v602_543_ = lean_uint64_land(v_v601_542_, v___x_390_);
v_v603_544_ = lean_uint64_lor(v_v602_543_, v___x_319_);
v___x_545_ = lean_uint64_land(v_v603_544_, v___x_319_);
v___x_546_ = lean_uint64_dec_eq(v___x_545_, v___x_534_);
if (v___x_546_ == 0)
{
uint8_t v___x_547_; 
v___x_547_ = 1;
return v___x_547_;
}
else
{
return v___x_541_;
}
}
else
{
uint64_t v_v598_548_; uint64_t v_v599_549_; uint64_t v_v600_550_; uint64_t v___x_551_; uint8_t v___x_552_; 
v_v598_548_ = lean_uint64_lor(v_v597_537_, v_v411_402_);
v_v599_549_ = lean_uint64_land(v_v598_548_, v___x_390_);
v_v600_550_ = lean_uint64_lor(v_v599_549_, v_v411_402_);
v___x_551_ = lean_uint64_land(v_v600_550_, v___x_319_);
v___x_552_ = lean_uint64_dec_eq(v___x_551_, v___x_534_);
if (v___x_552_ == 0)
{
return v___x_541_;
}
else
{
return v___x_535_;
}
}
}
else
{
uint64_t v___x_553_; uint64_t v___x_554_; uint64_t v_v444_555_; uint8_t v___x_556_; 
v___x_553_ = lean_uint64_land(v___x_427_, v___x_428_);
v___x_554_ = lean_uint64_lor(v___x_426_, v___x_553_);
v_v444_555_ = lean_uint64_shift_right(v___x_554_, v___x_325_);
v___x_556_ = lean_uint64_dec_eq(v_v444_555_, v___x_534_);
if (v___x_556_ == 0)
{
uint64_t v___x_557_; uint64_t v___x_558_; uint64_t v_v557_559_; uint8_t v___x_560_; 
v___x_557_ = lean_uint64_land(v___x_507_, v___x_508_);
v___x_558_ = lean_uint64_lor(v___x_506_, v___x_557_);
v_v557_559_ = lean_uint64_shift_right(v___x_558_, v___x_325_);
v___x_560_ = lean_uint64_dec_eq(v_v557_559_, v___x_534_);
if (v___x_560_ == 0)
{
uint64_t v___x_561_; uint8_t v___x_562_; 
v___x_561_ = lean_uint64_land(v_v564_514_, v___x_319_);
v___x_562_ = lean_uint64_dec_eq(v___x_561_, v___x_534_);
if (v___x_562_ == 0)
{
return v___x_535_;
}
else
{
return v___x_560_;
}
}
else
{
uint64_t v_v561_563_; uint64_t v___x_564_; uint8_t v___x_565_; 
v_v561_563_ = lean_uint64_lor(v_v560_511_, v_v441_423_);
v___x_564_ = lean_uint64_land(v_v561_563_, v___x_319_);
v___x_565_ = lean_uint64_dec_eq(v___x_564_, v___x_534_);
if (v___x_565_ == 0)
{
return v___x_560_;
}
else
{
return v___x_556_;
}
}
}
else
{
uint64_t v___x_566_; uint64_t v___x_567_; uint64_t v_v474_568_; uint8_t v___x_569_; 
v___x_566_ = lean_uint64_land(v___x_445_, v___x_446_);
v___x_567_ = lean_uint64_lor(v___x_444_, v___x_566_);
v_v474_568_ = lean_uint64_shift_right(v___x_567_, v___x_325_);
v___x_569_ = lean_uint64_dec_eq(v_v474_568_, v___x_534_);
if (v___x_569_ == 0)
{
uint64_t v___x_570_; uint64_t v___x_571_; uint64_t v_v530_572_; uint8_t v___x_573_; 
v___x_570_ = lean_uint64_land(v___x_484_, v___x_485_);
v___x_571_ = lean_uint64_lor(v___x_483_, v___x_570_);
v_v530_572_ = lean_uint64_shift_right(v___x_571_, v___x_325_);
v___x_573_ = lean_uint64_dec_eq(v_v530_572_, v___x_534_);
if (v___x_573_ == 0)
{
uint64_t v___x_574_; uint8_t v___x_575_; 
v___x_574_ = lean_uint64_land(v_v537_491_, v___x_319_);
v___x_575_ = lean_uint64_dec_eq(v___x_574_, v___x_534_);
if (v___x_575_ == 0)
{
return v___x_556_;
}
else
{
return v___x_573_;
}
}
else
{
uint64_t v_v534_576_; uint64_t v___x_577_; uint8_t v___x_578_; 
v_v534_576_ = lean_uint64_lor(v_v533_488_, v_v471_441_);
v___x_577_ = lean_uint64_land(v_v534_576_, v___x_319_);
v___x_578_ = lean_uint64_dec_eq(v___x_577_, v___x_534_);
if (v___x_578_ == 0)
{
return v___x_573_;
}
else
{
return v___x_569_;
}
}
}
else
{
uint64_t v___x_579_; uint64_t v___x_580_; uint64_t v_v496_581_; uint8_t v___x_582_; 
v___x_579_ = lean_uint64_land(v___x_462_, v___x_463_);
v___x_580_ = lean_uint64_lor(v___x_461_, v___x_579_);
v_v496_581_ = lean_uint64_shift_right(v___x_580_, v___x_325_);
v___x_582_ = lean_uint64_dec_eq(v_v496_581_, v___x_534_);
if (v___x_582_ == 0)
{
uint64_t v___x_583_; uint8_t v___x_584_; 
v___x_583_ = lean_uint64_land(v_v510_468_, v___x_319_);
v___x_584_ = lean_uint64_dec_eq(v___x_583_, v___x_534_);
if (v___x_584_ == 0)
{
return v___x_569_;
}
else
{
return v___x_582_;
}
}
else
{
uint64_t v___x_585_; uint8_t v___x_586_; 
v___x_585_ = lean_uint64_land(v_v498_465_, v___x_319_);
v___x_586_ = lean_uint64_dec_eq(v___x_585_, v___x_534_);
if (v___x_586_ == 0)
{
return v___x_582_;
}
else
{
uint8_t v___x_587_; 
v___x_587_ = 0;
return v___x_587_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_RoundTripX64_mask__u64__O0__p2_feSameMaskO0P2___boxed(lean_object* v_a_588_, lean_object* v_b_589_){
_start:
{
uint8_t v_res_590_; lean_object* v_r_591_; 
v_res_590_ = l_RoundTripX64_mask__u64__O0__p2_feSameMaskO0P2(v_a_588_, v_b_589_);
lean_dec_ref(v_b_589_);
lean_dec_ref(v_a_588_);
v_r_591_ = lean_box(v_res_590_);
return v_r_591_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_siloasm_SecpCt_Field(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Gen__mask__u64__O0__p2(uint8_t builtin) {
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
