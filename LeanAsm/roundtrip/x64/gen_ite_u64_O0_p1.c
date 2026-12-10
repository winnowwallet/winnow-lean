// Lean compiler output
// Module: Gen_ite_u64_O0_p1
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
LEAN_EXPORT lean_object* l_RoundTripX64_ite__u64__O0__p1_feAddIteO0P1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_RoundTripX64_ite__u64__O0__p1_feAddIteO0P1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_RoundTripX64_ite__u64__O0__p1_feChooseIteO0P1(uint64_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_RoundTripX64_ite__u64__O0__p1_feChooseIteO0P1___boxed(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_RoundTripX64_ite__u64__O0__p1_feAddIteO0P1(lean_object* v_a_94_, lean_object* v_b_95_){
_start:
{
uint64_t v_a0_96_; uint64_t v_a1_97_; uint64_t v_a2_98_; uint64_t v_a3_99_; uint64_t v_a0_100_; uint64_t v_a1_101_; uint64_t v_a2_102_; uint64_t v_a3_103_; lean_object* v___x_105_; uint8_t v_isShared_106_; uint8_t v_isSharedCheck_186_; 
v_a0_96_ = lean_ctor_get_uint64(v_a_94_, 0);
v_a1_97_ = lean_ctor_get_uint64(v_a_94_, 8);
v_a2_98_ = lean_ctor_get_uint64(v_a_94_, 16);
v_a3_99_ = lean_ctor_get_uint64(v_a_94_, 24);
v_a0_100_ = lean_ctor_get_uint64(v_b_95_, 0);
v_a1_101_ = lean_ctor_get_uint64(v_b_95_, 8);
v_a2_102_ = lean_ctor_get_uint64(v_b_95_, 16);
v_a3_103_ = lean_ctor_get_uint64(v_b_95_, 24);
v_isSharedCheck_186_ = !lean_is_exclusive(v_b_95_);
if (v_isSharedCheck_186_ == 0)
{
v___x_105_ = v_b_95_;
v_isShared_106_ = v_isSharedCheck_186_;
goto v_resetjp_104_;
}
else
{
lean_dec(v_b_95_);
v___x_105_ = lean_box(0);
v_isShared_106_ = v_isSharedCheck_186_;
goto v_resetjp_104_;
}
v_resetjp_104_:
{
uint64_t v_v45_107_; uint64_t v_v55_108_; uint64_t v_v59_109_; uint64_t v_v63_110_; uint64_t v_v67_111_; uint64_t v_v71_112_; uint64_t v___x_113_; uint64_t v_v73_114_; uint64_t v_v82_115_; uint64_t v_v92_116_; uint64_t v_v102_117_; uint64_t v_v106_118_; uint64_t v_v110_119_; uint64_t v_v114_120_; uint64_t v_v118_121_; uint64_t v_v120_122_; uint64_t v_v129_123_; uint64_t v_v139_124_; uint64_t v_v149_125_; uint64_t v_v153_126_; uint64_t v_v157_127_; uint64_t v_v161_128_; uint64_t v_v165_129_; uint64_t v_v167_130_; uint64_t v_v176_131_; uint64_t v_v186_132_; uint64_t v_v196_133_; uint64_t v_v200_134_; uint64_t v_v204_135_; uint64_t v_v208_136_; uint64_t v_v212_137_; uint64_t v_v214_138_; uint64_t v___x_139_; uint64_t v_v223_140_; uint64_t v___x_141_; uint64_t v_v231_142_; uint64_t v_v235_143_; uint64_t v_v245_144_; uint64_t v_v249_145_; uint64_t v_v253_146_; uint64_t v_v257_147_; uint64_t v_v261_148_; uint64_t v_v263_149_; uint64_t v_v272_150_; uint64_t v_v282_151_; uint64_t v_v286_152_; uint64_t v_v288_153_; uint64_t v_v297_154_; uint64_t v_v307_155_; uint64_t v_v311_156_; uint64_t v_v313_157_; uint64_t v_v322_158_; uint64_t v_v332_159_; uint64_t v_v342_160_; uint64_t v_v346_161_; uint64_t v_v350_162_; uint64_t v_v354_163_; uint64_t v_v358_164_; uint64_t v_v360_165_; uint64_t v_v369_166_; uint64_t v_v379_167_; uint64_t v_v383_168_; uint64_t v_v385_169_; uint64_t v_v394_170_; uint64_t v_v404_171_; uint64_t v_v408_172_; uint64_t v_v410_173_; uint64_t v_v419_174_; uint64_t v_v429_175_; uint64_t v_v433_176_; uint64_t v_v435_177_; uint64_t v_v444_178_; uint8_t v___x_179_; 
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
v___x_179_ = lean_uint64_dec_eq(v_v444_178_, v___x_139_);
if (v___x_179_ == 0)
{
lean_object* v___x_181_; 
if (v_isShared_106_ == 0)
{
v___x_181_ = v___x_105_;
goto v_reusejp_180_;
}
else
{
lean_object* v_reuseFailAlloc_182_; 
v_reuseFailAlloc_182_ = lean_alloc_ctor(0, 0, 32);
v___x_181_ = v_reuseFailAlloc_182_;
goto v_reusejp_180_;
}
v_reusejp_180_:
{
lean_ctor_set_uint64(v___x_181_, 0, v_v332_159_);
lean_ctor_set_uint64(v___x_181_, 8, v_v369_166_);
lean_ctor_set_uint64(v___x_181_, 16, v_v394_170_);
lean_ctor_set_uint64(v___x_181_, 24, v_v419_174_);
return v___x_181_;
}
}
else
{
lean_object* v___x_184_; 
if (v_isShared_106_ == 0)
{
v___x_184_ = v___x_105_;
goto v_reusejp_183_;
}
else
{
lean_object* v_reuseFailAlloc_185_; 
v_reuseFailAlloc_185_ = lean_alloc_ctor(0, 0, 32);
v___x_184_ = v_reuseFailAlloc_185_;
goto v_reusejp_183_;
}
v_reusejp_183_:
{
lean_ctor_set_uint64(v___x_184_, 0, v_v235_143_);
lean_ctor_set_uint64(v___x_184_, 8, v_v272_150_);
lean_ctor_set_uint64(v___x_184_, 16, v_v297_154_);
lean_ctor_set_uint64(v___x_184_, 24, v_v322_158_);
return v___x_184_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_RoundTripX64_ite__u64__O0__p1_feAddIteO0P1___boxed(lean_object* v_a_187_, lean_object* v_b_188_){
_start:
{
lean_object* v_res_189_; 
v_res_189_ = l_RoundTripX64_ite__u64__O0__p1_feAddIteO0P1(v_a_187_, v_b_188_);
lean_dec_ref(v_a_187_);
return v_res_189_;
}
}
LEAN_EXPORT lean_object* l_RoundTripX64_ite__u64__O0__p1_feChooseIteO0P1(uint64_t v_m_190_, lean_object* v_a_191_, lean_object* v_b_192_){
_start:
{
uint64_t v___x_193_; uint8_t v___x_194_; 
v___x_193_ = 0ULL;
v___x_194_ = lean_uint64_dec_eq(v_m_190_, v___x_193_);
if (v___x_194_ == 0)
{
lean_inc_ref(v_a_191_);
return v_a_191_;
}
else
{
lean_inc_ref(v_b_192_);
return v_b_192_;
}
}
}
LEAN_EXPORT lean_object* l_RoundTripX64_ite__u64__O0__p1_feChooseIteO0P1___boxed(lean_object* v_m_195_, lean_object* v_a_196_, lean_object* v_b_197_){
_start:
{
uint64_t v_m_boxed_198_; lean_object* v_res_199_; 
v_m_boxed_198_ = lean_unbox_uint64(v_m_195_);
lean_dec_ref(v_m_195_);
v_res_199_ = l_RoundTripX64_ite__u64__O0__p1_feChooseIteO0P1(v_m_boxed_198_, v_a_196_, v_b_197_);
lean_dec_ref(v_b_197_);
lean_dec_ref(v_a_196_);
return v_res_199_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_siloasm_SecpCt_Field(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Gen__ite__u64__O0__p1(uint8_t builtin) {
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
