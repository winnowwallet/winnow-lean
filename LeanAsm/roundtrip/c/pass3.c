// Lean compiler output
// Module: Pass2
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
uint8_t lean_uint64_dec_eq(uint64_t, uint64_t);
uint64_t lean_uint64_land(uint64_t, uint64_t);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_mul(uint64_t, uint64_t);
uint64_t lean_uint64_add(uint64_t, uint64_t);
uint64_t lean_uint64_shift_left(uint64_t, uint64_t);
uint64_t lean_uint64_complement(uint64_t);
uint64_t lean_uint64_lor(uint64_t, uint64_t);
uint64_t lean_uint64_sub(uint64_t, uint64_t);
LEAN_EXPORT lean_object* l_RoundTripC_feAdd__c__p2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_RoundTripC_feAdd__c__p2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_RoundTripC_feSub__c__p2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_RoundTripC_feSub__c__p2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_RoundTripC_feChoose__c__p2(uint64_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_RoundTripC_feChoose__c__p2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_RoundTripC_feSame__c__p2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_RoundTripC_feSame__c__p2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_RoundTripC_feMul__c__p2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_RoundTripC_feMul__c__p2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_RoundTripC_feAdd__c__p2(lean_object* v_a_1_, lean_object* v_b_2_){
_start:
{
uint64_t v_a0_3_; uint64_t v_a1_4_; uint64_t v_a2_5_; uint64_t v_a3_6_; uint64_t v_a0_7_; uint64_t v_a1_8_; uint64_t v_a2_9_; uint64_t v_a3_10_; lean_object* v___x_12_; uint8_t v_isShared_13_; uint8_t v_isSharedCheck_102_; 
v_a0_3_ = lean_ctor_get_uint64(v_a_1_, 0);
v_a1_4_ = lean_ctor_get_uint64(v_a_1_, 8);
v_a2_5_ = lean_ctor_get_uint64(v_a_1_, 16);
v_a3_6_ = lean_ctor_get_uint64(v_a_1_, 24);
v_a0_7_ = lean_ctor_get_uint64(v_b_2_, 0);
v_a1_8_ = lean_ctor_get_uint64(v_b_2_, 8);
v_a2_9_ = lean_ctor_get_uint64(v_b_2_, 16);
v_a3_10_ = lean_ctor_get_uint64(v_b_2_, 24);
v_isSharedCheck_102_ = !lean_is_exclusive(v_b_2_);
if (v_isSharedCheck_102_ == 0)
{
v___x_12_ = v_b_2_;
v_isShared_13_ = v_isSharedCheck_102_;
goto v_resetjp_11_;
}
else
{
lean_dec(v_b_2_);
v___x_12_ = lean_box(0);
v_isShared_13_ = v_isSharedCheck_102_;
goto v_resetjp_11_;
}
v_resetjp_11_:
{
uint64_t v_x8_14_; uint64_t v_x9_15_; uint64_t v_00x10_16_; uint64_t v_00x11_17_; uint64_t v_00x12_18_; uint64_t v_00x13_19_; uint64_t v_00x14_20_; uint64_t v_00x15_21_; uint64_t v_00x16_22_; uint64_t v_00x17_23_; uint64_t v_00x18_24_; uint64_t v_00x19_25_; uint64_t v_00x20_26_; uint64_t v_00x21_27_; uint64_t v_00x22_28_; uint64_t v_00x23_29_; uint64_t v_00x24_30_; uint64_t v_00x25_31_; uint64_t v_00x26_32_; uint64_t v_00x27_33_; uint64_t v_00x28_34_; uint64_t v_00x29_35_; uint64_t v_00x30_36_; uint64_t v_00x31_37_; uint64_t v_00x32_38_; uint64_t v_00x33_39_; uint64_t v_00x34_40_; uint64_t v_00x35_41_; uint64_t v_00x36_42_; uint64_t v_00x37_43_; uint64_t v_00x38_44_; uint64_t v_00x39_45_; uint64_t v_00x40_46_; uint64_t v_00x41_47_; uint64_t v_00x42_48_; uint64_t v_00x43_49_; uint64_t v_00x44_50_; uint64_t v_00x45_51_; uint64_t v_00x46_52_; uint64_t v_00x47_53_; uint64_t v_00x48_54_; uint64_t v_00x49_55_; uint64_t v_00x50_56_; uint64_t v_00x51_57_; uint64_t v_00x52_58_; uint64_t v_00x53_59_; uint64_t v_00x54_60_; uint64_t v_00x55_61_; uint64_t v_00x56_62_; uint64_t v_00x57_63_; uint64_t v_00x58_64_; uint64_t v_00x59_65_; uint64_t v_00x60_66_; uint64_t v_00x61_67_; uint64_t v_00x62_68_; uint64_t v_00x63_69_; uint64_t v_00x64_70_; uint64_t v_00x65_71_; uint64_t v_00x66_72_; uint64_t v_00x67_73_; uint64_t v_00x68_74_; uint64_t v_00x69_75_; uint64_t v_00x70_76_; uint64_t v_00x71_77_; uint64_t v_00x72_78_; uint64_t v_00x73_79_; uint64_t v_00x74_80_; uint64_t v_00x75_81_; uint64_t v_00x76_82_; uint64_t v_00x77_83_; uint64_t v_00x78_84_; uint64_t v_00x79_85_; uint64_t v_00x80_86_; uint64_t v_00x81_87_; uint64_t v_00x82_88_; uint64_t v_00x83_89_; uint64_t v_00x84_90_; uint64_t v_00x85_91_; uint64_t v_00x86_92_; uint64_t v_00x87_93_; uint64_t v_00x88_94_; uint64_t v_00x89_95_; uint64_t v_00x90_96_; uint64_t v_00x91_97_; uint64_t v_00x92_98_; lean_object* v___x_100_; 
v_x8_14_ = lean_uint64_add(v_a0_3_, v_a0_7_);
v_x9_15_ = lean_uint64_land(v_a0_3_, v_a0_7_);
v_00x10_16_ = lean_uint64_lor(v_a0_3_, v_a0_7_);
v_00x11_17_ = lean_uint64_complement(v_x8_14_);
v_00x12_18_ = lean_uint64_land(v_00x10_16_, v_00x11_17_);
v_00x13_19_ = lean_uint64_lor(v_x9_15_, v_00x12_18_);
v_00x14_20_ = 63ULL;
v_00x15_21_ = lean_uint64_shift_right(v_00x13_19_, v_00x14_20_);
v_00x16_22_ = lean_uint64_add(v_a1_4_, v_a1_8_);
v_00x17_23_ = lean_uint64_add(v_00x16_22_, v_00x15_21_);
v_00x18_24_ = lean_uint64_land(v_a1_4_, v_a1_8_);
v_00x19_25_ = lean_uint64_lor(v_a1_4_, v_a1_8_);
v_00x20_26_ = lean_uint64_complement(v_00x17_23_);
v_00x21_27_ = lean_uint64_land(v_00x19_25_, v_00x20_26_);
v_00x22_28_ = lean_uint64_lor(v_00x18_24_, v_00x21_27_);
v_00x23_29_ = lean_uint64_shift_right(v_00x22_28_, v_00x14_20_);
v_00x24_30_ = lean_uint64_add(v_a2_5_, v_a2_9_);
v_00x25_31_ = lean_uint64_add(v_00x24_30_, v_00x23_29_);
v_00x26_32_ = lean_uint64_land(v_a2_5_, v_a2_9_);
v_00x27_33_ = lean_uint64_lor(v_a2_5_, v_a2_9_);
v_00x28_34_ = lean_uint64_complement(v_00x25_31_);
v_00x29_35_ = lean_uint64_land(v_00x27_33_, v_00x28_34_);
v_00x30_36_ = lean_uint64_lor(v_00x26_32_, v_00x29_35_);
v_00x31_37_ = lean_uint64_shift_right(v_00x30_36_, v_00x14_20_);
v_00x32_38_ = lean_uint64_add(v_a3_6_, v_a3_10_);
v_00x33_39_ = lean_uint64_add(v_00x32_38_, v_00x31_37_);
v_00x34_40_ = lean_uint64_land(v_a3_6_, v_a3_10_);
v_00x35_41_ = lean_uint64_lor(v_a3_6_, v_a3_10_);
v_00x36_42_ = lean_uint64_complement(v_00x33_39_);
v_00x37_43_ = lean_uint64_land(v_00x35_41_, v_00x36_42_);
v_00x38_44_ = lean_uint64_lor(v_00x34_40_, v_00x37_43_);
v_00x39_45_ = lean_uint64_shift_right(v_00x38_44_, v_00x14_20_);
v_00x40_46_ = 4294968273ULL;
v_00x41_47_ = 0ULL;
v_00x42_48_ = lean_uint64_sub(v_00x41_47_, v_00x39_45_);
v_00x43_49_ = lean_uint64_land(v_00x40_46_, v_00x42_48_);
v_00x44_50_ = lean_uint64_add(v_x8_14_, v_00x43_49_);
v_00x45_51_ = lean_uint64_land(v_x8_14_, v_00x43_49_);
v_00x46_52_ = lean_uint64_lor(v_x8_14_, v_00x43_49_);
v_00x47_53_ = lean_uint64_complement(v_00x44_50_);
v_00x48_54_ = lean_uint64_land(v_00x46_52_, v_00x47_53_);
v_00x49_55_ = lean_uint64_lor(v_00x45_51_, v_00x48_54_);
v_00x50_56_ = lean_uint64_shift_right(v_00x49_55_, v_00x14_20_);
v_00x51_57_ = lean_uint64_add(v_00x17_23_, v_00x50_56_);
v_00x52_58_ = lean_uint64_complement(v_00x51_57_);
v_00x53_59_ = lean_uint64_land(v_00x17_23_, v_00x52_58_);
v_00x54_60_ = lean_uint64_shift_right(v_00x53_59_, v_00x14_20_);
v_00x55_61_ = lean_uint64_add(v_00x25_31_, v_00x54_60_);
v_00x56_62_ = lean_uint64_complement(v_00x55_61_);
v_00x57_63_ = lean_uint64_land(v_00x25_31_, v_00x56_62_);
v_00x58_64_ = lean_uint64_shift_right(v_00x57_63_, v_00x14_20_);
v_00x59_65_ = lean_uint64_add(v_00x33_39_, v_00x58_64_);
v_00x60_66_ = lean_uint64_add(v_00x44_50_, v_00x40_46_);
v_00x61_67_ = lean_uint64_land(v_00x44_50_, v_00x40_46_);
v_00x62_68_ = lean_uint64_lor(v_00x44_50_, v_00x40_46_);
v_00x63_69_ = lean_uint64_complement(v_00x60_66_);
v_00x64_70_ = lean_uint64_land(v_00x62_68_, v_00x63_69_);
v_00x65_71_ = lean_uint64_lor(v_00x61_67_, v_00x64_70_);
v_00x66_72_ = lean_uint64_shift_right(v_00x65_71_, v_00x14_20_);
v_00x67_73_ = lean_uint64_add(v_00x51_57_, v_00x66_72_);
v_00x68_74_ = lean_uint64_complement(v_00x67_73_);
v_00x69_75_ = lean_uint64_land(v_00x51_57_, v_00x68_74_);
v_00x70_76_ = lean_uint64_shift_right(v_00x69_75_, v_00x14_20_);
v_00x71_77_ = lean_uint64_add(v_00x55_61_, v_00x70_76_);
v_00x72_78_ = lean_uint64_complement(v_00x71_77_);
v_00x73_79_ = lean_uint64_land(v_00x55_61_, v_00x72_78_);
v_00x74_80_ = lean_uint64_shift_right(v_00x73_79_, v_00x14_20_);
v_00x75_81_ = lean_uint64_add(v_00x59_65_, v_00x74_80_);
v_00x76_82_ = lean_uint64_complement(v_00x75_81_);
v_00x77_83_ = lean_uint64_land(v_00x59_65_, v_00x76_82_);
v_00x78_84_ = lean_uint64_shift_right(v_00x77_83_, v_00x14_20_);
v_00x79_85_ = lean_uint64_sub(v_00x41_47_, v_00x78_84_);
v_00x80_86_ = lean_uint64_land(v_00x60_66_, v_00x79_85_);
v_00x81_87_ = lean_uint64_complement(v_00x79_85_);
v_00x82_88_ = lean_uint64_land(v_00x44_50_, v_00x81_87_);
v_00x83_89_ = lean_uint64_lor(v_00x80_86_, v_00x82_88_);
v_00x84_90_ = lean_uint64_land(v_00x67_73_, v_00x79_85_);
v_00x85_91_ = lean_uint64_land(v_00x51_57_, v_00x81_87_);
v_00x86_92_ = lean_uint64_lor(v_00x84_90_, v_00x85_91_);
v_00x87_93_ = lean_uint64_land(v_00x71_77_, v_00x79_85_);
v_00x88_94_ = lean_uint64_land(v_00x55_61_, v_00x81_87_);
v_00x89_95_ = lean_uint64_lor(v_00x87_93_, v_00x88_94_);
v_00x90_96_ = lean_uint64_land(v_00x75_81_, v_00x79_85_);
v_00x91_97_ = lean_uint64_land(v_00x59_65_, v_00x81_87_);
v_00x92_98_ = lean_uint64_lor(v_00x90_96_, v_00x91_97_);
if (v_isShared_13_ == 0)
{
v___x_100_ = v___x_12_;
goto v_reusejp_99_;
}
else
{
lean_object* v_reuseFailAlloc_101_; 
v_reuseFailAlloc_101_ = lean_alloc_ctor(0, 0, 32);
v___x_100_ = v_reuseFailAlloc_101_;
goto v_reusejp_99_;
}
v_reusejp_99_:
{
lean_ctor_set_uint64(v___x_100_, 0, v_00x83_89_);
lean_ctor_set_uint64(v___x_100_, 8, v_00x86_92_);
lean_ctor_set_uint64(v___x_100_, 16, v_00x89_95_);
lean_ctor_set_uint64(v___x_100_, 24, v_00x92_98_);
return v___x_100_;
}
}
}
}
LEAN_EXPORT lean_object* l_RoundTripC_feAdd__c__p2___boxed(lean_object* v_a_103_, lean_object* v_b_104_){
_start:
{
lean_object* v_res_105_; 
v_res_105_ = l_RoundTripC_feAdd__c__p2(v_a_103_, v_b_104_);
lean_dec_ref(v_a_103_);
return v_res_105_;
}
}
LEAN_EXPORT lean_object* l_RoundTripC_feSub__c__p2(lean_object* v_a_106_, lean_object* v_b_107_){
_start:
{
uint64_t v_a0_108_; uint64_t v_a1_109_; uint64_t v_a2_110_; uint64_t v_a3_111_; uint64_t v_a0_112_; uint64_t v_a1_113_; uint64_t v_a2_114_; uint64_t v_a3_115_; lean_object* v___x_117_; uint8_t v_isShared_118_; uint8_t v_isSharedCheck_174_; 
v_a0_108_ = lean_ctor_get_uint64(v_a_106_, 0);
v_a1_109_ = lean_ctor_get_uint64(v_a_106_, 8);
v_a2_110_ = lean_ctor_get_uint64(v_a_106_, 16);
v_a3_111_ = lean_ctor_get_uint64(v_a_106_, 24);
v_a0_112_ = lean_ctor_get_uint64(v_b_107_, 0);
v_a1_113_ = lean_ctor_get_uint64(v_b_107_, 8);
v_a2_114_ = lean_ctor_get_uint64(v_b_107_, 16);
v_a3_115_ = lean_ctor_get_uint64(v_b_107_, 24);
v_isSharedCheck_174_ = !lean_is_exclusive(v_b_107_);
if (v_isSharedCheck_174_ == 0)
{
v___x_117_ = v_b_107_;
v_isShared_118_ = v_isSharedCheck_174_;
goto v_resetjp_116_;
}
else
{
lean_dec(v_b_107_);
v___x_117_ = lean_box(0);
v_isShared_118_ = v_isSharedCheck_174_;
goto v_resetjp_116_;
}
v_resetjp_116_:
{
uint64_t v_x8_119_; uint64_t v_x9_120_; uint64_t v_00x10_121_; uint64_t v_00x11_122_; uint64_t v_00x12_123_; uint64_t v_00x13_124_; uint64_t v_00x14_125_; uint64_t v_00x15_126_; uint64_t v_00x16_127_; uint64_t v_00x17_128_; uint64_t v_00x18_129_; uint64_t v_00x19_130_; uint64_t v_00x20_131_; uint64_t v_00x21_132_; uint64_t v_00x22_133_; uint64_t v_00x23_134_; uint64_t v_00x24_135_; uint64_t v_00x25_136_; uint64_t v_00x26_137_; uint64_t v_00x27_138_; uint64_t v_00x28_139_; uint64_t v_00x29_140_; uint64_t v_00x30_141_; uint64_t v_00x31_142_; uint64_t v_00x32_143_; uint64_t v_00x33_144_; uint64_t v_00x34_145_; uint64_t v_00x35_146_; uint64_t v_00x36_147_; uint64_t v_00x37_148_; uint64_t v_00x38_149_; uint64_t v_00x39_150_; uint64_t v_00x40_151_; uint64_t v_00x41_152_; uint64_t v_00x42_153_; uint64_t v_00x43_154_; uint64_t v_00x44_155_; uint64_t v_00x45_156_; uint64_t v_00x46_157_; uint64_t v_00x47_158_; uint64_t v_00x48_159_; uint64_t v_00x49_160_; uint64_t v_00x50_161_; uint64_t v_00x51_162_; uint64_t v_00x52_163_; uint64_t v_00x53_164_; uint64_t v_00x54_165_; uint64_t v_00x55_166_; uint64_t v_00x56_167_; uint64_t v_00x57_168_; uint64_t v_00x58_169_; uint64_t v_00x59_170_; lean_object* v___x_172_; 
v_x8_119_ = lean_uint64_sub(v_a0_108_, v_a0_112_);
v_x9_120_ = lean_uint64_complement(v_a0_108_);
v_00x10_121_ = lean_uint64_land(v_x9_120_, v_a0_112_);
v_00x11_122_ = lean_uint64_lor(v_x9_120_, v_a0_112_);
v_00x12_123_ = lean_uint64_land(v_00x11_122_, v_x8_119_);
v_00x13_124_ = lean_uint64_lor(v_00x10_121_, v_00x12_123_);
v_00x14_125_ = 63ULL;
v_00x15_126_ = lean_uint64_shift_right(v_00x13_124_, v_00x14_125_);
v_00x16_127_ = lean_uint64_sub(v_a1_109_, v_a1_113_);
v_00x17_128_ = lean_uint64_sub(v_00x16_127_, v_00x15_126_);
v_00x18_129_ = lean_uint64_complement(v_a1_109_);
v_00x19_130_ = lean_uint64_land(v_00x18_129_, v_a1_113_);
v_00x20_131_ = lean_uint64_lor(v_00x18_129_, v_a1_113_);
v_00x21_132_ = lean_uint64_land(v_00x20_131_, v_00x17_128_);
v_00x22_133_ = lean_uint64_lor(v_00x19_130_, v_00x21_132_);
v_00x23_134_ = lean_uint64_shift_right(v_00x22_133_, v_00x14_125_);
v_00x24_135_ = lean_uint64_sub(v_a2_110_, v_a2_114_);
v_00x25_136_ = lean_uint64_sub(v_00x24_135_, v_00x23_134_);
v_00x26_137_ = lean_uint64_complement(v_a2_110_);
v_00x27_138_ = lean_uint64_land(v_00x26_137_, v_a2_114_);
v_00x28_139_ = lean_uint64_lor(v_00x26_137_, v_a2_114_);
v_00x29_140_ = lean_uint64_land(v_00x28_139_, v_00x25_136_);
v_00x30_141_ = lean_uint64_lor(v_00x27_138_, v_00x29_140_);
v_00x31_142_ = lean_uint64_shift_right(v_00x30_141_, v_00x14_125_);
v_00x32_143_ = lean_uint64_sub(v_a3_111_, v_a3_115_);
v_00x33_144_ = lean_uint64_sub(v_00x32_143_, v_00x31_142_);
v_00x34_145_ = lean_uint64_complement(v_a3_111_);
v_00x35_146_ = lean_uint64_land(v_00x34_145_, v_a3_115_);
v_00x36_147_ = lean_uint64_lor(v_00x34_145_, v_a3_115_);
v_00x37_148_ = lean_uint64_land(v_00x36_147_, v_00x33_144_);
v_00x38_149_ = lean_uint64_lor(v_00x35_146_, v_00x37_148_);
v_00x39_150_ = lean_uint64_shift_right(v_00x38_149_, v_00x14_125_);
v_00x40_151_ = 4294968273ULL;
v_00x41_152_ = 0ULL;
v_00x42_153_ = lean_uint64_sub(v_00x41_152_, v_00x39_150_);
v_00x43_154_ = lean_uint64_land(v_00x40_151_, v_00x42_153_);
v_00x44_155_ = lean_uint64_sub(v_x8_119_, v_00x43_154_);
v_00x45_156_ = lean_uint64_complement(v_x8_119_);
v_00x46_157_ = lean_uint64_land(v_00x45_156_, v_00x43_154_);
v_00x47_158_ = lean_uint64_lor(v_00x45_156_, v_00x43_154_);
v_00x48_159_ = lean_uint64_land(v_00x47_158_, v_00x44_155_);
v_00x49_160_ = lean_uint64_lor(v_00x46_157_, v_00x48_159_);
v_00x50_161_ = lean_uint64_shift_right(v_00x49_160_, v_00x14_125_);
v_00x51_162_ = lean_uint64_sub(v_00x17_128_, v_00x50_161_);
v_00x52_163_ = lean_uint64_complement(v_00x17_128_);
v_00x53_164_ = lean_uint64_land(v_00x52_163_, v_00x51_162_);
v_00x54_165_ = lean_uint64_shift_right(v_00x53_164_, v_00x14_125_);
v_00x55_166_ = lean_uint64_sub(v_00x25_136_, v_00x54_165_);
v_00x56_167_ = lean_uint64_complement(v_00x25_136_);
v_00x57_168_ = lean_uint64_land(v_00x56_167_, v_00x55_166_);
v_00x58_169_ = lean_uint64_shift_right(v_00x57_168_, v_00x14_125_);
v_00x59_170_ = lean_uint64_sub(v_00x33_144_, v_00x58_169_);
if (v_isShared_118_ == 0)
{
v___x_172_ = v___x_117_;
goto v_reusejp_171_;
}
else
{
lean_object* v_reuseFailAlloc_173_; 
v_reuseFailAlloc_173_ = lean_alloc_ctor(0, 0, 32);
v___x_172_ = v_reuseFailAlloc_173_;
goto v_reusejp_171_;
}
v_reusejp_171_:
{
lean_ctor_set_uint64(v___x_172_, 0, v_00x44_155_);
lean_ctor_set_uint64(v___x_172_, 8, v_00x51_162_);
lean_ctor_set_uint64(v___x_172_, 16, v_00x55_166_);
lean_ctor_set_uint64(v___x_172_, 24, v_00x59_170_);
return v___x_172_;
}
}
}
}
LEAN_EXPORT lean_object* l_RoundTripC_feSub__c__p2___boxed(lean_object* v_a_175_, lean_object* v_b_176_){
_start:
{
lean_object* v_res_177_; 
v_res_177_ = l_RoundTripC_feSub__c__p2(v_a_175_, v_b_176_);
lean_dec_ref(v_a_175_);
return v_res_177_;
}
}
LEAN_EXPORT lean_object* l_RoundTripC_feChoose__c__p2(uint64_t v_m_178_, lean_object* v_a_179_, lean_object* v_b_180_){
_start:
{
uint64_t v_a0_181_; uint64_t v_a1_182_; uint64_t v_a2_183_; uint64_t v_a3_184_; uint64_t v_a0_185_; uint64_t v_a1_186_; uint64_t v_a2_187_; uint64_t v_a3_188_; lean_object* v___x_190_; uint8_t v_isShared_191_; uint8_t v_isSharedCheck_208_; 
v_a0_181_ = lean_ctor_get_uint64(v_a_179_, 0);
v_a1_182_ = lean_ctor_get_uint64(v_a_179_, 8);
v_a2_183_ = lean_ctor_get_uint64(v_a_179_, 16);
v_a3_184_ = lean_ctor_get_uint64(v_a_179_, 24);
v_a0_185_ = lean_ctor_get_uint64(v_b_180_, 0);
v_a1_186_ = lean_ctor_get_uint64(v_b_180_, 8);
v_a2_187_ = lean_ctor_get_uint64(v_b_180_, 16);
v_a3_188_ = lean_ctor_get_uint64(v_b_180_, 24);
v_isSharedCheck_208_ = !lean_is_exclusive(v_b_180_);
if (v_isSharedCheck_208_ == 0)
{
v___x_190_ = v_b_180_;
v_isShared_191_ = v_isSharedCheck_208_;
goto v_resetjp_189_;
}
else
{
lean_dec(v_b_180_);
v___x_190_ = lean_box(0);
v_isShared_191_ = v_isSharedCheck_208_;
goto v_resetjp_189_;
}
v_resetjp_189_:
{
uint64_t v_x8_192_; uint64_t v_x9_193_; uint64_t v_00x10_194_; uint64_t v_00x11_195_; uint64_t v_00x12_196_; uint64_t v_00x13_197_; uint64_t v_00x14_198_; uint64_t v_00x15_199_; uint64_t v_00x16_200_; uint64_t v_00x17_201_; uint64_t v_00x18_202_; uint64_t v_00x19_203_; uint64_t v_00x20_204_; lean_object* v___x_206_; 
v_x8_192_ = lean_uint64_land(v_a0_181_, v_m_178_);
v_x9_193_ = lean_uint64_complement(v_m_178_);
v_00x10_194_ = lean_uint64_land(v_a0_185_, v_x9_193_);
v_00x11_195_ = lean_uint64_lor(v_x8_192_, v_00x10_194_);
v_00x12_196_ = lean_uint64_land(v_a1_182_, v_m_178_);
v_00x13_197_ = lean_uint64_land(v_a1_186_, v_x9_193_);
v_00x14_198_ = lean_uint64_lor(v_00x12_196_, v_00x13_197_);
v_00x15_199_ = lean_uint64_land(v_a2_183_, v_m_178_);
v_00x16_200_ = lean_uint64_land(v_a2_187_, v_x9_193_);
v_00x17_201_ = lean_uint64_lor(v_00x15_199_, v_00x16_200_);
v_00x18_202_ = lean_uint64_land(v_a3_184_, v_m_178_);
v_00x19_203_ = lean_uint64_land(v_a3_188_, v_x9_193_);
v_00x20_204_ = lean_uint64_lor(v_00x18_202_, v_00x19_203_);
if (v_isShared_191_ == 0)
{
v___x_206_ = v___x_190_;
goto v_reusejp_205_;
}
else
{
lean_object* v_reuseFailAlloc_207_; 
v_reuseFailAlloc_207_ = lean_alloc_ctor(0, 0, 32);
v___x_206_ = v_reuseFailAlloc_207_;
goto v_reusejp_205_;
}
v_reusejp_205_:
{
lean_ctor_set_uint64(v___x_206_, 0, v_00x11_195_);
lean_ctor_set_uint64(v___x_206_, 8, v_00x14_198_);
lean_ctor_set_uint64(v___x_206_, 16, v_00x17_201_);
lean_ctor_set_uint64(v___x_206_, 24, v_00x20_204_);
return v___x_206_;
}
}
}
}
LEAN_EXPORT lean_object* l_RoundTripC_feChoose__c__p2___boxed(lean_object* v_m_209_, lean_object* v_a_210_, lean_object* v_b_211_){
_start:
{
uint64_t v_m_boxed_212_; lean_object* v_res_213_; 
v_m_boxed_212_ = lean_unbox_uint64(v_m_209_);
lean_dec_ref(v_m_209_);
v_res_213_ = l_RoundTripC_feChoose__c__p2(v_m_boxed_212_, v_a_210_, v_b_211_);
lean_dec_ref(v_a_210_);
return v_res_213_;
}
}
LEAN_EXPORT uint8_t l_RoundTripC_feSame__c__p2(lean_object* v_a_214_, lean_object* v_b_215_){
_start:
{
uint64_t v_a0_216_; uint64_t v_a1_217_; uint64_t v_a2_218_; uint64_t v_a3_219_; uint64_t v_a0_220_; uint64_t v_a1_221_; uint64_t v_a2_222_; uint64_t v_a3_223_; uint8_t v_x8_224_; 
v_a0_216_ = lean_ctor_get_uint64(v_a_214_, 0);
v_a1_217_ = lean_ctor_get_uint64(v_a_214_, 8);
v_a2_218_ = lean_ctor_get_uint64(v_a_214_, 16);
v_a3_219_ = lean_ctor_get_uint64(v_a_214_, 24);
v_a0_220_ = lean_ctor_get_uint64(v_b_215_, 0);
v_a1_221_ = lean_ctor_get_uint64(v_b_215_, 8);
v_a2_222_ = lean_ctor_get_uint64(v_b_215_, 16);
v_a3_223_ = lean_ctor_get_uint64(v_b_215_, 24);
v_x8_224_ = lean_uint64_dec_eq(v_a0_216_, v_a0_220_);
if (v_x8_224_ == 0)
{
return v_x8_224_;
}
else
{
uint8_t v_x9_225_; 
v_x9_225_ = lean_uint64_dec_eq(v_a1_217_, v_a1_221_);
if (v_x9_225_ == 0)
{
return v_x9_225_;
}
else
{
uint8_t v_00x10_226_; 
v_00x10_226_ = lean_uint64_dec_eq(v_a2_218_, v_a2_222_);
if (v_00x10_226_ == 0)
{
return v_00x10_226_;
}
else
{
uint8_t v_00x11_227_; 
v_00x11_227_ = lean_uint64_dec_eq(v_a3_219_, v_a3_223_);
return v_00x11_227_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_RoundTripC_feSame__c__p2___boxed(lean_object* v_a_228_, lean_object* v_b_229_){
_start:
{
uint8_t v_res_230_; lean_object* v_r_231_; 
v_res_230_ = l_RoundTripC_feSame__c__p2(v_a_228_, v_b_229_);
lean_dec_ref(v_b_229_);
lean_dec_ref(v_a_228_);
v_r_231_ = lean_box(v_res_230_);
return v_r_231_;
}
}
LEAN_EXPORT lean_object* l_RoundTripC_feMul__c__p2(lean_object* v_a_232_, lean_object* v_b_233_){
_start:
{
uint64_t v_a0_234_; uint64_t v_a1_235_; uint64_t v_a2_236_; uint64_t v_a3_237_; uint64_t v_a0_238_; uint64_t v_a1_239_; uint64_t v_a2_240_; uint64_t v_a3_241_; lean_object* v___x_243_; uint8_t v_isShared_244_; uint8_t v_isSharedCheck_996_; 
v_a0_234_ = lean_ctor_get_uint64(v_a_232_, 0);
v_a1_235_ = lean_ctor_get_uint64(v_a_232_, 8);
v_a2_236_ = lean_ctor_get_uint64(v_a_232_, 16);
v_a3_237_ = lean_ctor_get_uint64(v_a_232_, 24);
v_a0_238_ = lean_ctor_get_uint64(v_b_233_, 0);
v_a1_239_ = lean_ctor_get_uint64(v_b_233_, 8);
v_a2_240_ = lean_ctor_get_uint64(v_b_233_, 16);
v_a3_241_ = lean_ctor_get_uint64(v_b_233_, 24);
v_isSharedCheck_996_ = !lean_is_exclusive(v_b_233_);
if (v_isSharedCheck_996_ == 0)
{
v___x_243_ = v_b_233_;
v_isShared_244_ = v_isSharedCheck_996_;
goto v_resetjp_242_;
}
else
{
lean_dec(v_b_233_);
v___x_243_ = lean_box(0);
v_isShared_244_ = v_isSharedCheck_996_;
goto v_resetjp_242_;
}
v_resetjp_242_:
{
uint64_t v_x8_245_; uint64_t v_x9_246_; uint64_t v_00x10_247_; uint64_t v_00x11_248_; uint64_t v_00x12_249_; uint64_t v_00x13_250_; uint64_t v_00x14_251_; uint64_t v_00x15_252_; uint64_t v_00x16_253_; uint64_t v_00x17_254_; uint64_t v_00x18_255_; uint64_t v_00x19_256_; uint64_t v_00x20_257_; uint64_t v_00x21_258_; uint64_t v_00x22_259_; uint64_t v_00x23_260_; uint64_t v_00x24_261_; uint64_t v_00x25_262_; uint64_t v_00x26_263_; uint64_t v_00x27_264_; uint64_t v_00x28_265_; uint64_t v_00x29_266_; uint64_t v_00x30_267_; uint64_t v_00x31_268_; uint64_t v_00x32_269_; uint64_t v_00x33_270_; uint64_t v_00x34_271_; uint64_t v_00x35_272_; uint64_t v_00x36_273_; uint64_t v_00x37_274_; uint64_t v_00x38_275_; uint64_t v_00x39_276_; uint64_t v_00x40_277_; uint64_t v_00x41_278_; uint64_t v_00x42_279_; uint64_t v_00x43_280_; uint64_t v_00x44_281_; uint64_t v_00x45_282_; uint64_t v_00x46_283_; uint64_t v_00x47_284_; uint64_t v_00x48_285_; uint64_t v_00x49_286_; uint64_t v_00x50_287_; uint64_t v_00x51_288_; uint64_t v_00x52_289_; uint64_t v_00x53_290_; uint64_t v_00x54_291_; uint64_t v_00x55_292_; uint64_t v_00x56_293_; uint64_t v_00x57_294_; uint64_t v_00x58_295_; uint64_t v_00x59_296_; uint64_t v_00x60_297_; uint64_t v_00x61_298_; uint64_t v_00x62_299_; uint64_t v_00x63_300_; uint64_t v_00x64_301_; uint64_t v_00x65_302_; uint64_t v_00x66_303_; uint64_t v_00x67_304_; uint64_t v_00x68_305_; uint64_t v_00x69_306_; uint64_t v_00x70_307_; uint64_t v_00x71_308_; uint64_t v_00x72_309_; uint64_t v_00x73_310_; uint64_t v_00x74_311_; uint64_t v_00x75_312_; uint64_t v_00x76_313_; uint64_t v_00x77_314_; uint64_t v_00x78_315_; uint64_t v_00x79_316_; uint64_t v_00x80_317_; uint64_t v_00x81_318_; uint64_t v_00x82_319_; uint64_t v_00x83_320_; uint64_t v_00x84_321_; uint64_t v_00x85_322_; uint64_t v_00x86_323_; uint64_t v_00x87_324_; uint64_t v_00x88_325_; uint64_t v_00x89_326_; uint64_t v_00x90_327_; uint64_t v_00x91_328_; uint64_t v_00x92_329_; uint64_t v_00x93_330_; uint64_t v_00x94_331_; uint64_t v_00x95_332_; uint64_t v_00x96_333_; uint64_t v_00x97_334_; uint64_t v_00x98_335_; uint64_t v_00x99_336_; uint64_t v_00x100_337_; uint64_t v_00x101_338_; uint64_t v_00x102_339_; uint64_t v_00x103_340_; uint64_t v_00x104_341_; uint64_t v_00x105_342_; uint64_t v_00x106_343_; uint64_t v_00x107_344_; uint64_t v_00x108_345_; uint64_t v_00x109_346_; uint64_t v_00x110_347_; uint64_t v_00x111_348_; uint64_t v_00x112_349_; uint64_t v_00x113_350_; uint64_t v_00x114_351_; uint64_t v_00x115_352_; uint64_t v_00x116_353_; uint64_t v_00x117_354_; uint64_t v_00x118_355_; uint64_t v_00x119_356_; uint64_t v_00x120_357_; uint64_t v_00x121_358_; uint64_t v_00x122_359_; uint64_t v_00x123_360_; uint64_t v_00x124_361_; uint64_t v_00x125_362_; uint64_t v_00x126_363_; uint64_t v_00x127_364_; uint64_t v_00x128_365_; uint64_t v_00x129_366_; uint64_t v_00x130_367_; uint64_t v_00x131_368_; uint64_t v_00x132_369_; uint64_t v_00x133_370_; uint64_t v_00x134_371_; uint64_t v_00x135_372_; uint64_t v_00x136_373_; uint64_t v_00x137_374_; uint64_t v_00x138_375_; uint64_t v_00x139_376_; uint64_t v_00x140_377_; uint64_t v_00x141_378_; uint64_t v_00x142_379_; uint64_t v_00x143_380_; uint64_t v_00x144_381_; uint64_t v_00x145_382_; uint64_t v_00x146_383_; uint64_t v_00x147_384_; uint64_t v_00x148_385_; uint64_t v_00x149_386_; uint64_t v_00x150_387_; uint64_t v_00x151_388_; uint64_t v_00x152_389_; uint64_t v_00x153_390_; uint64_t v_00x154_391_; uint64_t v_00x155_392_; uint64_t v_00x156_393_; uint64_t v_00x157_394_; uint64_t v_00x158_395_; uint64_t v_00x159_396_; uint64_t v_00x160_397_; uint64_t v_00x161_398_; uint64_t v_00x162_399_; uint64_t v_00x163_400_; uint64_t v_00x164_401_; uint64_t v_00x165_402_; uint64_t v_00x166_403_; uint64_t v_00x167_404_; uint64_t v_00x168_405_; uint64_t v_00x169_406_; uint64_t v_00x170_407_; uint64_t v_00x171_408_; uint64_t v_00x172_409_; uint64_t v_00x173_410_; uint64_t v_00x174_411_; uint64_t v_00x175_412_; uint64_t v_00x176_413_; uint64_t v_00x177_414_; uint64_t v_00x178_415_; uint64_t v_00x179_416_; uint64_t v_00x180_417_; uint64_t v_00x181_418_; uint64_t v_00x182_419_; uint64_t v_00x183_420_; uint64_t v_00x184_421_; uint64_t v_00x185_422_; uint64_t v_00x186_423_; uint64_t v_00x187_424_; uint64_t v_00x188_425_; uint64_t v_00x189_426_; uint64_t v_00x190_427_; uint64_t v_00x191_428_; uint64_t v_00x192_429_; uint64_t v_00x193_430_; uint64_t v_00x194_431_; uint64_t v_00x195_432_; uint64_t v_00x196_433_; uint64_t v_00x197_434_; uint64_t v_00x198_435_; uint64_t v_00x199_436_; uint64_t v_00x200_437_; uint64_t v_00x201_438_; uint64_t v_00x202_439_; uint64_t v_00x203_440_; uint64_t v_00x204_441_; uint64_t v_00x205_442_; uint64_t v_00x206_443_; uint64_t v_00x207_444_; uint64_t v_00x208_445_; uint64_t v_00x209_446_; uint64_t v_00x210_447_; uint64_t v_00x211_448_; uint64_t v_00x212_449_; uint64_t v_00x213_450_; uint64_t v_00x214_451_; uint64_t v_00x215_452_; uint64_t v_00x216_453_; uint64_t v_00x217_454_; uint64_t v_00x218_455_; uint64_t v_00x219_456_; uint64_t v_00x220_457_; uint64_t v_00x221_458_; uint64_t v_00x222_459_; uint64_t v_00x223_460_; uint64_t v_00x224_461_; uint64_t v_00x225_462_; uint64_t v_00x226_463_; uint64_t v_00x227_464_; uint64_t v_00x228_465_; uint64_t v_00x229_466_; uint64_t v_00x230_467_; uint64_t v_00x231_468_; uint64_t v_00x232_469_; uint64_t v_00x233_470_; uint64_t v_00x234_471_; uint64_t v_00x235_472_; uint64_t v_00x236_473_; uint64_t v_00x237_474_; uint64_t v_00x238_475_; uint64_t v_00x239_476_; uint64_t v_00x240_477_; uint64_t v_00x241_478_; uint64_t v_00x242_479_; uint64_t v_00x243_480_; uint64_t v_00x244_481_; uint64_t v_00x245_482_; uint64_t v_00x246_483_; uint64_t v_00x247_484_; uint64_t v_00x248_485_; uint64_t v_00x249_486_; uint64_t v_00x250_487_; uint64_t v_00x251_488_; uint64_t v_00x252_489_; uint64_t v_00x253_490_; uint64_t v_00x254_491_; uint64_t v_00x255_492_; uint64_t v_00x256_493_; uint64_t v_00x257_494_; uint64_t v_00x258_495_; uint64_t v_00x259_496_; uint64_t v_00x260_497_; uint64_t v_00x261_498_; uint64_t v_00x262_499_; uint64_t v_00x263_500_; uint64_t v_00x264_501_; uint64_t v_00x265_502_; uint64_t v_00x266_503_; uint64_t v_00x267_504_; uint64_t v_00x268_505_; uint64_t v_00x269_506_; uint64_t v_00x270_507_; uint64_t v_00x271_508_; uint64_t v_00x272_509_; uint64_t v_00x273_510_; uint64_t v_00x274_511_; uint64_t v_00x275_512_; uint64_t v_00x276_513_; uint64_t v_00x277_514_; uint64_t v_00x278_515_; uint64_t v_00x279_516_; uint64_t v_00x280_517_; uint64_t v_00x281_518_; uint64_t v_00x282_519_; uint64_t v_00x283_520_; uint64_t v_00x284_521_; uint64_t v_00x285_522_; uint64_t v_00x286_523_; uint64_t v_00x287_524_; uint64_t v_00x288_525_; uint64_t v_00x289_526_; uint64_t v_00x290_527_; uint64_t v_00x291_528_; uint64_t v_00x292_529_; uint64_t v_00x293_530_; uint64_t v_00x294_531_; uint64_t v_00x295_532_; uint64_t v_00x296_533_; uint64_t v_00x297_534_; uint64_t v_00x298_535_; uint64_t v_00x299_536_; uint64_t v_00x300_537_; uint64_t v_00x301_538_; uint64_t v_00x302_539_; uint64_t v_00x303_540_; uint64_t v_00x304_541_; uint64_t v_00x305_542_; uint64_t v_00x306_543_; uint64_t v_00x307_544_; uint64_t v_00x308_545_; uint64_t v_00x309_546_; uint64_t v_00x310_547_; uint64_t v_00x311_548_; uint64_t v_00x312_549_; uint64_t v_00x313_550_; uint64_t v_00x314_551_; uint64_t v_00x315_552_; uint64_t v_00x316_553_; uint64_t v_00x317_554_; uint64_t v_00x318_555_; uint64_t v_00x319_556_; uint64_t v_00x320_557_; uint64_t v_00x321_558_; uint64_t v_00x322_559_; uint64_t v_00x323_560_; uint64_t v_00x324_561_; uint64_t v_00x325_562_; uint64_t v_00x326_563_; uint64_t v_00x327_564_; uint64_t v_00x328_565_; uint64_t v_00x329_566_; uint64_t v_00x330_567_; uint64_t v_00x331_568_; uint64_t v_00x332_569_; uint64_t v_00x333_570_; uint64_t v_00x334_571_; uint64_t v_00x335_572_; uint64_t v_00x336_573_; uint64_t v_00x337_574_; uint64_t v_00x338_575_; uint64_t v_00x339_576_; uint64_t v_00x340_577_; uint64_t v_00x341_578_; uint64_t v_00x342_579_; uint64_t v_00x343_580_; uint64_t v_00x344_581_; uint64_t v_00x345_582_; uint64_t v_00x346_583_; uint64_t v_00x347_584_; uint64_t v_00x348_585_; uint64_t v_00x349_586_; uint64_t v_00x350_587_; uint64_t v_00x351_588_; uint64_t v_00x352_589_; uint64_t v_00x353_590_; uint64_t v_00x354_591_; uint64_t v_00x355_592_; uint64_t v_00x356_593_; uint64_t v_00x357_594_; uint64_t v_00x358_595_; uint64_t v_00x359_596_; uint64_t v_00x360_597_; uint64_t v_00x361_598_; uint64_t v_00x362_599_; uint64_t v_00x363_600_; uint64_t v_00x364_601_; uint64_t v_00x365_602_; uint64_t v_00x366_603_; uint64_t v_00x367_604_; uint64_t v_00x368_605_; uint64_t v_00x369_606_; uint64_t v_00x370_607_; uint64_t v_00x371_608_; uint64_t v_00x372_609_; uint64_t v_00x373_610_; uint64_t v_00x374_611_; uint64_t v_00x375_612_; uint64_t v_00x376_613_; uint64_t v_00x377_614_; uint64_t v_00x378_615_; uint64_t v_00x379_616_; uint64_t v_00x380_617_; uint64_t v_00x381_618_; uint64_t v_00x382_619_; uint64_t v_00x383_620_; uint64_t v_00x384_621_; uint64_t v_00x385_622_; uint64_t v_00x386_623_; uint64_t v_00x387_624_; uint64_t v_00x388_625_; uint64_t v_00x389_626_; uint64_t v_00x390_627_; uint64_t v_00x391_628_; uint64_t v_00x392_629_; uint64_t v_00x393_630_; uint64_t v_00x394_631_; uint64_t v_00x395_632_; uint64_t v_00x396_633_; uint64_t v_00x397_634_; uint64_t v_00x398_635_; uint64_t v_00x399_636_; uint64_t v_00x400_637_; uint64_t v_00x401_638_; uint64_t v_00x402_639_; uint64_t v_00x403_640_; uint64_t v_00x404_641_; uint64_t v_00x405_642_; uint64_t v_00x406_643_; uint64_t v_00x407_644_; uint64_t v_00x408_645_; uint64_t v_00x409_646_; uint64_t v_00x410_647_; uint64_t v_00x411_648_; uint64_t v_00x412_649_; uint64_t v_00x413_650_; uint64_t v_00x414_651_; uint64_t v_00x415_652_; uint64_t v_00x416_653_; uint64_t v_00x417_654_; uint64_t v_00x418_655_; uint64_t v_00x419_656_; uint64_t v_00x420_657_; uint64_t v_00x421_658_; uint64_t v_00x422_659_; uint64_t v_00x423_660_; uint64_t v_00x424_661_; uint64_t v_00x425_662_; uint64_t v_00x426_663_; uint64_t v_00x427_664_; uint64_t v_00x428_665_; uint64_t v_00x429_666_; uint64_t v_00x430_667_; uint64_t v_00x431_668_; uint64_t v_00x432_669_; uint64_t v_00x433_670_; uint64_t v_00x434_671_; uint64_t v_00x435_672_; uint64_t v_00x436_673_; uint64_t v_00x437_674_; uint64_t v_00x438_675_; uint64_t v_00x439_676_; uint64_t v_00x440_677_; uint64_t v_00x441_678_; uint64_t v_00x442_679_; uint64_t v_00x443_680_; uint64_t v_00x444_681_; uint64_t v_00x445_682_; uint64_t v_00x446_683_; uint64_t v_00x447_684_; uint64_t v_00x448_685_; uint64_t v_00x449_686_; uint64_t v_00x450_687_; uint64_t v_00x451_688_; uint64_t v_00x452_689_; uint64_t v_00x453_690_; uint64_t v_00x454_691_; uint64_t v_00x455_692_; uint64_t v_00x456_693_; uint64_t v_00x457_694_; uint64_t v_00x458_695_; uint64_t v_00x459_696_; uint64_t v_00x460_697_; uint64_t v_00x461_698_; uint64_t v_00x462_699_; uint64_t v_00x463_700_; uint64_t v_00x464_701_; uint64_t v_00x465_702_; uint64_t v_00x466_703_; uint64_t v_00x467_704_; uint64_t v_00x468_705_; uint64_t v_00x469_706_; uint64_t v_00x470_707_; uint64_t v_00x471_708_; uint64_t v_00x472_709_; uint64_t v_00x473_710_; uint64_t v_00x474_711_; uint64_t v_00x475_712_; uint64_t v_00x476_713_; uint64_t v_00x477_714_; uint64_t v_00x478_715_; uint64_t v_00x479_716_; uint64_t v_00x480_717_; uint64_t v_00x481_718_; uint64_t v_00x482_719_; uint64_t v_00x483_720_; uint64_t v_00x484_721_; uint64_t v_00x485_722_; uint64_t v_00x486_723_; uint64_t v_00x487_724_; uint64_t v_00x488_725_; uint64_t v_00x489_726_; uint64_t v_00x490_727_; uint64_t v_00x491_728_; uint64_t v_00x492_729_; uint64_t v_00x493_730_; uint64_t v_00x494_731_; uint64_t v_00x495_732_; uint64_t v_00x496_733_; uint64_t v_00x497_734_; uint64_t v_00x498_735_; uint64_t v_00x499_736_; uint64_t v_00x500_737_; uint64_t v_00x501_738_; uint64_t v_00x502_739_; uint64_t v_00x503_740_; uint64_t v_00x504_741_; uint64_t v_00x505_742_; uint64_t v_00x506_743_; uint64_t v_00x507_744_; uint64_t v_00x508_745_; uint64_t v_00x509_746_; uint64_t v_00x510_747_; uint64_t v_00x511_748_; uint64_t v_00x512_749_; uint64_t v_00x513_750_; uint64_t v_00x514_751_; uint64_t v_00x515_752_; uint64_t v_00x516_753_; uint64_t v_00x517_754_; uint64_t v_00x518_755_; uint64_t v_00x519_756_; uint64_t v_00x520_757_; uint64_t v_00x521_758_; uint64_t v_00x522_759_; uint64_t v_00x523_760_; uint64_t v_00x524_761_; uint64_t v_00x525_762_; uint64_t v_00x526_763_; uint64_t v_00x527_764_; uint64_t v_00x528_765_; uint64_t v_00x529_766_; uint64_t v_00x530_767_; uint64_t v_00x531_768_; uint64_t v_00x532_769_; uint64_t v_00x533_770_; uint64_t v_00x534_771_; uint64_t v_00x535_772_; uint64_t v_00x536_773_; uint64_t v_00x537_774_; uint64_t v_00x538_775_; uint64_t v_00x539_776_; uint64_t v_00x540_777_; uint64_t v_00x541_778_; uint64_t v_00x542_779_; uint64_t v_00x543_780_; uint64_t v_00x544_781_; uint64_t v_00x545_782_; uint64_t v_00x546_783_; uint64_t v_00x547_784_; uint64_t v_00x548_785_; uint64_t v_00x549_786_; uint64_t v_00x550_787_; uint64_t v_00x551_788_; uint64_t v_00x552_789_; uint64_t v_00x553_790_; uint64_t v_00x554_791_; uint64_t v_00x555_792_; uint64_t v_00x556_793_; uint64_t v_00x557_794_; uint64_t v_00x558_795_; uint64_t v_00x559_796_; uint64_t v_00x560_797_; uint64_t v_00x561_798_; uint64_t v_00x562_799_; uint64_t v_00x563_800_; uint64_t v_00x564_801_; uint64_t v_00x565_802_; uint64_t v_00x566_803_; uint64_t v_00x567_804_; uint64_t v_00x568_805_; uint64_t v_00x569_806_; uint64_t v_00x570_807_; uint64_t v_00x571_808_; uint64_t v_00x572_809_; uint64_t v_00x573_810_; uint64_t v_00x574_811_; uint64_t v_00x575_812_; uint64_t v_00x576_813_; uint64_t v_00x577_814_; uint64_t v_00x578_815_; uint64_t v_00x579_816_; uint64_t v_00x580_817_; uint64_t v_00x581_818_; uint64_t v_00x582_819_; uint64_t v_00x583_820_; uint64_t v_00x584_821_; uint64_t v_00x585_822_; uint64_t v_00x586_823_; uint64_t v_00x587_824_; uint64_t v_00x588_825_; uint64_t v_00x589_826_; uint64_t v_00x590_827_; uint64_t v_00x591_828_; uint64_t v_00x592_829_; uint64_t v_00x593_830_; uint64_t v_00x594_831_; uint64_t v_00x595_832_; uint64_t v_00x596_833_; uint64_t v_00x597_834_; uint64_t v_00x598_835_; uint64_t v_00x599_836_; uint64_t v_00x600_837_; uint64_t v_00x601_838_; uint64_t v_00x602_839_; uint64_t v_00x603_840_; uint64_t v_00x604_841_; uint64_t v_00x605_842_; uint64_t v_00x606_843_; uint64_t v_00x607_844_; uint64_t v_00x608_845_; uint64_t v_00x609_846_; uint64_t v_00x610_847_; uint64_t v_00x611_848_; uint64_t v_00x612_849_; uint64_t v_00x613_850_; uint64_t v_00x614_851_; uint64_t v_00x615_852_; uint64_t v_00x616_853_; uint64_t v_00x617_854_; uint64_t v_00x618_855_; uint64_t v_00x619_856_; uint64_t v_00x620_857_; uint64_t v_00x621_858_; uint64_t v_00x622_859_; uint64_t v_00x623_860_; uint64_t v_00x624_861_; uint64_t v_00x625_862_; uint64_t v_00x626_863_; uint64_t v_00x627_864_; uint64_t v_00x628_865_; uint64_t v_00x629_866_; uint64_t v_00x630_867_; uint64_t v_00x631_868_; uint64_t v_00x632_869_; uint64_t v_00x633_870_; uint64_t v_00x634_871_; uint64_t v_00x635_872_; uint64_t v_00x636_873_; uint64_t v_00x637_874_; uint64_t v_00x638_875_; uint64_t v_00x639_876_; uint64_t v_00x640_877_; uint64_t v_00x641_878_; uint64_t v_00x642_879_; uint64_t v_00x643_880_; uint64_t v_00x644_881_; uint64_t v_00x645_882_; uint64_t v_00x646_883_; uint64_t v_00x647_884_; uint64_t v_00x648_885_; uint64_t v_00x649_886_; uint64_t v_00x650_887_; uint64_t v_00x651_888_; uint64_t v_00x652_889_; uint64_t v_00x653_890_; uint64_t v_00x654_891_; uint64_t v_00x655_892_; uint64_t v_00x656_893_; uint64_t v_00x657_894_; uint64_t v_00x658_895_; uint64_t v_00x659_896_; uint64_t v_00x660_897_; uint64_t v_00x661_898_; uint64_t v_00x662_899_; uint64_t v_00x663_900_; uint64_t v_00x664_901_; uint64_t v_00x665_902_; uint64_t v_00x666_903_; uint64_t v_00x667_904_; uint64_t v_00x668_905_; uint64_t v_00x669_906_; uint64_t v_00x670_907_; uint64_t v_00x671_908_; uint64_t v_00x672_909_; uint64_t v_00x673_910_; uint64_t v_00x674_911_; uint64_t v_00x675_912_; uint64_t v_00x676_913_; uint64_t v_00x677_914_; uint64_t v_00x678_915_; uint64_t v_00x679_916_; uint64_t v_00x680_917_; uint64_t v_00x681_918_; uint64_t v_00x682_919_; uint64_t v_00x683_920_; uint64_t v_00x684_921_; uint64_t v_00x685_922_; uint64_t v_00x686_923_; uint64_t v_00x687_924_; uint64_t v_00x688_925_; uint64_t v_00x689_926_; uint64_t v_00x690_927_; uint64_t v_00x691_928_; uint64_t v_00x692_929_; uint64_t v_00x693_930_; uint64_t v_00x694_931_; uint64_t v_00x695_932_; uint64_t v_00x696_933_; uint64_t v_00x697_934_; uint64_t v_00x698_935_; uint64_t v_00x699_936_; uint64_t v_00x700_937_; uint64_t v_00x701_938_; uint64_t v_00x702_939_; uint64_t v_00x703_940_; uint64_t v_00x704_941_; uint64_t v_00x705_942_; uint64_t v_00x706_943_; uint64_t v_00x707_944_; uint64_t v_00x708_945_; uint64_t v_00x709_946_; uint64_t v_00x710_947_; uint64_t v_00x711_948_; uint64_t v_00x712_949_; uint64_t v_00x713_950_; uint64_t v_00x714_951_; uint64_t v_00x715_952_; uint64_t v_00x716_953_; uint64_t v_00x717_954_; uint64_t v_00x718_955_; uint64_t v_00x719_956_; uint64_t v_00x720_957_; uint64_t v_00x721_958_; uint64_t v_00x722_959_; uint64_t v_00x723_960_; uint64_t v_00x724_961_; uint64_t v_00x725_962_; uint64_t v_00x726_963_; uint64_t v_00x727_964_; uint64_t v_00x728_965_; uint64_t v_00x729_966_; uint64_t v_00x730_967_; uint64_t v_00x731_968_; uint64_t v_00x732_969_; uint64_t v_00x733_970_; uint64_t v_00x734_971_; uint64_t v_00x735_972_; uint64_t v_00x736_973_; uint64_t v_00x737_974_; uint64_t v_00x738_975_; uint64_t v_00x739_976_; uint64_t v_00x740_977_; uint64_t v_00x741_978_; uint64_t v_00x742_979_; uint64_t v_00x743_980_; uint64_t v_00x744_981_; uint64_t v_00x745_982_; uint64_t v_00x746_983_; uint64_t v_00x747_984_; uint64_t v_00x748_985_; uint64_t v_00x749_986_; uint64_t v_00x750_987_; uint64_t v_00x751_988_; uint64_t v_00x752_989_; uint64_t v_00x753_990_; uint64_t v_00x754_991_; uint64_t v_00x755_992_; lean_object* v___x_994_; 
v_x8_245_ = 4294967295ULL;
v_x9_246_ = lean_uint64_land(v_a0_234_, v_x8_245_);
v_00x10_247_ = 32ULL;
v_00x11_248_ = lean_uint64_shift_right(v_a0_234_, v_00x10_247_);
v_00x12_249_ = lean_uint64_land(v_a0_238_, v_x8_245_);
v_00x13_250_ = lean_uint64_shift_right(v_a0_238_, v_00x10_247_);
v_00x14_251_ = lean_uint64_mul(v_x9_246_, v_00x12_249_);
v_00x15_252_ = lean_uint64_mul(v_x9_246_, v_00x13_250_);
v_00x16_253_ = lean_uint64_mul(v_00x11_248_, v_00x12_249_);
v_00x17_254_ = lean_uint64_mul(v_00x11_248_, v_00x13_250_);
v_00x18_255_ = lean_uint64_shift_right(v_00x14_251_, v_00x10_247_);
v_00x19_256_ = lean_uint64_land(v_00x15_252_, v_x8_245_);
v_00x20_257_ = lean_uint64_add(v_00x18_255_, v_00x19_256_);
v_00x21_258_ = lean_uint64_land(v_00x16_253_, v_x8_245_);
v_00x22_259_ = lean_uint64_add(v_00x20_257_, v_00x21_258_);
v_00x23_260_ = lean_uint64_shift_right(v_00x15_252_, v_00x10_247_);
v_00x24_261_ = lean_uint64_add(v_00x17_254_, v_00x23_260_);
v_00x25_262_ = lean_uint64_shift_right(v_00x16_253_, v_00x10_247_);
v_00x26_263_ = lean_uint64_add(v_00x24_261_, v_00x25_262_);
v_00x27_264_ = lean_uint64_shift_right(v_00x22_259_, v_00x10_247_);
v_00x28_265_ = lean_uint64_add(v_00x26_263_, v_00x27_264_);
v_00x29_266_ = lean_uint64_land(v_00x14_251_, v_x8_245_);
v_00x30_267_ = lean_uint64_shift_left(v_00x22_259_, v_00x10_247_);
v_00x31_268_ = lean_uint64_add(v_00x29_266_, v_00x30_267_);
v_00x32_269_ = lean_uint64_complement(v_00x31_268_);
v_00x33_270_ = lean_uint64_land(v_00x31_268_, v_00x32_269_);
v_00x34_271_ = 63ULL;
v_00x35_272_ = lean_uint64_shift_right(v_00x33_270_, v_00x34_271_);
v_00x36_273_ = lean_uint64_add(v_00x28_265_, v_00x35_272_);
v_00x37_274_ = lean_uint64_add(v_00x36_273_, v_00x35_272_);
v_00x38_275_ = lean_uint64_land(v_a1_239_, v_x8_245_);
v_00x39_276_ = lean_uint64_shift_right(v_a1_239_, v_00x10_247_);
v_00x40_277_ = lean_uint64_mul(v_x9_246_, v_00x38_275_);
v_00x41_278_ = lean_uint64_mul(v_x9_246_, v_00x39_276_);
v_00x42_279_ = lean_uint64_mul(v_00x11_248_, v_00x38_275_);
v_00x43_280_ = lean_uint64_mul(v_00x11_248_, v_00x39_276_);
v_00x44_281_ = lean_uint64_shift_right(v_00x40_277_, v_00x10_247_);
v_00x45_282_ = lean_uint64_land(v_00x41_278_, v_x8_245_);
v_00x46_283_ = lean_uint64_add(v_00x44_281_, v_00x45_282_);
v_00x47_284_ = lean_uint64_land(v_00x42_279_, v_x8_245_);
v_00x48_285_ = lean_uint64_add(v_00x46_283_, v_00x47_284_);
v_00x49_286_ = lean_uint64_shift_right(v_00x41_278_, v_00x10_247_);
v_00x50_287_ = lean_uint64_add(v_00x43_280_, v_00x49_286_);
v_00x51_288_ = lean_uint64_shift_right(v_00x42_279_, v_00x10_247_);
v_00x52_289_ = lean_uint64_add(v_00x50_287_, v_00x51_288_);
v_00x53_290_ = lean_uint64_shift_right(v_00x48_285_, v_00x10_247_);
v_00x54_291_ = lean_uint64_add(v_00x52_289_, v_00x53_290_);
v_00x55_292_ = lean_uint64_land(v_00x40_277_, v_x8_245_);
v_00x56_293_ = lean_uint64_shift_left(v_00x48_285_, v_00x10_247_);
v_00x57_294_ = lean_uint64_add(v_00x55_292_, v_00x56_293_);
v_00x58_295_ = lean_uint64_add(v_00x57_294_, v_00x37_274_);
v_00x59_296_ = lean_uint64_land(v_00x57_294_, v_00x37_274_);
v_00x60_297_ = lean_uint64_lor(v_00x57_294_, v_00x37_274_);
v_00x61_298_ = lean_uint64_complement(v_00x58_295_);
v_00x62_299_ = lean_uint64_land(v_00x60_297_, v_00x61_298_);
v_00x63_300_ = lean_uint64_lor(v_00x59_296_, v_00x62_299_);
v_00x64_301_ = lean_uint64_shift_right(v_00x63_300_, v_00x34_271_);
v_00x65_302_ = lean_uint64_land(v_00x58_295_, v_00x61_298_);
v_00x66_303_ = lean_uint64_shift_right(v_00x65_302_, v_00x34_271_);
v_00x67_304_ = lean_uint64_add(v_00x54_291_, v_00x64_301_);
v_00x68_305_ = lean_uint64_add(v_00x67_304_, v_00x66_303_);
v_00x69_306_ = lean_uint64_land(v_a2_240_, v_x8_245_);
v_00x70_307_ = lean_uint64_shift_right(v_a2_240_, v_00x10_247_);
v_00x71_308_ = lean_uint64_mul(v_x9_246_, v_00x69_306_);
v_00x72_309_ = lean_uint64_mul(v_x9_246_, v_00x70_307_);
v_00x73_310_ = lean_uint64_mul(v_00x11_248_, v_00x69_306_);
v_00x74_311_ = lean_uint64_mul(v_00x11_248_, v_00x70_307_);
v_00x75_312_ = lean_uint64_shift_right(v_00x71_308_, v_00x10_247_);
v_00x76_313_ = lean_uint64_land(v_00x72_309_, v_x8_245_);
v_00x77_314_ = lean_uint64_add(v_00x75_312_, v_00x76_313_);
v_00x78_315_ = lean_uint64_land(v_00x73_310_, v_x8_245_);
v_00x79_316_ = lean_uint64_add(v_00x77_314_, v_00x78_315_);
v_00x80_317_ = lean_uint64_shift_right(v_00x72_309_, v_00x10_247_);
v_00x81_318_ = lean_uint64_add(v_00x74_311_, v_00x80_317_);
v_00x82_319_ = lean_uint64_shift_right(v_00x73_310_, v_00x10_247_);
v_00x83_320_ = lean_uint64_add(v_00x81_318_, v_00x82_319_);
v_00x84_321_ = lean_uint64_shift_right(v_00x79_316_, v_00x10_247_);
v_00x85_322_ = lean_uint64_add(v_00x83_320_, v_00x84_321_);
v_00x86_323_ = lean_uint64_land(v_00x71_308_, v_x8_245_);
v_00x87_324_ = lean_uint64_shift_left(v_00x79_316_, v_00x10_247_);
v_00x88_325_ = lean_uint64_add(v_00x86_323_, v_00x87_324_);
v_00x89_326_ = lean_uint64_add(v_00x88_325_, v_00x68_305_);
v_00x90_327_ = lean_uint64_land(v_00x88_325_, v_00x68_305_);
v_00x91_328_ = lean_uint64_lor(v_00x88_325_, v_00x68_305_);
v_00x92_329_ = lean_uint64_complement(v_00x89_326_);
v_00x93_330_ = lean_uint64_land(v_00x91_328_, v_00x92_329_);
v_00x94_331_ = lean_uint64_lor(v_00x90_327_, v_00x93_330_);
v_00x95_332_ = lean_uint64_shift_right(v_00x94_331_, v_00x34_271_);
v_00x96_333_ = lean_uint64_land(v_00x89_326_, v_00x92_329_);
v_00x97_334_ = lean_uint64_shift_right(v_00x96_333_, v_00x34_271_);
v_00x98_335_ = lean_uint64_add(v_00x85_322_, v_00x95_332_);
v_00x99_336_ = lean_uint64_add(v_00x98_335_, v_00x97_334_);
v_00x100_337_ = lean_uint64_land(v_a3_241_, v_x8_245_);
v_00x101_338_ = lean_uint64_shift_right(v_a3_241_, v_00x10_247_);
v_00x102_339_ = lean_uint64_mul(v_x9_246_, v_00x100_337_);
v_00x103_340_ = lean_uint64_mul(v_x9_246_, v_00x101_338_);
v_00x104_341_ = lean_uint64_mul(v_00x11_248_, v_00x100_337_);
v_00x105_342_ = lean_uint64_mul(v_00x11_248_, v_00x101_338_);
v_00x106_343_ = lean_uint64_shift_right(v_00x102_339_, v_00x10_247_);
v_00x107_344_ = lean_uint64_land(v_00x103_340_, v_x8_245_);
v_00x108_345_ = lean_uint64_add(v_00x106_343_, v_00x107_344_);
v_00x109_346_ = lean_uint64_land(v_00x104_341_, v_x8_245_);
v_00x110_347_ = lean_uint64_add(v_00x108_345_, v_00x109_346_);
v_00x111_348_ = lean_uint64_shift_right(v_00x103_340_, v_00x10_247_);
v_00x112_349_ = lean_uint64_add(v_00x105_342_, v_00x111_348_);
v_00x113_350_ = lean_uint64_shift_right(v_00x104_341_, v_00x10_247_);
v_00x114_351_ = lean_uint64_add(v_00x112_349_, v_00x113_350_);
v_00x115_352_ = lean_uint64_shift_right(v_00x110_347_, v_00x10_247_);
v_00x116_353_ = lean_uint64_add(v_00x114_351_, v_00x115_352_);
v_00x117_354_ = lean_uint64_land(v_00x102_339_, v_x8_245_);
v_00x118_355_ = lean_uint64_shift_left(v_00x110_347_, v_00x10_247_);
v_00x119_356_ = lean_uint64_add(v_00x117_354_, v_00x118_355_);
v_00x120_357_ = lean_uint64_add(v_00x119_356_, v_00x99_336_);
v_00x121_358_ = lean_uint64_land(v_00x119_356_, v_00x99_336_);
v_00x122_359_ = lean_uint64_lor(v_00x119_356_, v_00x99_336_);
v_00x123_360_ = lean_uint64_complement(v_00x120_357_);
v_00x124_361_ = lean_uint64_land(v_00x122_359_, v_00x123_360_);
v_00x125_362_ = lean_uint64_lor(v_00x121_358_, v_00x124_361_);
v_00x126_363_ = lean_uint64_shift_right(v_00x125_362_, v_00x34_271_);
v_00x127_364_ = lean_uint64_land(v_00x120_357_, v_00x123_360_);
v_00x128_365_ = lean_uint64_shift_right(v_00x127_364_, v_00x34_271_);
v_00x129_366_ = lean_uint64_add(v_00x116_353_, v_00x126_363_);
v_00x130_367_ = lean_uint64_add(v_00x129_366_, v_00x128_365_);
v_00x131_368_ = lean_uint64_land(v_a1_235_, v_x8_245_);
v_00x132_369_ = lean_uint64_shift_right(v_a1_235_, v_00x10_247_);
v_00x133_370_ = lean_uint64_mul(v_00x131_368_, v_00x12_249_);
v_00x134_371_ = lean_uint64_mul(v_00x131_368_, v_00x13_250_);
v_00x135_372_ = lean_uint64_mul(v_00x132_369_, v_00x12_249_);
v_00x136_373_ = lean_uint64_mul(v_00x132_369_, v_00x13_250_);
v_00x137_374_ = lean_uint64_shift_right(v_00x133_370_, v_00x10_247_);
v_00x138_375_ = lean_uint64_land(v_00x134_371_, v_x8_245_);
v_00x139_376_ = lean_uint64_add(v_00x137_374_, v_00x138_375_);
v_00x140_377_ = lean_uint64_land(v_00x135_372_, v_x8_245_);
v_00x141_378_ = lean_uint64_add(v_00x139_376_, v_00x140_377_);
v_00x142_379_ = lean_uint64_shift_right(v_00x134_371_, v_00x10_247_);
v_00x143_380_ = lean_uint64_add(v_00x136_373_, v_00x142_379_);
v_00x144_381_ = lean_uint64_shift_right(v_00x135_372_, v_00x10_247_);
v_00x145_382_ = lean_uint64_add(v_00x143_380_, v_00x144_381_);
v_00x146_383_ = lean_uint64_shift_right(v_00x141_378_, v_00x10_247_);
v_00x147_384_ = lean_uint64_add(v_00x145_382_, v_00x146_383_);
v_00x148_385_ = lean_uint64_land(v_00x133_370_, v_x8_245_);
v_00x149_386_ = lean_uint64_shift_left(v_00x141_378_, v_00x10_247_);
v_00x150_387_ = lean_uint64_add(v_00x148_385_, v_00x149_386_);
v_00x151_388_ = lean_uint64_add(v_00x150_387_, v_00x58_295_);
v_00x152_389_ = lean_uint64_land(v_00x150_387_, v_00x58_295_);
v_00x153_390_ = lean_uint64_lor(v_00x150_387_, v_00x58_295_);
v_00x154_391_ = lean_uint64_complement(v_00x151_388_);
v_00x155_392_ = lean_uint64_land(v_00x153_390_, v_00x154_391_);
v_00x156_393_ = lean_uint64_lor(v_00x152_389_, v_00x155_392_);
v_00x157_394_ = lean_uint64_shift_right(v_00x156_393_, v_00x34_271_);
v_00x158_395_ = lean_uint64_land(v_00x151_388_, v_00x154_391_);
v_00x159_396_ = lean_uint64_shift_right(v_00x158_395_, v_00x34_271_);
v_00x160_397_ = lean_uint64_add(v_00x147_384_, v_00x157_394_);
v_00x161_398_ = lean_uint64_add(v_00x160_397_, v_00x159_396_);
v_00x162_399_ = lean_uint64_mul(v_00x131_368_, v_00x38_275_);
v_00x163_400_ = lean_uint64_mul(v_00x131_368_, v_00x39_276_);
v_00x164_401_ = lean_uint64_mul(v_00x132_369_, v_00x38_275_);
v_00x165_402_ = lean_uint64_mul(v_00x132_369_, v_00x39_276_);
v_00x166_403_ = lean_uint64_shift_right(v_00x162_399_, v_00x10_247_);
v_00x167_404_ = lean_uint64_land(v_00x163_400_, v_x8_245_);
v_00x168_405_ = lean_uint64_add(v_00x166_403_, v_00x167_404_);
v_00x169_406_ = lean_uint64_land(v_00x164_401_, v_x8_245_);
v_00x170_407_ = lean_uint64_add(v_00x168_405_, v_00x169_406_);
v_00x171_408_ = lean_uint64_shift_right(v_00x163_400_, v_00x10_247_);
v_00x172_409_ = lean_uint64_add(v_00x165_402_, v_00x171_408_);
v_00x173_410_ = lean_uint64_shift_right(v_00x164_401_, v_00x10_247_);
v_00x174_411_ = lean_uint64_add(v_00x172_409_, v_00x173_410_);
v_00x175_412_ = lean_uint64_shift_right(v_00x170_407_, v_00x10_247_);
v_00x176_413_ = lean_uint64_add(v_00x174_411_, v_00x175_412_);
v_00x177_414_ = lean_uint64_land(v_00x162_399_, v_x8_245_);
v_00x178_415_ = lean_uint64_shift_left(v_00x170_407_, v_00x10_247_);
v_00x179_416_ = lean_uint64_add(v_00x177_414_, v_00x178_415_);
v_00x180_417_ = lean_uint64_add(v_00x179_416_, v_00x89_326_);
v_00x181_418_ = lean_uint64_land(v_00x179_416_, v_00x89_326_);
v_00x182_419_ = lean_uint64_lor(v_00x179_416_, v_00x89_326_);
v_00x183_420_ = lean_uint64_complement(v_00x180_417_);
v_00x184_421_ = lean_uint64_land(v_00x182_419_, v_00x183_420_);
v_00x185_422_ = lean_uint64_lor(v_00x181_418_, v_00x184_421_);
v_00x186_423_ = lean_uint64_shift_right(v_00x185_422_, v_00x34_271_);
v_00x187_424_ = lean_uint64_add(v_00x180_417_, v_00x161_398_);
v_00x188_425_ = lean_uint64_land(v_00x180_417_, v_00x161_398_);
v_00x189_426_ = lean_uint64_lor(v_00x180_417_, v_00x161_398_);
v_00x190_427_ = lean_uint64_complement(v_00x187_424_);
v_00x191_428_ = lean_uint64_land(v_00x189_426_, v_00x190_427_);
v_00x192_429_ = lean_uint64_lor(v_00x188_425_, v_00x191_428_);
v_00x193_430_ = lean_uint64_shift_right(v_00x192_429_, v_00x34_271_);
v_00x194_431_ = lean_uint64_add(v_00x176_413_, v_00x186_423_);
v_00x195_432_ = lean_uint64_add(v_00x194_431_, v_00x193_430_);
v_00x196_433_ = lean_uint64_mul(v_00x131_368_, v_00x69_306_);
v_00x197_434_ = lean_uint64_mul(v_00x131_368_, v_00x70_307_);
v_00x198_435_ = lean_uint64_mul(v_00x132_369_, v_00x69_306_);
v_00x199_436_ = lean_uint64_mul(v_00x132_369_, v_00x70_307_);
v_00x200_437_ = lean_uint64_shift_right(v_00x196_433_, v_00x10_247_);
v_00x201_438_ = lean_uint64_land(v_00x197_434_, v_x8_245_);
v_00x202_439_ = lean_uint64_add(v_00x200_437_, v_00x201_438_);
v_00x203_440_ = lean_uint64_land(v_00x198_435_, v_x8_245_);
v_00x204_441_ = lean_uint64_add(v_00x202_439_, v_00x203_440_);
v_00x205_442_ = lean_uint64_shift_right(v_00x197_434_, v_00x10_247_);
v_00x206_443_ = lean_uint64_add(v_00x199_436_, v_00x205_442_);
v_00x207_444_ = lean_uint64_shift_right(v_00x198_435_, v_00x10_247_);
v_00x208_445_ = lean_uint64_add(v_00x206_443_, v_00x207_444_);
v_00x209_446_ = lean_uint64_shift_right(v_00x204_441_, v_00x10_247_);
v_00x210_447_ = lean_uint64_add(v_00x208_445_, v_00x209_446_);
v_00x211_448_ = lean_uint64_land(v_00x196_433_, v_x8_245_);
v_00x212_449_ = lean_uint64_shift_left(v_00x204_441_, v_00x10_247_);
v_00x213_450_ = lean_uint64_add(v_00x211_448_, v_00x212_449_);
v_00x214_451_ = lean_uint64_add(v_00x213_450_, v_00x120_357_);
v_00x215_452_ = lean_uint64_land(v_00x213_450_, v_00x120_357_);
v_00x216_453_ = lean_uint64_lor(v_00x213_450_, v_00x120_357_);
v_00x217_454_ = lean_uint64_complement(v_00x214_451_);
v_00x218_455_ = lean_uint64_land(v_00x216_453_, v_00x217_454_);
v_00x219_456_ = lean_uint64_lor(v_00x215_452_, v_00x218_455_);
v_00x220_457_ = lean_uint64_shift_right(v_00x219_456_, v_00x34_271_);
v_00x221_458_ = lean_uint64_add(v_00x214_451_, v_00x195_432_);
v_00x222_459_ = lean_uint64_land(v_00x214_451_, v_00x195_432_);
v_00x223_460_ = lean_uint64_lor(v_00x214_451_, v_00x195_432_);
v_00x224_461_ = lean_uint64_complement(v_00x221_458_);
v_00x225_462_ = lean_uint64_land(v_00x223_460_, v_00x224_461_);
v_00x226_463_ = lean_uint64_lor(v_00x222_459_, v_00x225_462_);
v_00x227_464_ = lean_uint64_shift_right(v_00x226_463_, v_00x34_271_);
v_00x228_465_ = lean_uint64_add(v_00x210_447_, v_00x220_457_);
v_00x229_466_ = lean_uint64_add(v_00x228_465_, v_00x227_464_);
v_00x230_467_ = lean_uint64_mul(v_00x131_368_, v_00x100_337_);
v_00x231_468_ = lean_uint64_mul(v_00x131_368_, v_00x101_338_);
v_00x232_469_ = lean_uint64_mul(v_00x132_369_, v_00x100_337_);
v_00x233_470_ = lean_uint64_mul(v_00x132_369_, v_00x101_338_);
v_00x234_471_ = lean_uint64_shift_right(v_00x230_467_, v_00x10_247_);
v_00x235_472_ = lean_uint64_land(v_00x231_468_, v_x8_245_);
v_00x236_473_ = lean_uint64_add(v_00x234_471_, v_00x235_472_);
v_00x237_474_ = lean_uint64_land(v_00x232_469_, v_x8_245_);
v_00x238_475_ = lean_uint64_add(v_00x236_473_, v_00x237_474_);
v_00x239_476_ = lean_uint64_shift_right(v_00x231_468_, v_00x10_247_);
v_00x240_477_ = lean_uint64_add(v_00x233_470_, v_00x239_476_);
v_00x241_478_ = lean_uint64_shift_right(v_00x232_469_, v_00x10_247_);
v_00x242_479_ = lean_uint64_add(v_00x240_477_, v_00x241_478_);
v_00x243_480_ = lean_uint64_shift_right(v_00x238_475_, v_00x10_247_);
v_00x244_481_ = lean_uint64_add(v_00x242_479_, v_00x243_480_);
v_00x245_482_ = lean_uint64_land(v_00x230_467_, v_x8_245_);
v_00x246_483_ = lean_uint64_shift_left(v_00x238_475_, v_00x10_247_);
v_00x247_484_ = lean_uint64_add(v_00x245_482_, v_00x246_483_);
v_00x248_485_ = lean_uint64_add(v_00x247_484_, v_00x130_367_);
v_00x249_486_ = lean_uint64_land(v_00x247_484_, v_00x130_367_);
v_00x250_487_ = lean_uint64_lor(v_00x247_484_, v_00x130_367_);
v_00x251_488_ = lean_uint64_complement(v_00x248_485_);
v_00x252_489_ = lean_uint64_land(v_00x250_487_, v_00x251_488_);
v_00x253_490_ = lean_uint64_lor(v_00x249_486_, v_00x252_489_);
v_00x254_491_ = lean_uint64_shift_right(v_00x253_490_, v_00x34_271_);
v_00x255_492_ = lean_uint64_add(v_00x248_485_, v_00x229_466_);
v_00x256_493_ = lean_uint64_land(v_00x248_485_, v_00x229_466_);
v_00x257_494_ = lean_uint64_lor(v_00x248_485_, v_00x229_466_);
v_00x258_495_ = lean_uint64_complement(v_00x255_492_);
v_00x259_496_ = lean_uint64_land(v_00x257_494_, v_00x258_495_);
v_00x260_497_ = lean_uint64_lor(v_00x256_493_, v_00x259_496_);
v_00x261_498_ = lean_uint64_shift_right(v_00x260_497_, v_00x34_271_);
v_00x262_499_ = lean_uint64_add(v_00x244_481_, v_00x254_491_);
v_00x263_500_ = lean_uint64_add(v_00x262_499_, v_00x261_498_);
v_00x264_501_ = lean_uint64_land(v_a2_236_, v_x8_245_);
v_00x265_502_ = lean_uint64_shift_right(v_a2_236_, v_00x10_247_);
v_00x266_503_ = lean_uint64_mul(v_00x264_501_, v_00x12_249_);
v_00x267_504_ = lean_uint64_mul(v_00x264_501_, v_00x13_250_);
v_00x268_505_ = lean_uint64_mul(v_00x265_502_, v_00x12_249_);
v_00x269_506_ = lean_uint64_mul(v_00x265_502_, v_00x13_250_);
v_00x270_507_ = lean_uint64_shift_right(v_00x266_503_, v_00x10_247_);
v_00x271_508_ = lean_uint64_land(v_00x267_504_, v_x8_245_);
v_00x272_509_ = lean_uint64_add(v_00x270_507_, v_00x271_508_);
v_00x273_510_ = lean_uint64_land(v_00x268_505_, v_x8_245_);
v_00x274_511_ = lean_uint64_add(v_00x272_509_, v_00x273_510_);
v_00x275_512_ = lean_uint64_shift_right(v_00x267_504_, v_00x10_247_);
v_00x276_513_ = lean_uint64_add(v_00x269_506_, v_00x275_512_);
v_00x277_514_ = lean_uint64_shift_right(v_00x268_505_, v_00x10_247_);
v_00x278_515_ = lean_uint64_add(v_00x276_513_, v_00x277_514_);
v_00x279_516_ = lean_uint64_shift_right(v_00x274_511_, v_00x10_247_);
v_00x280_517_ = lean_uint64_add(v_00x278_515_, v_00x279_516_);
v_00x281_518_ = lean_uint64_land(v_00x266_503_, v_x8_245_);
v_00x282_519_ = lean_uint64_shift_left(v_00x274_511_, v_00x10_247_);
v_00x283_520_ = lean_uint64_add(v_00x281_518_, v_00x282_519_);
v_00x284_521_ = lean_uint64_add(v_00x283_520_, v_00x187_424_);
v_00x285_522_ = lean_uint64_land(v_00x283_520_, v_00x187_424_);
v_00x286_523_ = lean_uint64_lor(v_00x283_520_, v_00x187_424_);
v_00x287_524_ = lean_uint64_complement(v_00x284_521_);
v_00x288_525_ = lean_uint64_land(v_00x286_523_, v_00x287_524_);
v_00x289_526_ = lean_uint64_lor(v_00x285_522_, v_00x288_525_);
v_00x290_527_ = lean_uint64_shift_right(v_00x289_526_, v_00x34_271_);
v_00x291_528_ = lean_uint64_land(v_00x284_521_, v_00x287_524_);
v_00x292_529_ = lean_uint64_shift_right(v_00x291_528_, v_00x34_271_);
v_00x293_530_ = lean_uint64_add(v_00x280_517_, v_00x290_527_);
v_00x294_531_ = lean_uint64_add(v_00x293_530_, v_00x292_529_);
v_00x295_532_ = lean_uint64_mul(v_00x264_501_, v_00x38_275_);
v_00x296_533_ = lean_uint64_mul(v_00x264_501_, v_00x39_276_);
v_00x297_534_ = lean_uint64_mul(v_00x265_502_, v_00x38_275_);
v_00x298_535_ = lean_uint64_mul(v_00x265_502_, v_00x39_276_);
v_00x299_536_ = lean_uint64_shift_right(v_00x295_532_, v_00x10_247_);
v_00x300_537_ = lean_uint64_land(v_00x296_533_, v_x8_245_);
v_00x301_538_ = lean_uint64_add(v_00x299_536_, v_00x300_537_);
v_00x302_539_ = lean_uint64_land(v_00x297_534_, v_x8_245_);
v_00x303_540_ = lean_uint64_add(v_00x301_538_, v_00x302_539_);
v_00x304_541_ = lean_uint64_shift_right(v_00x296_533_, v_00x10_247_);
v_00x305_542_ = lean_uint64_add(v_00x298_535_, v_00x304_541_);
v_00x306_543_ = lean_uint64_shift_right(v_00x297_534_, v_00x10_247_);
v_00x307_544_ = lean_uint64_add(v_00x305_542_, v_00x306_543_);
v_00x308_545_ = lean_uint64_shift_right(v_00x303_540_, v_00x10_247_);
v_00x309_546_ = lean_uint64_add(v_00x307_544_, v_00x308_545_);
v_00x310_547_ = lean_uint64_land(v_00x295_532_, v_x8_245_);
v_00x311_548_ = lean_uint64_shift_left(v_00x303_540_, v_00x10_247_);
v_00x312_549_ = lean_uint64_add(v_00x310_547_, v_00x311_548_);
v_00x313_550_ = lean_uint64_add(v_00x312_549_, v_00x221_458_);
v_00x314_551_ = lean_uint64_land(v_00x312_549_, v_00x221_458_);
v_00x315_552_ = lean_uint64_lor(v_00x312_549_, v_00x221_458_);
v_00x316_553_ = lean_uint64_complement(v_00x313_550_);
v_00x317_554_ = lean_uint64_land(v_00x315_552_, v_00x316_553_);
v_00x318_555_ = lean_uint64_lor(v_00x314_551_, v_00x317_554_);
v_00x319_556_ = lean_uint64_shift_right(v_00x318_555_, v_00x34_271_);
v_00x320_557_ = lean_uint64_add(v_00x313_550_, v_00x294_531_);
v_00x321_558_ = lean_uint64_land(v_00x313_550_, v_00x294_531_);
v_00x322_559_ = lean_uint64_lor(v_00x313_550_, v_00x294_531_);
v_00x323_560_ = lean_uint64_complement(v_00x320_557_);
v_00x324_561_ = lean_uint64_land(v_00x322_559_, v_00x323_560_);
v_00x325_562_ = lean_uint64_lor(v_00x321_558_, v_00x324_561_);
v_00x326_563_ = lean_uint64_shift_right(v_00x325_562_, v_00x34_271_);
v_00x327_564_ = lean_uint64_add(v_00x309_546_, v_00x319_556_);
v_00x328_565_ = lean_uint64_add(v_00x327_564_, v_00x326_563_);
v_00x329_566_ = lean_uint64_mul(v_00x264_501_, v_00x69_306_);
v_00x330_567_ = lean_uint64_mul(v_00x264_501_, v_00x70_307_);
v_00x331_568_ = lean_uint64_mul(v_00x265_502_, v_00x69_306_);
v_00x332_569_ = lean_uint64_mul(v_00x265_502_, v_00x70_307_);
v_00x333_570_ = lean_uint64_shift_right(v_00x329_566_, v_00x10_247_);
v_00x334_571_ = lean_uint64_land(v_00x330_567_, v_x8_245_);
v_00x335_572_ = lean_uint64_add(v_00x333_570_, v_00x334_571_);
v_00x336_573_ = lean_uint64_land(v_00x331_568_, v_x8_245_);
v_00x337_574_ = lean_uint64_add(v_00x335_572_, v_00x336_573_);
v_00x338_575_ = lean_uint64_shift_right(v_00x330_567_, v_00x10_247_);
v_00x339_576_ = lean_uint64_add(v_00x332_569_, v_00x338_575_);
v_00x340_577_ = lean_uint64_shift_right(v_00x331_568_, v_00x10_247_);
v_00x341_578_ = lean_uint64_add(v_00x339_576_, v_00x340_577_);
v_00x342_579_ = lean_uint64_shift_right(v_00x337_574_, v_00x10_247_);
v_00x343_580_ = lean_uint64_add(v_00x341_578_, v_00x342_579_);
v_00x344_581_ = lean_uint64_land(v_00x329_566_, v_x8_245_);
v_00x345_582_ = lean_uint64_shift_left(v_00x337_574_, v_00x10_247_);
v_00x346_583_ = lean_uint64_add(v_00x344_581_, v_00x345_582_);
v_00x347_584_ = lean_uint64_add(v_00x346_583_, v_00x255_492_);
v_00x348_585_ = lean_uint64_land(v_00x346_583_, v_00x255_492_);
v_00x349_586_ = lean_uint64_lor(v_00x346_583_, v_00x255_492_);
v_00x350_587_ = lean_uint64_complement(v_00x347_584_);
v_00x351_588_ = lean_uint64_land(v_00x349_586_, v_00x350_587_);
v_00x352_589_ = lean_uint64_lor(v_00x348_585_, v_00x351_588_);
v_00x353_590_ = lean_uint64_shift_right(v_00x352_589_, v_00x34_271_);
v_00x354_591_ = lean_uint64_add(v_00x347_584_, v_00x328_565_);
v_00x355_592_ = lean_uint64_land(v_00x347_584_, v_00x328_565_);
v_00x356_593_ = lean_uint64_lor(v_00x347_584_, v_00x328_565_);
v_00x357_594_ = lean_uint64_complement(v_00x354_591_);
v_00x358_595_ = lean_uint64_land(v_00x356_593_, v_00x357_594_);
v_00x359_596_ = lean_uint64_lor(v_00x355_592_, v_00x358_595_);
v_00x360_597_ = lean_uint64_shift_right(v_00x359_596_, v_00x34_271_);
v_00x361_598_ = lean_uint64_add(v_00x343_580_, v_00x353_590_);
v_00x362_599_ = lean_uint64_add(v_00x361_598_, v_00x360_597_);
v_00x363_600_ = lean_uint64_mul(v_00x264_501_, v_00x100_337_);
v_00x364_601_ = lean_uint64_mul(v_00x264_501_, v_00x101_338_);
v_00x365_602_ = lean_uint64_mul(v_00x265_502_, v_00x100_337_);
v_00x366_603_ = lean_uint64_mul(v_00x265_502_, v_00x101_338_);
v_00x367_604_ = lean_uint64_shift_right(v_00x363_600_, v_00x10_247_);
v_00x368_605_ = lean_uint64_land(v_00x364_601_, v_x8_245_);
v_00x369_606_ = lean_uint64_add(v_00x367_604_, v_00x368_605_);
v_00x370_607_ = lean_uint64_land(v_00x365_602_, v_x8_245_);
v_00x371_608_ = lean_uint64_add(v_00x369_606_, v_00x370_607_);
v_00x372_609_ = lean_uint64_shift_right(v_00x364_601_, v_00x10_247_);
v_00x373_610_ = lean_uint64_add(v_00x366_603_, v_00x372_609_);
v_00x374_611_ = lean_uint64_shift_right(v_00x365_602_, v_00x10_247_);
v_00x375_612_ = lean_uint64_add(v_00x373_610_, v_00x374_611_);
v_00x376_613_ = lean_uint64_shift_right(v_00x371_608_, v_00x10_247_);
v_00x377_614_ = lean_uint64_add(v_00x375_612_, v_00x376_613_);
v_00x378_615_ = lean_uint64_land(v_00x363_600_, v_x8_245_);
v_00x379_616_ = lean_uint64_shift_left(v_00x371_608_, v_00x10_247_);
v_00x380_617_ = lean_uint64_add(v_00x378_615_, v_00x379_616_);
v_00x381_618_ = lean_uint64_add(v_00x380_617_, v_00x263_500_);
v_00x382_619_ = lean_uint64_land(v_00x380_617_, v_00x263_500_);
v_00x383_620_ = lean_uint64_lor(v_00x380_617_, v_00x263_500_);
v_00x384_621_ = lean_uint64_complement(v_00x381_618_);
v_00x385_622_ = lean_uint64_land(v_00x383_620_, v_00x384_621_);
v_00x386_623_ = lean_uint64_lor(v_00x382_619_, v_00x385_622_);
v_00x387_624_ = lean_uint64_shift_right(v_00x386_623_, v_00x34_271_);
v_00x388_625_ = lean_uint64_add(v_00x381_618_, v_00x362_599_);
v_00x389_626_ = lean_uint64_land(v_00x381_618_, v_00x362_599_);
v_00x390_627_ = lean_uint64_lor(v_00x381_618_, v_00x362_599_);
v_00x391_628_ = lean_uint64_complement(v_00x388_625_);
v_00x392_629_ = lean_uint64_land(v_00x390_627_, v_00x391_628_);
v_00x393_630_ = lean_uint64_lor(v_00x389_626_, v_00x392_629_);
v_00x394_631_ = lean_uint64_shift_right(v_00x393_630_, v_00x34_271_);
v_00x395_632_ = lean_uint64_add(v_00x377_614_, v_00x387_624_);
v_00x396_633_ = lean_uint64_add(v_00x395_632_, v_00x394_631_);
v_00x397_634_ = lean_uint64_land(v_a3_237_, v_x8_245_);
v_00x398_635_ = lean_uint64_shift_right(v_a3_237_, v_00x10_247_);
v_00x399_636_ = lean_uint64_mul(v_00x397_634_, v_00x12_249_);
v_00x400_637_ = lean_uint64_mul(v_00x397_634_, v_00x13_250_);
v_00x401_638_ = lean_uint64_mul(v_00x398_635_, v_00x12_249_);
v_00x402_639_ = lean_uint64_mul(v_00x398_635_, v_00x13_250_);
v_00x403_640_ = lean_uint64_shift_right(v_00x399_636_, v_00x10_247_);
v_00x404_641_ = lean_uint64_land(v_00x400_637_, v_x8_245_);
v_00x405_642_ = lean_uint64_add(v_00x403_640_, v_00x404_641_);
v_00x406_643_ = lean_uint64_land(v_00x401_638_, v_x8_245_);
v_00x407_644_ = lean_uint64_add(v_00x405_642_, v_00x406_643_);
v_00x408_645_ = lean_uint64_shift_right(v_00x400_637_, v_00x10_247_);
v_00x409_646_ = lean_uint64_add(v_00x402_639_, v_00x408_645_);
v_00x410_647_ = lean_uint64_shift_right(v_00x401_638_, v_00x10_247_);
v_00x411_648_ = lean_uint64_add(v_00x409_646_, v_00x410_647_);
v_00x412_649_ = lean_uint64_shift_right(v_00x407_644_, v_00x10_247_);
v_00x413_650_ = lean_uint64_add(v_00x411_648_, v_00x412_649_);
v_00x414_651_ = lean_uint64_land(v_00x399_636_, v_x8_245_);
v_00x415_652_ = lean_uint64_shift_left(v_00x407_644_, v_00x10_247_);
v_00x416_653_ = lean_uint64_add(v_00x414_651_, v_00x415_652_);
v_00x417_654_ = lean_uint64_add(v_00x416_653_, v_00x320_557_);
v_00x418_655_ = lean_uint64_land(v_00x416_653_, v_00x320_557_);
v_00x419_656_ = lean_uint64_lor(v_00x416_653_, v_00x320_557_);
v_00x420_657_ = lean_uint64_complement(v_00x417_654_);
v_00x421_658_ = lean_uint64_land(v_00x419_656_, v_00x420_657_);
v_00x422_659_ = lean_uint64_lor(v_00x418_655_, v_00x421_658_);
v_00x423_660_ = lean_uint64_shift_right(v_00x422_659_, v_00x34_271_);
v_00x424_661_ = lean_uint64_land(v_00x417_654_, v_00x420_657_);
v_00x425_662_ = lean_uint64_shift_right(v_00x424_661_, v_00x34_271_);
v_00x426_663_ = lean_uint64_add(v_00x413_650_, v_00x423_660_);
v_00x427_664_ = lean_uint64_add(v_00x426_663_, v_00x425_662_);
v_00x428_665_ = lean_uint64_mul(v_00x397_634_, v_00x38_275_);
v_00x429_666_ = lean_uint64_mul(v_00x397_634_, v_00x39_276_);
v_00x430_667_ = lean_uint64_mul(v_00x398_635_, v_00x38_275_);
v_00x431_668_ = lean_uint64_mul(v_00x398_635_, v_00x39_276_);
v_00x432_669_ = lean_uint64_shift_right(v_00x428_665_, v_00x10_247_);
v_00x433_670_ = lean_uint64_land(v_00x429_666_, v_x8_245_);
v_00x434_671_ = lean_uint64_add(v_00x432_669_, v_00x433_670_);
v_00x435_672_ = lean_uint64_land(v_00x430_667_, v_x8_245_);
v_00x436_673_ = lean_uint64_add(v_00x434_671_, v_00x435_672_);
v_00x437_674_ = lean_uint64_shift_right(v_00x429_666_, v_00x10_247_);
v_00x438_675_ = lean_uint64_add(v_00x431_668_, v_00x437_674_);
v_00x439_676_ = lean_uint64_shift_right(v_00x430_667_, v_00x10_247_);
v_00x440_677_ = lean_uint64_add(v_00x438_675_, v_00x439_676_);
v_00x441_678_ = lean_uint64_shift_right(v_00x436_673_, v_00x10_247_);
v_00x442_679_ = lean_uint64_add(v_00x440_677_, v_00x441_678_);
v_00x443_680_ = lean_uint64_land(v_00x428_665_, v_x8_245_);
v_00x444_681_ = lean_uint64_shift_left(v_00x436_673_, v_00x10_247_);
v_00x445_682_ = lean_uint64_add(v_00x443_680_, v_00x444_681_);
v_00x446_683_ = lean_uint64_add(v_00x445_682_, v_00x354_591_);
v_00x447_684_ = lean_uint64_land(v_00x445_682_, v_00x354_591_);
v_00x448_685_ = lean_uint64_lor(v_00x445_682_, v_00x354_591_);
v_00x449_686_ = lean_uint64_complement(v_00x446_683_);
v_00x450_687_ = lean_uint64_land(v_00x448_685_, v_00x449_686_);
v_00x451_688_ = lean_uint64_lor(v_00x447_684_, v_00x450_687_);
v_00x452_689_ = lean_uint64_shift_right(v_00x451_688_, v_00x34_271_);
v_00x453_690_ = lean_uint64_add(v_00x446_683_, v_00x427_664_);
v_00x454_691_ = lean_uint64_land(v_00x446_683_, v_00x427_664_);
v_00x455_692_ = lean_uint64_lor(v_00x446_683_, v_00x427_664_);
v_00x456_693_ = lean_uint64_complement(v_00x453_690_);
v_00x457_694_ = lean_uint64_land(v_00x455_692_, v_00x456_693_);
v_00x458_695_ = lean_uint64_lor(v_00x454_691_, v_00x457_694_);
v_00x459_696_ = lean_uint64_shift_right(v_00x458_695_, v_00x34_271_);
v_00x460_697_ = lean_uint64_add(v_00x442_679_, v_00x452_689_);
v_00x461_698_ = lean_uint64_add(v_00x460_697_, v_00x459_696_);
v_00x462_699_ = lean_uint64_mul(v_00x397_634_, v_00x69_306_);
v_00x463_700_ = lean_uint64_mul(v_00x397_634_, v_00x70_307_);
v_00x464_701_ = lean_uint64_mul(v_00x398_635_, v_00x69_306_);
v_00x465_702_ = lean_uint64_mul(v_00x398_635_, v_00x70_307_);
v_00x466_703_ = lean_uint64_shift_right(v_00x462_699_, v_00x10_247_);
v_00x467_704_ = lean_uint64_land(v_00x463_700_, v_x8_245_);
v_00x468_705_ = lean_uint64_add(v_00x466_703_, v_00x467_704_);
v_00x469_706_ = lean_uint64_land(v_00x464_701_, v_x8_245_);
v_00x470_707_ = lean_uint64_add(v_00x468_705_, v_00x469_706_);
v_00x471_708_ = lean_uint64_shift_right(v_00x463_700_, v_00x10_247_);
v_00x472_709_ = lean_uint64_add(v_00x465_702_, v_00x471_708_);
v_00x473_710_ = lean_uint64_shift_right(v_00x464_701_, v_00x10_247_);
v_00x474_711_ = lean_uint64_add(v_00x472_709_, v_00x473_710_);
v_00x475_712_ = lean_uint64_shift_right(v_00x470_707_, v_00x10_247_);
v_00x476_713_ = lean_uint64_add(v_00x474_711_, v_00x475_712_);
v_00x477_714_ = lean_uint64_land(v_00x462_699_, v_x8_245_);
v_00x478_715_ = lean_uint64_shift_left(v_00x470_707_, v_00x10_247_);
v_00x479_716_ = lean_uint64_add(v_00x477_714_, v_00x478_715_);
v_00x480_717_ = lean_uint64_add(v_00x479_716_, v_00x388_625_);
v_00x481_718_ = lean_uint64_land(v_00x479_716_, v_00x388_625_);
v_00x482_719_ = lean_uint64_lor(v_00x479_716_, v_00x388_625_);
v_00x483_720_ = lean_uint64_complement(v_00x480_717_);
v_00x484_721_ = lean_uint64_land(v_00x482_719_, v_00x483_720_);
v_00x485_722_ = lean_uint64_lor(v_00x481_718_, v_00x484_721_);
v_00x486_723_ = lean_uint64_shift_right(v_00x485_722_, v_00x34_271_);
v_00x487_724_ = lean_uint64_add(v_00x480_717_, v_00x461_698_);
v_00x488_725_ = lean_uint64_land(v_00x480_717_, v_00x461_698_);
v_00x489_726_ = lean_uint64_lor(v_00x480_717_, v_00x461_698_);
v_00x490_727_ = lean_uint64_complement(v_00x487_724_);
v_00x491_728_ = lean_uint64_land(v_00x489_726_, v_00x490_727_);
v_00x492_729_ = lean_uint64_lor(v_00x488_725_, v_00x491_728_);
v_00x493_730_ = lean_uint64_shift_right(v_00x492_729_, v_00x34_271_);
v_00x494_731_ = lean_uint64_add(v_00x476_713_, v_00x486_723_);
v_00x495_732_ = lean_uint64_add(v_00x494_731_, v_00x493_730_);
v_00x496_733_ = lean_uint64_mul(v_00x397_634_, v_00x100_337_);
v_00x497_734_ = lean_uint64_mul(v_00x397_634_, v_00x101_338_);
v_00x498_735_ = lean_uint64_mul(v_00x398_635_, v_00x100_337_);
v_00x499_736_ = lean_uint64_mul(v_00x398_635_, v_00x101_338_);
v_00x500_737_ = lean_uint64_shift_right(v_00x496_733_, v_00x10_247_);
v_00x501_738_ = lean_uint64_land(v_00x497_734_, v_x8_245_);
v_00x502_739_ = lean_uint64_add(v_00x500_737_, v_00x501_738_);
v_00x503_740_ = lean_uint64_land(v_00x498_735_, v_x8_245_);
v_00x504_741_ = lean_uint64_add(v_00x502_739_, v_00x503_740_);
v_00x505_742_ = lean_uint64_shift_right(v_00x497_734_, v_00x10_247_);
v_00x506_743_ = lean_uint64_add(v_00x499_736_, v_00x505_742_);
v_00x507_744_ = lean_uint64_shift_right(v_00x498_735_, v_00x10_247_);
v_00x508_745_ = lean_uint64_add(v_00x506_743_, v_00x507_744_);
v_00x509_746_ = lean_uint64_shift_right(v_00x504_741_, v_00x10_247_);
v_00x510_747_ = lean_uint64_add(v_00x508_745_, v_00x509_746_);
v_00x511_748_ = lean_uint64_land(v_00x496_733_, v_x8_245_);
v_00x512_749_ = lean_uint64_shift_left(v_00x504_741_, v_00x10_247_);
v_00x513_750_ = lean_uint64_add(v_00x511_748_, v_00x512_749_);
v_00x514_751_ = lean_uint64_add(v_00x513_750_, v_00x396_633_);
v_00x515_752_ = lean_uint64_land(v_00x513_750_, v_00x396_633_);
v_00x516_753_ = lean_uint64_lor(v_00x513_750_, v_00x396_633_);
v_00x517_754_ = lean_uint64_complement(v_00x514_751_);
v_00x518_755_ = lean_uint64_land(v_00x516_753_, v_00x517_754_);
v_00x519_756_ = lean_uint64_lor(v_00x515_752_, v_00x518_755_);
v_00x520_757_ = lean_uint64_shift_right(v_00x519_756_, v_00x34_271_);
v_00x521_758_ = lean_uint64_add(v_00x514_751_, v_00x495_732_);
v_00x522_759_ = lean_uint64_land(v_00x514_751_, v_00x495_732_);
v_00x523_760_ = lean_uint64_lor(v_00x514_751_, v_00x495_732_);
v_00x524_761_ = lean_uint64_complement(v_00x521_758_);
v_00x525_762_ = lean_uint64_land(v_00x523_760_, v_00x524_761_);
v_00x526_763_ = lean_uint64_lor(v_00x522_759_, v_00x525_762_);
v_00x527_764_ = lean_uint64_shift_right(v_00x526_763_, v_00x34_271_);
v_00x528_765_ = lean_uint64_add(v_00x510_747_, v_00x520_757_);
v_00x529_766_ = lean_uint64_add(v_00x528_765_, v_00x527_764_);
v_00x530_767_ = lean_uint64_land(v_00x453_690_, v_x8_245_);
v_00x531_768_ = lean_uint64_shift_right(v_00x453_690_, v_00x10_247_);
v_00x532_769_ = 977ULL;
v_00x533_770_ = lean_uint64_mul(v_00x530_767_, v_00x532_769_);
v_00x534_771_ = lean_uint64_mul(v_00x531_768_, v_00x532_769_);
v_00x535_772_ = lean_uint64_shift_right(v_00x533_770_, v_00x10_247_);
v_00x536_773_ = lean_uint64_land(v_00x530_767_, v_x8_245_);
v_00x537_774_ = lean_uint64_add(v_00x535_772_, v_00x536_773_);
v_00x538_775_ = lean_uint64_land(v_00x534_771_, v_x8_245_);
v_00x539_776_ = lean_uint64_add(v_00x537_774_, v_00x538_775_);
v_00x540_777_ = lean_uint64_shift_right(v_00x530_767_, v_00x10_247_);
v_00x541_778_ = lean_uint64_add(v_00x531_768_, v_00x540_777_);
v_00x542_779_ = lean_uint64_shift_right(v_00x534_771_, v_00x10_247_);
v_00x543_780_ = lean_uint64_add(v_00x541_778_, v_00x542_779_);
v_00x544_781_ = lean_uint64_shift_right(v_00x539_776_, v_00x10_247_);
v_00x545_782_ = lean_uint64_add(v_00x543_780_, v_00x544_781_);
v_00x546_783_ = lean_uint64_land(v_00x533_770_, v_x8_245_);
v_00x547_784_ = lean_uint64_shift_left(v_00x539_776_, v_00x10_247_);
v_00x548_785_ = lean_uint64_add(v_00x546_783_, v_00x547_784_);
v_00x549_786_ = lean_uint64_add(v_00x548_785_, v_00x31_268_);
v_00x550_787_ = lean_uint64_land(v_00x548_785_, v_00x31_268_);
v_00x551_788_ = lean_uint64_lor(v_00x548_785_, v_00x31_268_);
v_00x552_789_ = lean_uint64_complement(v_00x549_786_);
v_00x553_790_ = lean_uint64_land(v_00x551_788_, v_00x552_789_);
v_00x554_791_ = lean_uint64_lor(v_00x550_787_, v_00x553_790_);
v_00x555_792_ = lean_uint64_shift_right(v_00x554_791_, v_00x34_271_);
v_00x556_793_ = lean_uint64_land(v_00x549_786_, v_00x552_789_);
v_00x557_794_ = lean_uint64_shift_right(v_00x556_793_, v_00x34_271_);
v_00x558_795_ = lean_uint64_add(v_00x545_782_, v_00x555_792_);
v_00x559_796_ = lean_uint64_add(v_00x558_795_, v_00x557_794_);
v_00x560_797_ = lean_uint64_land(v_00x487_724_, v_x8_245_);
v_00x561_798_ = lean_uint64_shift_right(v_00x487_724_, v_00x10_247_);
v_00x562_799_ = lean_uint64_mul(v_00x560_797_, v_00x532_769_);
v_00x563_800_ = lean_uint64_mul(v_00x561_798_, v_00x532_769_);
v_00x564_801_ = lean_uint64_shift_right(v_00x562_799_, v_00x10_247_);
v_00x565_802_ = lean_uint64_land(v_00x560_797_, v_x8_245_);
v_00x566_803_ = lean_uint64_add(v_00x564_801_, v_00x565_802_);
v_00x567_804_ = lean_uint64_land(v_00x563_800_, v_x8_245_);
v_00x568_805_ = lean_uint64_add(v_00x566_803_, v_00x567_804_);
v_00x569_806_ = lean_uint64_shift_right(v_00x560_797_, v_00x10_247_);
v_00x570_807_ = lean_uint64_add(v_00x561_798_, v_00x569_806_);
v_00x571_808_ = lean_uint64_shift_right(v_00x563_800_, v_00x10_247_);
v_00x572_809_ = lean_uint64_add(v_00x570_807_, v_00x571_808_);
v_00x573_810_ = lean_uint64_shift_right(v_00x568_805_, v_00x10_247_);
v_00x574_811_ = lean_uint64_add(v_00x572_809_, v_00x573_810_);
v_00x575_812_ = lean_uint64_land(v_00x562_799_, v_x8_245_);
v_00x576_813_ = lean_uint64_shift_left(v_00x568_805_, v_00x10_247_);
v_00x577_814_ = lean_uint64_add(v_00x575_812_, v_00x576_813_);
v_00x578_815_ = lean_uint64_add(v_00x577_814_, v_00x151_388_);
v_00x579_816_ = lean_uint64_land(v_00x577_814_, v_00x151_388_);
v_00x580_817_ = lean_uint64_lor(v_00x577_814_, v_00x151_388_);
v_00x581_818_ = lean_uint64_complement(v_00x578_815_);
v_00x582_819_ = lean_uint64_land(v_00x580_817_, v_00x581_818_);
v_00x583_820_ = lean_uint64_lor(v_00x579_816_, v_00x582_819_);
v_00x584_821_ = lean_uint64_shift_right(v_00x583_820_, v_00x34_271_);
v_00x585_822_ = lean_uint64_add(v_00x578_815_, v_00x559_796_);
v_00x586_823_ = lean_uint64_land(v_00x578_815_, v_00x559_796_);
v_00x587_824_ = lean_uint64_lor(v_00x578_815_, v_00x559_796_);
v_00x588_825_ = lean_uint64_complement(v_00x585_822_);
v_00x589_826_ = lean_uint64_land(v_00x587_824_, v_00x588_825_);
v_00x590_827_ = lean_uint64_lor(v_00x586_823_, v_00x589_826_);
v_00x591_828_ = lean_uint64_shift_right(v_00x590_827_, v_00x34_271_);
v_00x592_829_ = lean_uint64_add(v_00x574_811_, v_00x584_821_);
v_00x593_830_ = lean_uint64_add(v_00x592_829_, v_00x591_828_);
v_00x594_831_ = lean_uint64_land(v_00x521_758_, v_x8_245_);
v_00x595_832_ = lean_uint64_shift_right(v_00x521_758_, v_00x10_247_);
v_00x596_833_ = lean_uint64_mul(v_00x594_831_, v_00x532_769_);
v_00x597_834_ = lean_uint64_mul(v_00x595_832_, v_00x532_769_);
v_00x598_835_ = lean_uint64_shift_right(v_00x596_833_, v_00x10_247_);
v_00x599_836_ = lean_uint64_land(v_00x594_831_, v_x8_245_);
v_00x600_837_ = lean_uint64_add(v_00x598_835_, v_00x599_836_);
v_00x601_838_ = lean_uint64_land(v_00x597_834_, v_x8_245_);
v_00x602_839_ = lean_uint64_add(v_00x600_837_, v_00x601_838_);
v_00x603_840_ = lean_uint64_shift_right(v_00x594_831_, v_00x10_247_);
v_00x604_841_ = lean_uint64_add(v_00x595_832_, v_00x603_840_);
v_00x605_842_ = lean_uint64_shift_right(v_00x597_834_, v_00x10_247_);
v_00x606_843_ = lean_uint64_add(v_00x604_841_, v_00x605_842_);
v_00x607_844_ = lean_uint64_shift_right(v_00x602_839_, v_00x10_247_);
v_00x608_845_ = lean_uint64_add(v_00x606_843_, v_00x607_844_);
v_00x609_846_ = lean_uint64_land(v_00x596_833_, v_x8_245_);
v_00x610_847_ = lean_uint64_shift_left(v_00x602_839_, v_00x10_247_);
v_00x611_848_ = lean_uint64_add(v_00x609_846_, v_00x610_847_);
v_00x612_849_ = lean_uint64_add(v_00x611_848_, v_00x284_521_);
v_00x613_850_ = lean_uint64_land(v_00x611_848_, v_00x284_521_);
v_00x614_851_ = lean_uint64_lor(v_00x611_848_, v_00x284_521_);
v_00x615_852_ = lean_uint64_complement(v_00x612_849_);
v_00x616_853_ = lean_uint64_land(v_00x614_851_, v_00x615_852_);
v_00x617_854_ = lean_uint64_lor(v_00x613_850_, v_00x616_853_);
v_00x618_855_ = lean_uint64_shift_right(v_00x617_854_, v_00x34_271_);
v_00x619_856_ = lean_uint64_add(v_00x612_849_, v_00x593_830_);
v_00x620_857_ = lean_uint64_land(v_00x612_849_, v_00x593_830_);
v_00x621_858_ = lean_uint64_lor(v_00x612_849_, v_00x593_830_);
v_00x622_859_ = lean_uint64_complement(v_00x619_856_);
v_00x623_860_ = lean_uint64_land(v_00x621_858_, v_00x622_859_);
v_00x624_861_ = lean_uint64_lor(v_00x620_857_, v_00x623_860_);
v_00x625_862_ = lean_uint64_shift_right(v_00x624_861_, v_00x34_271_);
v_00x626_863_ = lean_uint64_add(v_00x608_845_, v_00x618_855_);
v_00x627_864_ = lean_uint64_add(v_00x626_863_, v_00x625_862_);
v_00x628_865_ = lean_uint64_land(v_00x529_766_, v_x8_245_);
v_00x629_866_ = lean_uint64_shift_right(v_00x529_766_, v_00x10_247_);
v_00x630_867_ = lean_uint64_mul(v_00x628_865_, v_00x532_769_);
v_00x631_868_ = lean_uint64_mul(v_00x629_866_, v_00x532_769_);
v_00x632_869_ = lean_uint64_shift_right(v_00x630_867_, v_00x10_247_);
v_00x633_870_ = lean_uint64_land(v_00x628_865_, v_x8_245_);
v_00x634_871_ = lean_uint64_add(v_00x632_869_, v_00x633_870_);
v_00x635_872_ = lean_uint64_land(v_00x631_868_, v_x8_245_);
v_00x636_873_ = lean_uint64_add(v_00x634_871_, v_00x635_872_);
v_00x637_874_ = lean_uint64_shift_right(v_00x628_865_, v_00x10_247_);
v_00x638_875_ = lean_uint64_add(v_00x629_866_, v_00x637_874_);
v_00x639_876_ = lean_uint64_shift_right(v_00x631_868_, v_00x10_247_);
v_00x640_877_ = lean_uint64_add(v_00x638_875_, v_00x639_876_);
v_00x641_878_ = lean_uint64_shift_right(v_00x636_873_, v_00x10_247_);
v_00x642_879_ = lean_uint64_add(v_00x640_877_, v_00x641_878_);
v_00x643_880_ = lean_uint64_land(v_00x630_867_, v_x8_245_);
v_00x644_881_ = lean_uint64_shift_left(v_00x636_873_, v_00x10_247_);
v_00x645_882_ = lean_uint64_add(v_00x643_880_, v_00x644_881_);
v_00x646_883_ = lean_uint64_add(v_00x645_882_, v_00x417_654_);
v_00x647_884_ = lean_uint64_land(v_00x645_882_, v_00x417_654_);
v_00x648_885_ = lean_uint64_lor(v_00x645_882_, v_00x417_654_);
v_00x649_886_ = lean_uint64_complement(v_00x646_883_);
v_00x650_887_ = lean_uint64_land(v_00x648_885_, v_00x649_886_);
v_00x651_888_ = lean_uint64_lor(v_00x647_884_, v_00x650_887_);
v_00x652_889_ = lean_uint64_shift_right(v_00x651_888_, v_00x34_271_);
v_00x653_890_ = lean_uint64_add(v_00x646_883_, v_00x627_864_);
v_00x654_891_ = lean_uint64_land(v_00x646_883_, v_00x627_864_);
v_00x655_892_ = lean_uint64_lor(v_00x646_883_, v_00x627_864_);
v_00x656_893_ = lean_uint64_complement(v_00x653_890_);
v_00x657_894_ = lean_uint64_land(v_00x655_892_, v_00x656_893_);
v_00x658_895_ = lean_uint64_lor(v_00x654_891_, v_00x657_894_);
v_00x659_896_ = lean_uint64_shift_right(v_00x658_895_, v_00x34_271_);
v_00x660_897_ = lean_uint64_add(v_00x642_879_, v_00x652_889_);
v_00x661_898_ = lean_uint64_add(v_00x660_897_, v_00x659_896_);
v_00x662_899_ = lean_uint64_land(v_00x661_898_, v_x8_245_);
v_00x663_900_ = lean_uint64_shift_right(v_00x661_898_, v_00x10_247_);
v_00x664_901_ = lean_uint64_mul(v_00x662_899_, v_00x532_769_);
v_00x665_902_ = lean_uint64_mul(v_00x663_900_, v_00x532_769_);
v_00x666_903_ = lean_uint64_shift_right(v_00x664_901_, v_00x10_247_);
v_00x667_904_ = lean_uint64_land(v_00x662_899_, v_x8_245_);
v_00x668_905_ = lean_uint64_add(v_00x666_903_, v_00x667_904_);
v_00x669_906_ = lean_uint64_land(v_00x665_902_, v_x8_245_);
v_00x670_907_ = lean_uint64_add(v_00x668_905_, v_00x669_906_);
v_00x671_908_ = lean_uint64_shift_right(v_00x662_899_, v_00x10_247_);
v_00x672_909_ = lean_uint64_add(v_00x663_900_, v_00x671_908_);
v_00x673_910_ = lean_uint64_shift_right(v_00x665_902_, v_00x10_247_);
v_00x674_911_ = lean_uint64_add(v_00x672_909_, v_00x673_910_);
v_00x675_912_ = lean_uint64_shift_right(v_00x670_907_, v_00x10_247_);
v_00x676_913_ = lean_uint64_add(v_00x674_911_, v_00x675_912_);
v_00x677_914_ = lean_uint64_land(v_00x664_901_, v_x8_245_);
v_00x678_915_ = lean_uint64_shift_left(v_00x670_907_, v_00x10_247_);
v_00x679_916_ = lean_uint64_add(v_00x677_914_, v_00x678_915_);
v_00x680_917_ = lean_uint64_add(v_00x549_786_, v_00x679_916_);
v_00x681_918_ = lean_uint64_land(v_00x549_786_, v_00x679_916_);
v_00x682_919_ = lean_uint64_lor(v_00x549_786_, v_00x679_916_);
v_00x683_920_ = lean_uint64_complement(v_00x680_917_);
v_00x684_921_ = lean_uint64_land(v_00x682_919_, v_00x683_920_);
v_00x685_922_ = lean_uint64_lor(v_00x681_918_, v_00x684_921_);
v_00x686_923_ = lean_uint64_shift_right(v_00x685_922_, v_00x34_271_);
v_00x687_924_ = lean_uint64_add(v_00x585_822_, v_00x676_913_);
v_00x688_925_ = lean_uint64_add(v_00x687_924_, v_00x686_923_);
v_00x689_926_ = lean_uint64_land(v_00x585_822_, v_00x676_913_);
v_00x690_927_ = lean_uint64_lor(v_00x585_822_, v_00x676_913_);
v_00x691_928_ = lean_uint64_complement(v_00x688_925_);
v_00x692_929_ = lean_uint64_land(v_00x690_927_, v_00x691_928_);
v_00x693_930_ = lean_uint64_lor(v_00x689_926_, v_00x692_929_);
v_00x694_931_ = lean_uint64_shift_right(v_00x693_930_, v_00x34_271_);
v_00x695_932_ = lean_uint64_add(v_00x619_856_, v_00x694_931_);
v_00x696_933_ = lean_uint64_complement(v_00x695_932_);
v_00x697_934_ = lean_uint64_land(v_00x619_856_, v_00x696_933_);
v_00x698_935_ = lean_uint64_shift_right(v_00x697_934_, v_00x34_271_);
v_00x699_936_ = lean_uint64_add(v_00x653_890_, v_00x698_935_);
v_00x700_937_ = lean_uint64_complement(v_00x699_936_);
v_00x701_938_ = lean_uint64_land(v_00x653_890_, v_00x700_937_);
v_00x702_939_ = lean_uint64_shift_right(v_00x701_938_, v_00x34_271_);
v_00x703_940_ = 4294968273ULL;
v_00x704_941_ = 0ULL;
v_00x705_942_ = lean_uint64_sub(v_00x704_941_, v_00x702_939_);
v_00x706_943_ = lean_uint64_land(v_00x703_940_, v_00x705_942_);
v_00x707_944_ = lean_uint64_add(v_00x680_917_, v_00x706_943_);
v_00x708_945_ = lean_uint64_land(v_00x680_917_, v_00x706_943_);
v_00x709_946_ = lean_uint64_lor(v_00x680_917_, v_00x706_943_);
v_00x710_947_ = lean_uint64_complement(v_00x707_944_);
v_00x711_948_ = lean_uint64_land(v_00x709_946_, v_00x710_947_);
v_00x712_949_ = lean_uint64_lor(v_00x708_945_, v_00x711_948_);
v_00x713_950_ = lean_uint64_shift_right(v_00x712_949_, v_00x34_271_);
v_00x714_951_ = lean_uint64_add(v_00x688_925_, v_00x713_950_);
v_00x715_952_ = lean_uint64_complement(v_00x714_951_);
v_00x716_953_ = lean_uint64_land(v_00x688_925_, v_00x715_952_);
v_00x717_954_ = lean_uint64_shift_right(v_00x716_953_, v_00x34_271_);
v_00x718_955_ = lean_uint64_add(v_00x695_932_, v_00x717_954_);
v_00x719_956_ = lean_uint64_complement(v_00x718_955_);
v_00x720_957_ = lean_uint64_land(v_00x695_932_, v_00x719_956_);
v_00x721_958_ = lean_uint64_shift_right(v_00x720_957_, v_00x34_271_);
v_00x722_959_ = lean_uint64_add(v_00x699_936_, v_00x721_958_);
v_00x723_960_ = lean_uint64_add(v_00x707_944_, v_00x703_940_);
v_00x724_961_ = lean_uint64_land(v_00x707_944_, v_00x703_940_);
v_00x725_962_ = lean_uint64_lor(v_00x707_944_, v_00x703_940_);
v_00x726_963_ = lean_uint64_complement(v_00x723_960_);
v_00x727_964_ = lean_uint64_land(v_00x725_962_, v_00x726_963_);
v_00x728_965_ = lean_uint64_lor(v_00x724_961_, v_00x727_964_);
v_00x729_966_ = lean_uint64_shift_right(v_00x728_965_, v_00x34_271_);
v_00x730_967_ = lean_uint64_add(v_00x714_951_, v_00x729_966_);
v_00x731_968_ = lean_uint64_complement(v_00x730_967_);
v_00x732_969_ = lean_uint64_land(v_00x714_951_, v_00x731_968_);
v_00x733_970_ = lean_uint64_shift_right(v_00x732_969_, v_00x34_271_);
v_00x734_971_ = lean_uint64_add(v_00x718_955_, v_00x733_970_);
v_00x735_972_ = lean_uint64_complement(v_00x734_971_);
v_00x736_973_ = lean_uint64_land(v_00x718_955_, v_00x735_972_);
v_00x737_974_ = lean_uint64_shift_right(v_00x736_973_, v_00x34_271_);
v_00x738_975_ = lean_uint64_add(v_00x722_959_, v_00x737_974_);
v_00x739_976_ = lean_uint64_complement(v_00x738_975_);
v_00x740_977_ = lean_uint64_land(v_00x722_959_, v_00x739_976_);
v_00x741_978_ = lean_uint64_shift_right(v_00x740_977_, v_00x34_271_);
v_00x742_979_ = lean_uint64_sub(v_00x704_941_, v_00x741_978_);
v_00x743_980_ = lean_uint64_land(v_00x723_960_, v_00x742_979_);
v_00x744_981_ = lean_uint64_complement(v_00x742_979_);
v_00x745_982_ = lean_uint64_land(v_00x707_944_, v_00x744_981_);
v_00x746_983_ = lean_uint64_lor(v_00x743_980_, v_00x745_982_);
v_00x747_984_ = lean_uint64_land(v_00x730_967_, v_00x742_979_);
v_00x748_985_ = lean_uint64_land(v_00x714_951_, v_00x744_981_);
v_00x749_986_ = lean_uint64_lor(v_00x747_984_, v_00x748_985_);
v_00x750_987_ = lean_uint64_land(v_00x734_971_, v_00x742_979_);
v_00x751_988_ = lean_uint64_land(v_00x718_955_, v_00x744_981_);
v_00x752_989_ = lean_uint64_lor(v_00x750_987_, v_00x751_988_);
v_00x753_990_ = lean_uint64_land(v_00x738_975_, v_00x742_979_);
v_00x754_991_ = lean_uint64_land(v_00x722_959_, v_00x744_981_);
v_00x755_992_ = lean_uint64_lor(v_00x753_990_, v_00x754_991_);
if (v_isShared_244_ == 0)
{
v___x_994_ = v___x_243_;
goto v_reusejp_993_;
}
else
{
lean_object* v_reuseFailAlloc_995_; 
v_reuseFailAlloc_995_ = lean_alloc_ctor(0, 0, 32);
v___x_994_ = v_reuseFailAlloc_995_;
goto v_reusejp_993_;
}
v_reusejp_993_:
{
lean_ctor_set_uint64(v___x_994_, 0, v_00x746_983_);
lean_ctor_set_uint64(v___x_994_, 8, v_00x749_986_);
lean_ctor_set_uint64(v___x_994_, 16, v_00x752_989_);
lean_ctor_set_uint64(v___x_994_, 24, v_00x755_992_);
return v___x_994_;
}
}
}
}
LEAN_EXPORT lean_object* l_RoundTripC_feMul__c__p2___boxed(lean_object* v_a_997_, lean_object* v_b_998_){
_start:
{
lean_object* v_res_999_; 
v_res_999_ = l_RoundTripC_feMul__c__p2(v_a_997_, v_b_998_);
lean_dec_ref(v_a_997_);
return v_res_999_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_siloasm_SecpCt_Field(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Pass2(uint8_t builtin) {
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
