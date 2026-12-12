//! Precomputed affine Niels coordinates for the Solidus416 generator.

use super::{AffineNiels, FieldElement};

// Entry [c][m] sums a positive top tooth [2^(84*c + 70)]G
// and five signed teeth [2^(84*c + 14*t)]G, positive for set bits of m.
// Coordinates are canonical radix-2^52 limbs, with k_xy = 44875*x*y.
#[rustfmt::skip]
pub(super) static BASEPOINT_COMB: [[AffineNiels; 32]; 5] = [
    [
        AffineNiels {
            x: FieldElement([
                0xb_b9b2_b483_4999, 0xb_f033_6017_ab0d, 0x2_1622_e8bd_df3d, 0x6_4080_e9da_8a1b,
                0x3_3277_e3b9_3d74, 0x8_548d_686f_1ff9, 0x7_79dc_fddb_a157, 0xd_e59b_213d_d992,
            ]),
            y: FieldElement([
                0xb_1bd0_5845_5ae5, 0xa_514b_c189_62ba, 0x0_4958_bea4_6ba1, 0xb_41fb_9c07_5d28,
                0xf_3c4a_af95_5470, 0x2_e764_cc73_6351, 0x5_b9ce_0c46_3a77, 0x2_a153_421d_6050,
            ]),
            k_xy: FieldElement([
                0xe_9bf3_f6bb_a69c, 0x1_208f_d6d4_eef0, 0xd_f2ce_0b82_cc9c, 0x5_7317_55a1_8b24,
                0x3_4b13_5f86_4651, 0xc_6c3b_261b_a1a1, 0x6_0a6f_62ce_2364, 0xb_280a_0ad3_f610,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xe_0223_73d1_c7bb, 0xd_1be4_3962_7bc1, 0x2_128c_5cf1_1bbd, 0xb_a4c1_142c_362d,
                0x6_af23_72bf_d139, 0xd_84b3_6318_9cac, 0xa_5c2b_ef78_fe35, 0xb_e53d_ed40_d1c8,
            ]),
            y: FieldElement([
                0xd_0477_ed6f_deed, 0xa_37e6_5e98_2053, 0x4_b0e4_edd0_82c2, 0xa_e4d4_9b55_4a3b,
                0x7_3d5b_ba9f_5ebc, 0x8_a687_c0b4_ecbe, 0xe_ac4c_3269_625b, 0xf_dc94_4bfe_0bbc,
            ]),
            k_xy: FieldElement([
                0x3_53cf_5473_8d08, 0x3_66f0_9910_c975, 0xa_9be4_9c8b_8f10, 0x1_af8e_aa45_8896,
                0x8_eecb_84f9_f2e2, 0x2_8abb_5457_7f5b, 0x2_4599_a1bf_04e0, 0x2_34dc_03d7_e2c0,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x4_042a_32a5_5553, 0x3_4f5f_37a8_01fb, 0x1_e79f_d8e5_4aeb, 0xc_ed50_5a32_4003,
                0xe_7634_9a79_4d70, 0x5_bd63_8086_c6f8, 0xb_7200_37f8_fc79, 0x9_bd89_5d1a_d2f9,
            ]),
            y: FieldElement([
                0x2_83dc_86aa_83ce, 0x2_4bf3_5ded_1021, 0x1_6fff_e579_adfe, 0xe_0597_eba0_83f4,
                0xb_5b62_2a16_6153, 0x8_70c9_6208_52e5, 0xd_1aa1_8516_7dfe, 0x9_219c_c5a1_3ab4,
            ]),
            k_xy: FieldElement([
                0x1_e5ca_dbba_18f2, 0x0_9b3d_581f_8ac7, 0xd_2715_23a0_0cdb, 0xc_625f_ba60_abc1,
                0x7_18da_de6d_727e, 0xb_8ce8_9281_ad80, 0xf_7e6b_b06c_f377, 0xf_fe69_0340_b961,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x8_5c2d_6449_5945, 0x5_a437_163a_4473, 0x7_f6ba_5108_bc29, 0x0_0e3c_0995_8efa,
                0xb_8d3e_29e5_f4ba, 0x5_4cfd_e5b2_256d, 0x9_14c7_e090_094d, 0x6_c770_172c_f7da,
            ]),
            y: FieldElement([
                0x6_ddcd_033d_ae1a, 0x8_f00f_b807_a884, 0xf_440a_8b9b_d68b, 0xf_eecd_a4c4_d529,
                0xe_0d6a_5c8c_084f, 0xf_adfd_fadb_3108, 0x6_bc68_c459_cb58, 0x4_a96d_f873_e672,
            ]),
            k_xy: FieldElement([
                0xa_9886_1411_5b58, 0xc_f57f_ea79_5e2e, 0xf_160e_e7d5_b2e4, 0xb_b93e_15dc_e1cb,
                0x8_cd61_ad05_88a1, 0x5_578e_56b9_0fc9, 0x1_2797_10f3_0d3e, 0xa_d661_59a4_b5ec,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x3_5fb0_6dff_fe95, 0xe_2554_d9b1_c062, 0xd_1d1b_2232_ffbd, 0x8_088c_2ab2_c63a,
                0xe_bc86_1831_27c9, 0xa_2e15_deab_c7b3, 0x7_2406_23d2_d072, 0x5_a52a_5a16_ce8b,
            ]),
            y: FieldElement([
                0x6_00c7_28b7_971d, 0x3_5de5_f0bd_b6e5, 0xe_8063_4658_7e1f, 0xa_ded8_e7e5_cb18,
                0x1_dd42_99de_1941, 0x5_74e0_6895_1a80, 0x2_cc78_1a37_0007, 0xb_c567_909d_a340,
            ]),
            k_xy: FieldElement([
                0x9_b110_6f9e_8c71, 0xd_6791_c242_b444, 0xc_8890_c290_edff, 0x9_5fa2_ad5c_9b05,
                0x1_eecb_b9bd_d3bd, 0xf_e30e_5f39_f978, 0xf_f306_e98f_ea2b, 0x3_bd1f_7171_e75d,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x8_6fc7_aa1e_8e4a, 0x3_9ca1_7711_34bd, 0xf_7344_0593_0ddb, 0xb_65bc_f02d_b8ce,
                0x9_eae9_a1bf_635a, 0x6_4ce6_2de3_f1b5, 0xe_ff50_373d_e360, 0xd_c8ab_89e6_bb02,
            ]),
            y: FieldElement([
                0x8_e3a5_40aa_c783, 0xc_5783_64f5_57d4, 0x8_1538_72ae_70ba, 0xf_e45d_ba86_16da,
                0x9_2d8f_3c13_ccd2, 0xd_e251_491f_d8f2, 0x8_3c3f_f7a7_73b4, 0x0_01fc_411e_a879,
            ]),
            k_xy: FieldElement([
                0xd_93a8_2b06_65ef, 0x2_de86_36c1_f703, 0x4_48f2_18a7_a559, 0xf_a92b_165a_87aa,
                0x2_a097_0655_baef, 0x7_480d_b5c0_a1d8, 0xe_b31f_7b65_a0bc, 0x5_2d5c_dcdb_8769,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xb_d598_f031_3617, 0x0_aae0_d95c_b404, 0x4_f33d_c567_16db, 0xd_9379_7128_132c,
                0x2_45d2_6552_02ea, 0x8_2bbc_a9a0_95fb, 0x9_d8c9_5ad1_c156, 0xe_5561_2d20_27d6,
            ]),
            y: FieldElement([
                0x1_9841_ba22_4c5f, 0x9_7e6c_65e3_57d2, 0x1_a936_e94f_4e18, 0x9_748d_6d94_7c1e,
                0xa_3f03_f53f_5905, 0xa_e46b_a6ab_e6ef, 0xa_3b5d_3498_c740, 0x3_c25f_7e21_2038,
            ]),
            k_xy: FieldElement([
                0x1_19e3_1e4d_de95, 0x7_f57b_29e1_fa0e, 0xf_2c7e_08f7_cb68, 0xd_dcac_13bb_f8bc,
                0xd_847f_b64e_2fd9, 0xc_b33b_785d_c42f, 0x6_a8ff_ecaf_d63b, 0x7_60c8_9435_dad7,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x9_6243_8000_5559, 0xa_ea2d_eccc_4837, 0x0_809f_ab01_f834, 0xe_2a33_1d8a_371d,
                0xc_8fb4_da04_f68a, 0x0_83d2_cd4b_7491, 0x3_a829_fad5_1dfa, 0x1_7214_0416_53df,
            ]),
            y: FieldElement([
                0x4_decb_c13d_6887, 0x1_2405_0de2_b519, 0xe_f18c_f8b6_469f, 0x0_0ff9_3bc9_82eb,
                0xb_88c5_b1eb_09d1, 0xa_d8dc_798e_3596, 0x4_155e_77aa_05d8, 0xc_86d0_e7f1_4bdb,
            ]),
            k_xy: FieldElement([
                0x8_e5d7_0534_1424, 0x9_56c9_f142_76f5, 0xd_c27f_5024_69ab, 0xa_4b11_a439_324b,
                0xc_2b2c_c0fc_d824, 0xd_7762_3517_978d, 0x3_f605_8405_1392, 0x2_7533_ac96_4718,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xf_1c56_dbc5_a091, 0x2_9da0_fff0_39e3, 0xa_9e17_f54a_dedc, 0xa_9d91_5155_edfb,
                0x5_bd7d_24d3_011b, 0x0_499a_1f48_7164, 0x9_15c8_d4f4_0ddb, 0x5_125d_f81c_b473,
            ]),
            y: FieldElement([
                0xe_0a7f_ea90_8944, 0x7_4bf4_9901_e715, 0x0_113e_8ce5_bcbd, 0x9_208c_77eb_9949,
                0x9_bb2d_6a31_312d, 0x6_adb6_5f92_d6c0, 0x5_a0d3_3fb8_3934, 0x9_75b5_bc5c_3eb1,
            ]),
            k_xy: FieldElement([
                0xf_c16d_d95f_a956, 0x6_5248_e6c6_2179, 0x6_fe47_617f_0861, 0xc_38ef_3cd4_3059,
                0xf_c61b_c9d2_d74c, 0x6_9c2e_23fe_0a94, 0x3_0b58_7636_57a7, 0x8_67da_e3ca_c802,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x1_21f9_d82b_6807, 0xe_0647_f7ac_220c, 0x6_e482_dbbf_bbc8, 0x8_1b81_2494_997d,
                0xb_388a_b8d0_2ced, 0xc_af97_a11c_9514, 0x1_6b03_5de4_166e, 0xe_d4f8_f79b_2238,
            ]),
            y: FieldElement([
                0x9_b1e1_43f6_49a0, 0x1_0627_bdee_982a, 0xc_fde3_19e5_3e69, 0x3_9b5f_9cc3_0ca2,
                0xa_dd41_35f1_bb77, 0x5_82e4_af81_45e8, 0xa_145e_9f87_4a1c, 0x2_7349_20b4_311f,
            ]),
            k_xy: FieldElement([
                0x5_7273_d165_97ff, 0x2_353b_9012_2fd3, 0x4_5812_1c7f_ba8f, 0xf_3ba3_9930_e5ee,
                0x5_ffc9_7a45_4f9c, 0x3_31be_d8c7_0099, 0x8_cc48_3891_35d8, 0x7_0fd4_0e10_eb36,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xd_31c1_7790_8181, 0xe_acc1_7a52_e731, 0x8_466a_4f14_6f4a, 0x3_8c70_5480_2209,
                0xa_4b46_52d7_61c4, 0x6_1da2_1c99_2156, 0x1_f470_5b6d_66c2, 0x5_5b4a_3e23_5d5f,
            ]),
            y: FieldElement([
                0x0_f6e5_e16e_e14d, 0x2_a9ec_25f9_1c2c, 0xf_3a23_77ad_e0ab, 0x3_cf59_6ed5_d695,
                0xb_7f93_a495_ca2e, 0x6_6873_ca2a_6560, 0x0_a15a_9e28_c409, 0x0_95a0_aa07_7a6c,
            ]),
            k_xy: FieldElement([
                0xa_7364_ba14_bdf0, 0xd_5f5c_fac6_9bf6, 0x0_828a_7d9b_cf90, 0xb_e9cd_e2fa_4327,
                0xe_f2a0_22d6_867a, 0xb_6ca6_22c1_efdf, 0x3_4251_3936_92fb, 0xc_6578_53b4_55ce,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x1_0d84_c55c_fed4, 0xe_b6b9_9aa2_f811, 0x1_d975_8cde_20c9, 0x2_9d66_80bf_1341,
                0xb_88c4_6026_5bf6, 0x1_8b0e_555a_f628, 0x1_b592_a185_4a29, 0x3_4c17_f255_5eef,
            ]),
            y: FieldElement([
                0x2_7191_6a98_f932, 0xa_09e4_fdb3_6543, 0x0_52d5_e500_f038, 0x3_c08e_e743_6636,
                0xa_6aff_6389_ecfc, 0x7_d198_e912_f414, 0xb_1d37_3603_6357, 0x2_d0f1_e036_ed75,
            ]),
            k_xy: FieldElement([
                0x9_8f87_f173_03e4, 0xa_500f_e7c1_32b5, 0xe_407b_848a_9125, 0x7_e9b8_856f_e475,
                0xa_521f_cea5_5153, 0x3_fe0b_56a4_1e51, 0x4_d82a_8c16_1938, 0xe_b0c9_cf51_9951,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xf_78cf_7c31_4c08, 0xd_d5c7_5112_8750, 0x9_3a33_f88a_dc6a, 0xe_d664_05b1_d034,
                0xb_2cda_00a2_a568, 0x3_4cc6_6d3f_931d, 0x4_0e0a_e4ec_e76d, 0x0_f542_197f_73b4,
            ]),
            y: FieldElement([
                0x3_81db_0a3b_456f, 0xb_bd4a_1860_80d7, 0x1_91ec_f4ca_3379, 0x2_1421_db5b_9ca3,
                0x0_3317_66f5_e0a3, 0x3_ed25_99e3_7a86, 0x1_a7f0_789d_947e, 0x6_d061_001d_ba23,
            ]),
            k_xy: FieldElement([
                0x0_c74f_7da8_9200, 0xf_8b12_b5aa_1096, 0x5_b700_e3cf_6054, 0x7_b21a_d02e_266c,
                0x8_28ed_216f_6c49, 0x0_33df_105c_08c4, 0xb_f9e0_acdd_5827, 0x3_d4f0_98bd_ea33,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x4_ff39_bdf6_d73f, 0x9_031b_2b4b_f25c, 0xb_1b12_945f_d87c, 0xe_4b3a_0568_e5e2,
                0x8_1244_0b3e_8287, 0xd_5cb2_a4e2_88ec, 0xf_8ecb_bd59_bed6, 0x3_7fb8_2f25_b322,
            ]),
            y: FieldElement([
                0x1_ca9e_fd5c_1896, 0x9_6743_51ca_6cf0, 0xf_2f25_55ea_2fa8, 0xb_aa23_c574_81d7,
                0x2_9176_fab9_ac1e, 0x9_7051_5fbb_1c06, 0xd_5b33_88ff_fa0b, 0xf_8b74_97b4_1e58,
            ]),
            k_xy: FieldElement([
                0xc_3bd3_6713_619c, 0x3_a12a_b219_8044, 0x0_df76_b92c_0ab6, 0x2_588e_2891_2886,
                0xb_0ea8_23c8_da15, 0x5_dfb3_784d_d64d, 0xb_f72e_f9be_3d9d, 0xe_33c8_61e7_06a7,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xc_3cf3_9f51_8322, 0x1_8236_f675_2989, 0x8_8937_2afb_40e6, 0x4_98db_a414_fe62,
                0x4_9313_a0e1_0817, 0x0_617e_2cff_5071, 0x2_9754_ca2b_5f4d, 0x3_0419_7d7c_247b,
            ]),
            y: FieldElement([
                0x9_bbc3_66f9_b95b, 0x7_5de0_ec61_8fe1, 0xd_6bdc_f2ae_33a9, 0x8_16e7_0aca_0d2e,
                0xb_5bb5_2aa8_1053, 0x8_206b_4495_cb7c, 0x8_9a93_8da2_0421, 0xf_448d_c73a_8a26,
            ]),
            k_xy: FieldElement([
                0xb_e67e_1036_a9d0, 0x2_e804_8ec2_bf82, 0x9_514f_b3e8_4040, 0xe_7d71_cd69_7f59,
                0xc_aa65_5ecf_1b35, 0xa_709c_d47c_57c1, 0x0_086e_10bd_b83e, 0xa_9307_d77c_df79,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xe_944a_5d6f_e4f4, 0x2_3fd8_1ca4_af84, 0xe_8e0d_b2d2_8ef1, 0xf_310b_a450_cb23,
                0x8_17f9_887f_cbf1, 0xc_f87a_d30a_ebf8, 0x2_0731_0116_6176, 0xe_10d0_2334_88ec,
            ]),
            y: FieldElement([
                0x1_4d74_a824_703e, 0xe_d3e7_bc26_70f8, 0x1_067f_1b5a_b2bd, 0xa_331a_e8aa_80ff,
                0xd_de0d_e2b5_aec5, 0x7_4768_f845_59f7, 0x3_0998_7a4c_8ee0, 0x7_4ad5_d2eb_4cf1,
            ]),
            k_xy: FieldElement([
                0xd_9817_6d3f_680c, 0x0_f224_a282_cacb, 0x1_ede1_1794_1c80, 0x7_8dc4_321a_e7f2,
                0x6_e1e9_1a89_743c, 0x8_5956_db1d_599c, 0xa_06cb_1211_eb33, 0xe_0146_d872_da0c,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x8_9de0_63bb_a08b, 0x4_9782_103d_2af2, 0x9_8e5e_158b_b2f0, 0x7_4464_a69f_72fd,
                0x0_4399_2f65_371e, 0x8_8a62_5d3f_944f, 0x4_475c_540d_3376, 0xf_b8e3_f0ae_bf6d,
            ]),
            y: FieldElement([
                0x9_6fca_efe1_71a7, 0x0_bf99_9c24_2cc1, 0x8_eb31_2b54_2706, 0xe_8867_9df2_f53c,
                0x3_c722_efc9_b54e, 0xd_4ef1_47d8_3aeb, 0xb_bea9_12c3_e3d7, 0x5_c9ff_3c68_94f0,
            ]),
            k_xy: FieldElement([
                0x9_2e6c_9b4f_cc9d, 0x1_ee96_0ab0_fec4, 0x5_8c31_30a6_6d3f, 0x0_4d41_3776_9ea0,
                0x3_94f2_77f3_6e55, 0xe_bb66_f751_5e71, 0xf_64cc_cf07_18de, 0x8_64a8_e6ea_2886,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x6_c116_2f3a_265c, 0x4_4802_8e29_138d, 0xf_de51_b1ac_970c, 0xe_fffc_b432_704e,
                0x2_e33d_c9a7_e54b, 0xa_c1bb_eed0_cbad, 0x7_cb38_d52c_a6b1, 0x9_a34e_e647_3e61,
            ]),
            y: FieldElement([
                0xb_6887_c7f8_93c8, 0xd_479f_cfdf_e0b9, 0xa_cd11_f715_4f4b, 0x7_9f27_8ffc_a555,
                0x3_9316_7252_768a, 0x2_8253_35af_9c66, 0x9_3253_cc8b_18dc, 0x1_562b_d78d_a4aa,
            ]),
            k_xy: FieldElement([
                0x2_f25b_859d_f238, 0x3_ed4d_3d61_490d, 0x9_1a9f_0fc1_c3dc, 0x6_3b04_c8ad_e2dc,
                0x1_68e3_74be_d1f8, 0x9_f51d_bb9c_cefb, 0x6_3da6_8490_bfc3, 0xc_03ed_1f3e_17b7,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x7_4729_04e5_63fa, 0x8_5969_a884_8ca8, 0x5_22c3_3bc0_3e96, 0xc_a958_6f47_e969,
                0x3_42ac_5a18_f955, 0x2_286b_fe6d_29f7, 0x0_8cb0_3b2c_da91, 0xe_93ae_35ce_fff6,
            ]),
            y: FieldElement([
                0x4_a476_0480_5c31, 0xf_0288_a1f6_cacc, 0x3_ea38_a179_20b8, 0x1_59ad_d7e5_15d1,
                0xa_c813_a7d5_02aa, 0x3_f073_cdf5_8221, 0xd_c9cf_e953_74e8, 0x7_27cb_9279_c4af,
            ]),
            k_xy: FieldElement([
                0xf_a13b_0807_e73c, 0x7_96c9_1b53_b3c5, 0xa_3081_9ad0_f5e6, 0x9_4a6a_96af_5261,
                0x4_3733_8faa_b488, 0x7_0376_c353_f4c8, 0x3_92bb_0411_e9ee, 0x0_15b3_e49b_0c51,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x6_819c_d21c_738b, 0x3_f7d0_a22c_44e2, 0x8_66e5_4548_82a3, 0xd_c079_e9e1_6cef,
                0x9_ef86_26fb_f118, 0x9_a91a_e77b_dbea, 0xe_69bd_1743_d2c7, 0xe_068d_315f_dfe9,
            ]),
            y: FieldElement([
                0xc_bf4d_da17_c15d, 0xb_1215_d581_bda3, 0x8_5232_46b0_7b68, 0xa_8254_8f5c_2b05,
                0x6_c5fc_2751_8937, 0x5_c8cb_9ab8_1861, 0x4_2a9d_e2b4_cadb, 0x9_7251_cfdf_db13,
            ]),
            k_xy: FieldElement([
                0x9_be23_0314_e017, 0x6_5190_932f_6a3a, 0x7_0875_ad68_c477, 0x3_e707_d3c6_e273,
                0xf_7ad4_7867_8d9c, 0xb_7191_d882_50de, 0x0_7cb0_2c64_b5ae, 0x5_8372_c6a4_1a6d,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x6_3567_bc35_06b9, 0x6_79bf_3ec8_3369, 0xa_2740_1f3d_cd68, 0x0_6745_7e7b_8374,
                0x4_f41e_8b18_1acb, 0x7_d4a5_e6b0_840e, 0x1_642b_3469_1d91, 0xc_00f1_b07c_435e,
            ]),
            y: FieldElement([
                0x7_8997_ee53_96ae, 0x4_18f2_9573_1feb, 0x6_e4c4_f20a_0eca, 0xd_77fc_629e_2c46,
                0xe_d21c_dfd3_7242, 0xa_5f69_d2bf_4713, 0x7_e7c3_2388_f001, 0x5_f466_ccc5_d84e,
            ]),
            k_xy: FieldElement([
                0xd_3205_4a88_c37e, 0x3_1b44_841d_df6b, 0xc_5532_7a3b_c3f9, 0x5_21b7_1300_9eb4,
                0xd_1079_cc90_c15d, 0x9_d2d4_b4ac_f8e0, 0x4_0620_a5ec_12ef, 0x0_51f2_c3fe_40cc,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x5_256e_21b8_f365, 0x5_6b8e_8107_ae54, 0xf_09d4_f5ea_7781, 0x7_879f_d063_c745,
                0x7_28cb_b872_671c, 0xc_01cc_4308_7c43, 0x3_bd0c_fe8d_faac, 0x6_6aff_30fa_ffb9,
            ]),
            y: FieldElement([
                0x5_5f14_6876_a1dc, 0xb_f69d_d4b4_11ec, 0x4_3f08_6610_e90e, 0x5_2b42_f54b_56ab,
                0xb_e748_baae_1d08, 0x3_a8da_cb8d_36b3, 0xe_8596_552f_ea1c, 0xb_de74_863f_9b47,
            ]),
            k_xy: FieldElement([
                0xe_3c0e_b5ce_c220, 0xc_23be_8672_4c57, 0x5_c230_e5cd_ca72, 0xd_b97a_9965_7a33,
                0x0_84b3_5423_b552, 0x4_12f0_b5c6_e745, 0x0_b44b_b1b8_b291, 0xb_182f_7d11_900e,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xe_fafd_400b_c481, 0x0_5ee4_645b_7824, 0x1_24e0_40fb_1f4a, 0xd_012d_396a_615e,
                0x0_6823_0244_9516, 0xe_4eb0_6456_d8df, 0x6_6f23_d2b0_ca59, 0x2_3715_9677_3aed,
            ]),
            y: FieldElement([
                0x7_3bd5_4a94_d99b, 0x9_a774_c0aa_a7af, 0x3_ce37_553d_250b, 0xb_7eb7_7521_ac6c,
                0x0_661c_e969_fc41, 0xe_b673_f594_a7e6, 0x5_a541_ca9f_7989, 0xb_f738_fd89_83b6,
            ]),
            k_xy: FieldElement([
                0x6_5b59_3305_7876, 0xe_e840_b2d9_041d, 0x2_b639_41ad_6d05, 0xe_ce83_cdd6_fe0d,
                0x9_07fc_7cd2_8bab, 0xa_5348_b38a_81a2, 0x7_35aa_782d_0d7b, 0xa_5433_8372_d886,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xf_c5eb_5985_d274, 0xd_467e_5661_a855, 0x7_d73b_c667_95cd, 0xe_3c89_9298_05d4,
                0x3_ff7f_3baf_1dc4, 0x8_8a30_473e_d20a, 0x3_26dc_1feb_ca45, 0xe_72af_eaf1_d235,
            ]),
            y: FieldElement([
                0xb_6b0a_41ba_d7f5, 0x6_0b48_4154_bd6e, 0x8_4ac7_d382_18bc, 0xf_6d67_700a_c98a,
                0x9_3877_d806_3c95, 0x7_6d63_e168_09db, 0x2_941a_79a5_6b2f, 0x0_e819_9e90_296b,
            ]),
            k_xy: FieldElement([
                0x0_ab4f_2ff1_103a, 0xb_e747_64dd_654a, 0x8_b7c7_b47c_8e5c, 0xc_9038_c840_d2e9,
                0x5_e02c_7fe7_d113, 0x4_594d_cde7_d1d2, 0x3_dac6_3117_9168, 0xc_646a_9451_c0a3,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x6_1717_9a5d_672f, 0x2_0d6c_7162_3fcf, 0x5_75d9_6b24_480c, 0xe_4545_deb9_0c27,
                0x7_b711_1b16_43fe, 0x2_c8eb_04b1_7593, 0x5_b339_3bfd_57bf, 0x6_13b8_6c8f_af42,
            ]),
            y: FieldElement([
                0xb_3b1c_9614_9d8c, 0x5_2557_ce14_4b55, 0x2_74bb_42d9_9713, 0xc_a98c_6fff_31e1,
                0xf_f43f_8b67_e28c, 0xd_f4dd_0465_ae4f, 0x0_855e_5832_ffef, 0xf_fb1f_8288_c86d,
            ]),
            k_xy: FieldElement([
                0x3_995b_8145_ba48, 0x4_7134_018f_21f8, 0x0_6560_0462_1ec0, 0x2_8561_d123_70cf,
                0x4_6b5c_aa29_841f, 0xc_79dd_6740_f43d, 0x2_2ceb_8b93_007d, 0x5_167f_57ee_82ef,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x3_dc95_09e8_8515, 0xe_dd6a_cd8d_2d4d, 0x4_0721_4716_d62d, 0xa_70c8_78d4_ac5e,
                0xb_7e7c_11d8_19c1, 0x7_37ce_edb4_e6ec, 0x5_4068_43f6_d076, 0x6_ceb0_ef76_36e9,
            ]),
            y: FieldElement([
                0xa_dff1_cdc6_2ea6, 0xe_1847_4302_8a58, 0xf_bc4d_ce2c_b6b7, 0x6_feee_f6cf_8326,
                0x4_86cf_5d68_4f38, 0x2_075f_bd9f_dd8c, 0x4_dd03_b82a_1d81, 0xe_bdf4_8e7d_3b26,
            ]),
            k_xy: FieldElement([
                0x8_5173_eb92_b17f, 0x5_5d4c_97b7_1be4, 0x9_8d23_9cbf_0a44, 0x4_0cdd_866f_bd1d,
                0xf_2666_c174_3c98, 0x4_d993_2cc1_e3d9, 0x5_b86c_6780_1d14, 0x2_dd3d_5e09_4c0a,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xe_c8bf_47d6_bff2, 0x5_5057_9795_576c, 0x0_d602_b34e_2078, 0xb_5c92_7697_da33,
                0x4_ffca_99bf_7279, 0x0_a51b_0f7d_28e3, 0x4_3a3b_2950_b468, 0x5_f457_16b7_8270,
            ]),
            y: FieldElement([
                0x5_1e33_5475_bcce, 0x5_6143_aae9_5249, 0x7_7a64_a7c2_cdd8, 0x9_911b_dba1_9cdf,
                0x4_b183_5175_ba60, 0x4_3703_2550_6ab1, 0x0_83fc_de94_9867, 0x6_9d59_c045_887f,
            ]),
            k_xy: FieldElement([
                0x7_6bfe_a6a7_fe38, 0x5_64b4_31fc_f973, 0xa_7ddf_cd13_9df3, 0x0_d33d_e8c3_d99f,
                0x7_746c_59c5_0e5a, 0x9_fd6b_c203_3479, 0x2_bf62_785d_1d21, 0x9_1563_1be0_a684,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xb_7337_7d59_41e8, 0x4_44b1_5c0e_42d1, 0x4_d337_0171_06f0, 0x3_9a98_0e74_2afb,
                0x3_f6f7_4637_e0c1, 0xc_2a27_fa9e_5a60, 0x2_f342_b8b5_4ab2, 0x6_fe8d_8e05_88a0,
            ]),
            y: FieldElement([
                0xd_4f46_3327_1551, 0x0_bf91_5e8f_a536, 0x1_0de2_891b_86f7, 0xf_51ef_0e37_42e0,
                0xb_15bb_d5d4_daf6, 0x1_c243_0be5_aaff, 0xf_f7e0_0f1b_b8ae, 0xa_e2b2_1ee7_0e61,
            ]),
            k_xy: FieldElement([
                0x2_c97d_0d6b_433a, 0x8_6ffb_7e54_4b56, 0xf_d47d_97b1_724a, 0x5_3531_342c_48be,
                0x3_2e30_ea29_15d7, 0x8_ec56_c8b4_0246, 0x9_2291_edb5_f9f3, 0x7_5fc7_78fd_731b,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xf_b285_3cde_0fed, 0x2_3cb0_f545_44d8, 0xf_9035_bf96_4454, 0x3_0a75_5f0f_5832,
                0xa_c147_b104_7607, 0x8_5a84_bd34_1377, 0xb_1f7e_b20e_15c7, 0x6_0432_c235_a5d2,
            ]),
            y: FieldElement([
                0xb_f1f7_d9ae_9a7f, 0xe_be95_3890_592e, 0x1_0532_a7bc_24e6, 0x6_1c9e_93da_c261,
                0x9_7bba_623c_f66d, 0x0_4564_4ebf_32d8, 0x2_673b_9b0c_959d, 0xa_ac43_0310_2d0c,
            ]),
            k_xy: FieldElement([
                0x2_5fe8_63c4_084a, 0xb_ffae_e4c1_9cc7, 0xf_5b2c_2988_9008, 0x0_19b6_562b_ad4f,
                0xf_6017_9a2d_2733, 0xd_632a_b878_c443, 0xf_0055_1383_e97a, 0x1_cda2_9819_e58a,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xc_e369_525a_3bbc, 0x2_8838_dade_1e7e, 0x0_f50a_9e21_ca3d, 0x7_ff1f_ae0f_80e2,
                0xf_f468_8e18_ae16, 0x7_bcd6_65af_56f6, 0x7_2b21_513f_54d1, 0x9_56aa_9137_2f74,
            ]),
            y: FieldElement([
                0xb_7a92_5cb0_4640, 0x0_720a_e942_ab1c, 0x5_b9d5_1c79_b577, 0x4_6c5d_e260_ac6b,
                0xb_439b_cdfe_8914, 0xf_5b54_6506_500b, 0x4_9336_7ed7_a33d, 0x4_d1b1_b6e0_8abc,
            ]),
            k_xy: FieldElement([
                0xd_13c2_457e_bc81, 0xc_c3c1_89dd_95eb, 0x7_4d5c_9a74_d57a, 0xa_2b34_b22a_c575,
                0xe_d015_d45f_ed5f, 0xb_20f4_9cf9_e155, 0x9_225c_d608_b1a5, 0x2_1989_1e01_e844,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x3_74a0_1556_0e40, 0x8_40f0_18bb_a675, 0xa_d337_3f32_4677, 0x7_d81a_5ea3_a515,
                0xd_a0b2_550d_a2a7, 0x4_c740_e428_3443, 0xd_66b2_71e5_568e, 0x0_f320_e2fe_f1e5,
            ]),
            y: FieldElement([
                0x3_efcb_248c_4ac2, 0x0_6dce_b19f_6768, 0xd_d4b2_e32d_40d6, 0xf_2d49_2053_64c9,
                0xa_62c4_ae82_bd3d, 0xc_79fb_f15a_f44b, 0x9_d486_4696_838d, 0x6_c2f5_f86d_cbfb,
            ]),
            k_xy: FieldElement([
                0x0_1596_aca2_efd8, 0x7_149e_16e2_d4e4, 0xb_22f1_d329_905f, 0x9_bf6e_0071_bd18,
                0x7_6efc_cee8_b9dd, 0x8_4d4f_e98c_343e, 0x5_f867_7222_366f, 0x9_09e6_669a_2a1b,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xf_ce19_cfbe_7f78, 0xd_ddca_32c9_d03f, 0x2_09f6_c2a9_9c74, 0xc_abce_f0da_6bfa,
                0xf_0086_3ac1_dc7d, 0xe_d7b6_ec8e_b7be, 0xd_f191_c2c4_1593, 0xb_e8bf_fb89_b85a,
            ]),
            y: FieldElement([
                0x5_b350_2587_4add, 0xe_5b4f_3ded_2f3b, 0x3_beae_2426_2153, 0x2_9051_28d1_3f5d,
                0xf_fae7_67e3_e29e, 0x8_9fb2_c53a_4b5d, 0x4_0f2e_c8ab_7ef3, 0x2_f041_eacb_5b08,
            ]),
            k_xy: FieldElement([
                0x3_d739_1e77_99fa, 0xa_d59f_432d_9117, 0x3_b3eb_4283_3422, 0x7_7b59_b9a0_1662,
                0xa_3e6b_b541_95b9, 0x3_6c11_2967_0d20, 0x2_6ac9_23c9_18d2, 0xe_f3ee_2aff_6196,
            ]),
        },
    ],
    [
        AffineNiels {
            x: FieldElement([
                0x4_0b37_3df4_ddac, 0xc_d0e0_d164_d13e, 0xc_ca95_d388_627c, 0xe_b321_2681_3aaf,
                0x6_59b3_c371_5ef3, 0x5_038b_3e26_469f, 0x8_aca9_16e4_fd57, 0x1_1e42_8561_180e,
            ]),
            y: FieldElement([
                0x8_a365_b0da_ec31, 0xc_0ede_775c_6e18, 0x6_a0c7_c85b_210e, 0xe_1e00_6fd2_2bde,
                0x2_8f3e_61ce_dfc4, 0x5_b124_54cd_b80f, 0x8_8f25_8a15_8b59, 0x4_edeb_cbd7_8411,
            ]),
            k_xy: FieldElement([
                0x3_bd67_77d3_3f58, 0xc_ebae_b982_f3eb, 0x0_db67_b15d_3d26, 0x0_57f2_94de_372f,
                0xe_9029_2760_6a60, 0x5_74a1_2419_93df, 0x8_4a1f_659b_6d47, 0xb_b58e_2ec6_3235,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x1_b83f_fbd9_4bfd, 0x6_0de5_167f_531f, 0xc_5655_cc0e_9218, 0x4_8ed1_c7af_46b1,
                0xd_a676_2808_5a86, 0xb_31ae_9892_df7c, 0x3_2c0d_cd9e_1530, 0xa_d677_7f0c_b91d,
            ]),
            y: FieldElement([
                0x3_aa11_3d5a_b925, 0x9_e9a6_297c_f263, 0x2_6818_ddf9_0617, 0x6_a09a_8e35_c9af,
                0xb_f3f1_9b51_aff5, 0x3_4731_92d2_32e4, 0xd_a48c_b263_8ad4, 0xc_76b5_2787_8671,
            ]),
            k_xy: FieldElement([
                0x3_f166_2a2f_33da, 0x1_3f9e_03c5_b20e, 0xe_09a4_e08b_8506, 0x9_b3c2_db5c_f2f9,
                0x7_40e1_7be2_98f5, 0xe_197f_fea5_baa0, 0x7_6d5a_f222_6234, 0xe_f5b1_fa99_35a8,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x9_2fca_720f_f916, 0xd_9e3a_46c6_b458, 0xa_1cca_4a0d_9f0a, 0x8_f5b8_8483_838f,
                0x3_249e_de4a_061c, 0x7_fe37_ddcf_badc, 0x4_9208_ece3_fc3f, 0x4_433f_10ed_fc32,
            ]),
            y: FieldElement([
                0x3_7c95_cb71_6804, 0x9_2d75_411d_f2c8, 0xf_3597_637b_4ce4, 0xb_ee32_9dfd_b6b4,
                0xf_cf1e_984c_e46a, 0x7_ab99_0d3f_f20d, 0x6_9e8c_a58c_98ee, 0x3_6b9b_8347_5976,
            ]),
            k_xy: FieldElement([
                0xa_c588_0090_8364, 0xd_8a3c_fc3c_f21d, 0x1_8141_d269_4097, 0x5_3212_1540_6bbb,
                0xa_668c_ec7a_24b3, 0x1_23dd_e634_a95c, 0xc_29b9_f19f_24c0, 0x0_3e5f_04e2_dccd,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x9_bd0a_f17a_5903, 0xa_eb36_4c7c_a3ef, 0xc_673a_08db_13e6, 0xa_4c42_2458_69ab,
                0x7_a37a_bae9_f05b, 0x0_f71f_5ff9_0675, 0xd_24b8_21d4_d91a, 0x8_d266_cabd_2a89,
            ]),
            y: FieldElement([
                0x8_a49f_cb25_afff, 0x0_7b6b_9d36_fdab, 0xd_83cf_e75a_113c, 0xd_0d4c_76cf_4b12,
                0x4_567b_4d4a_862b, 0x4_6668_13ef_ea1c, 0xf_2afe_cddd_133f, 0x6_ab94_04e7_8bc9,
            ]),
            k_xy: FieldElement([
                0xc_eadd_b795_e4cc, 0xf_0455_6c3e_2d83, 0x2_549b_ec88_9bec, 0xc_0632_51b9_2f85,
                0x2_2a65_37ca_84be, 0x2_72cb_8d68_4d15, 0x3_0338_f3ef_aecb, 0xa_5ec1_967d_e82d,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x4_9d9d_bf27_af1e, 0x4_f2cd_c360_e892, 0x6_abc8_454b_7ee6, 0x3_9b55_ccb4_2a78,
                0x4_1a4f_eafa_25e4, 0xf_bd11_a601_f7c3, 0xc_6ac6_14b4_e677, 0x8_8efc_6a56_5f17,
            ]),
            y: FieldElement([
                0xb_31df_8fe2_223f, 0xb_980c_8915_5e94, 0x0_c84f_58ab_2112, 0x1_0cce_c85e_72b5,
                0x5_776b_e9f9_955a, 0xd_61d0_c27f_4f2d, 0x2_16d8_f016_0fcd, 0xd_5f3d_207b_9466,
            ]),
            k_xy: FieldElement([
                0x7_8c4c_a13b_d7bc, 0xf_78f6_7b7d_4867, 0x3_8b76_520c_d019, 0xe_8184_c82b_6d44,
                0x1_993a_c34a_38cc, 0xd_27b5_ae07_092e, 0x8_a80f_77ab_c844, 0x1_9092_0760_eb3b,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xc_4e46_ca58_9f23, 0x5_c91a_731e_8a9c, 0xe_c628_e46d_2a8d, 0x9_9a8f_024c_4116,
                0x5_2aaa_39c6_63b2, 0xd_c26d_cc64_e9e3, 0xf_2028_9806_5ce7, 0x3_27e0_e06c_f370,
            ]),
            y: FieldElement([
                0x8_b782_d823_a46e, 0x1_e97c_ce00_4a27, 0x4_afbc_1d67_84fa, 0xf_0545_1395_3f2e,
                0x0_3fc6_46f7_af8c, 0x9_b57a_65a9_a87c, 0x3_6398_9e93_800c, 0x9_e0f2_e60d_7e45,
            ]),
            k_xy: FieldElement([
                0x8_33e0_b473_f8cf, 0xe_4d1c_0992_72ba, 0x1_5935_bb9c_c623, 0x1_f3e1_dc06_2288,
                0x7_7f34_79d6_725e, 0x6_6ab8_6c87_927e, 0xa_6162_7486_c18b, 0xf_7c36_2abd_36c9,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x8_0230_da4d_c87a, 0x5_bbce_0b85_a270, 0xb_9884_d227_d6fb, 0xd_af2b_9b9a_8961,
                0x6_0832_13db_f3a0, 0xc_fe5f_24bc_215d, 0x1_a4b2_95a3_d4f4, 0xb_787c_3d21_c724,
            ]),
            y: FieldElement([
                0xe_2389_4315_85e1, 0xd_3c55_1bbc_0755, 0x0_acde_8b94_d732, 0x8_320e_ca6e_00c0,
                0x4_18cf_26b9_3ba7, 0x2_a1ce_263b_7e76, 0x9_bcf9_c7c9_3e30, 0x7_6b26_0b7b_604c,
            ]),
            k_xy: FieldElement([
                0xd_fdcd_8685_f3f9, 0xc_b383_576e_d49a, 0xe_5142_fd4f_550e, 0x0_f02f_2f81_4c51,
                0xb_f608_e219_0ddf, 0x0_a8c7_eb2b_664b, 0x6_a21e_217e_fbfc, 0xd_39bb_2323_3a27,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xd_55ad_2597_1244, 0xa_8f39_5b3e_d910, 0x5_22cd_09ad_9a16, 0xa_ba35_ebc7_4aed,
                0xd_24c7_5b41_f96b, 0x0_3e14_331e_b521, 0xe_f26e_5d37_e881, 0x2_1b7e_1d91_a20e,
            ]),
            y: FieldElement([
                0xa_a6f1_c5db_e177, 0x4_124a_bcc8_9ee5, 0x4_bae5_5d1f_d9d3, 0xc_8ff6_bfcf_1cbe,
                0x6_f15c_f040_6681, 0x0_63e9_aee5_489e, 0x5_76f8_150e_1329, 0xa_dafb_01a9_208a,
            ]),
            k_xy: FieldElement([
                0x7_ca8a_0e80_5683, 0xc_d0a8_2481_82f0, 0x7_2b8c_2459_fdcd, 0xf_b296_c2a6_a405,
                0x7_02d1_e34e_897b, 0xe_0e52_99c5_2e84, 0x7_0cfc_1d3b_4a54, 0x3_e1d8_0522_bbdf,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x3_cc7c_6954_acce, 0x7_8da1_c125_93b0, 0x0_e19e_97a9_40ed, 0xb_4817_2167_3dba,
                0xc_21aa_c72e_d101, 0x6_3f78_012d_ffa4, 0xa_711d_305a_0523, 0x7_dd7d_80b0_c59d,
            ]),
            y: FieldElement([
                0xf_8be8_b54f_ea23, 0x9_7b9c_b083_7fae, 0x5_2602_0010_36f7, 0xc_30dd_d367_5c2e,
                0x5_9830_3fe7_2055, 0x5_9b8e_7f8f_5685, 0x0_093f_75ed_840d, 0xe_17d2_cf7d_74ca,
            ]),
            k_xy: FieldElement([
                0x1_bc22_06dc_21bc, 0x5_22a7_3795_5d13, 0xe_bb71_4ece_63f7, 0x5_f19d_c6c3_53c6,
                0xe_dba5_3ad4_be42, 0x0_8ccd_aa2d_43df, 0x9_ea21_acf1_1e41, 0xa_7048_2106_0abc,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xf_46ae_1631_0685, 0x1_c623_b55c_673f, 0xd_8aa3_48b8_2d99, 0x4_705b_67cc_7406,
                0x7_ef35_0529_4a52, 0x4_8aa9_8890_9d79, 0x9_19ca_28b8_27b7, 0xe_3cae_86f4_a2c0,
            ]),
            y: FieldElement([
                0x0_9553_b9d3_e748, 0x7_d12b_3239_bd68, 0xb_ccf4_8e0d_c117, 0x6_b990_b9a8_da0b,
                0xb_488f_d149_382f, 0x1_a13b_0fa8_c2ac, 0x6_2aa7_6ba5_574c, 0xc_24f5_e390_6cb2,
            ]),
            k_xy: FieldElement([
                0x0_eb20_1c0b_b478, 0xf_aa60_f865_4d61, 0x0_d33f_4bb9_94fb, 0x8_5336_4313_b301,
                0xe_1294_adc2_f57b, 0x5_b7d2_0609_1945, 0x7_1b72_b7cb_8e72, 0x7_a1a4_e54d_e749,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x6_a008_97d5_05dc, 0x5_2edc_b62a_5110, 0xf_30bf_e34b_c40f, 0xf_960a_e1ee_7b98,
                0xc_aa45_aa8b_7ffb, 0xc_e51c_567c_84dc, 0x2_3700_86e2_d089, 0x1_cae9_de40_7e3e,
            ]),
            y: FieldElement([
                0xb_0a14_95e3_12f4, 0xf_76a7_0138_5459, 0xd_1e1f_a553_ddea, 0x5_2dc7_555d_c390,
                0xf_6e6f_2cd6_2c9c, 0x1_d1a0_cc3c_b144, 0x6_61e7_1e72_d742, 0x3_c499_af28_70fa,
            ]),
            k_xy: FieldElement([
                0x4_8dcf_0937_3ab9, 0x4_39c5_cf26_56f9, 0xc_ae17_3329_1790, 0xe_904d_0979_f0a6,
                0x2_31c2_17d7_9416, 0x5_2afb_13c8_b01e, 0xe_d66d_823d_91ab, 0xb_1b1a_3324_03f3,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x9_931e_9b5e_b2ec, 0xf_2ade_f435_ad31, 0x5_37d4_9528_6ad0, 0x0_96eb_66ba_05fe,
                0x4_8f82_1cb8_0f06, 0x5_873f_cd69_0001, 0x7_e5c4_81a7_2b1d, 0x1_0a82_6f6f_89f9,
            ]),
            y: FieldElement([
                0x8_5ff9_4bcd_fe99, 0x4_809b_e033_bc4f, 0x8_b28e_2989_5080, 0xd_e5ad_ba47_edfa,
                0x9_6f69_419b_8314, 0x3_3319_44d0_c3a1, 0x6_9c22_71b7_fe94, 0xc_1caf_dfe4_d142,
            ]),
            k_xy: FieldElement([
                0x4_8cb4_964e_692c, 0x8_175e_8402_eee1, 0xc_bf1a_db1a_25eb, 0xb_9042_12cd_c6ec,
                0x0_41e2_2cca_31ab, 0xe_5930_2eff_d2b4, 0xb_0943_8083_802d, 0xd_c134_978a_3993,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x7_319a_ee7b_f17a, 0xa_2c6e_0b3f_87f0, 0x2_ad69_3502_290e, 0xe_3c51_4941_c9fd,
                0xf_5046_fa87_41e7, 0xe_c92a_ec9b_ac7c, 0x9_17a0_eaa1_98d6, 0x8_cba8_a704_d1f6,
            ]),
            y: FieldElement([
                0xc_9470_35b2_e0bb, 0xb_e2ef_c860_9e1c, 0x5_1825_8f24_3dd0, 0x4_db4c_b05b_f80b,
                0xb_d685_4908_01ea, 0xf_c255_eb4e_42c3, 0x4_3381_2f9a_8d47, 0x5_7a61_8342_819b,
            ]),
            k_xy: FieldElement([
                0x0_da3b_5a4c_7202, 0xc_6f1f_fb44_f909, 0x6_58b7_8d78_d32c, 0x3_ac79_fe48_a9a4,
                0xc_a07e_b2f6_fcf4, 0x6_09ff_4fb7_7b32, 0xb_01e9_a1ad_dfc9, 0x8_5853_3457_293a,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x8_d6fc_6299_65fa, 0x2_004d_792b_a7a2, 0x9_6802_f7ba_1c74, 0x0_abc9_c25b_c71f,
                0x3_98c4_6878_dda7, 0x2_a925_2299_3e9d, 0xc_27af_3692_46fd, 0x9_5bc3_e5b8_edb3,
            ]),
            y: FieldElement([
                0x4_8323_fa40_fca2, 0x9_a5d8_6698_e567, 0xa_6fec_70ac_2347, 0x2_9269_34f7_3ee3,
                0x0_3324_3384_e962, 0xf_3947_7902_66da, 0xf_b113_966e_cc69, 0x3_b8dc_c7ec_cb67,
            ]),
            k_xy: FieldElement([
                0xf_0692_26db_9867, 0xe_2b23_ea72_f851, 0xa_f7aa_5712_195c, 0xe_8591_8e05_5f20,
                0x6_3dbc_67cc_9dbd, 0xb_890d_e60c_62d7, 0x9_24f2_c202_95be, 0xf_f441_255e_37e3,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x5_2fc9_d793_fb59, 0x6_949f_67a2_3094, 0xa_fd25_bdba_4b64, 0xd_86a6_668d_f434,
                0x5_5fc3_9c11_5c0f, 0x4_b1e0_1544_62c3, 0x7_5387_4309_7b7f, 0xb_e2f8_cab0_bd90,
            ]),
            y: FieldElement([
                0xe_3bfd_d374_e705, 0xd_8286_e50b_9c42, 0x5_8853_1720_5772, 0x3_2602_0cfb_ee83,
                0xd_c5d1_47f7_8bbf, 0xb_4148_bdbd_b0c4, 0xf_226e_c5b4_83e7, 0x7_997a_99bb_b0cd,
            ]),
            k_xy: FieldElement([
                0x6_b4c3_b1ca_ac4b, 0x0_f04b_c946_8cee, 0xe_cc8f_4001_dde9, 0xe_f524_9e08_12fe,
                0xd_1ead_b00e_1da1, 0x1_b4f7_7e25_9ec2, 0xb_a7d8_dac6_78fe, 0xf_908b_8614_2276,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x2_a0bb_14f7_ffb9, 0xe_3a25_66b6_cf0f, 0xa_ea5d_7daa_226d, 0x6_b1c2_9138_c66a,
                0x6_8955_4606_3f60, 0xb_b463_72b1_16c0, 0xe_18cf_1a3c_f937, 0xf_72f7_c5dc_4ea2,
            ]),
            y: FieldElement([
                0xe_60c5_fa18_1037, 0x5_ff6d_aabe_ab61, 0x8_176e_4343_b101, 0x8_b30f_429f_9686,
                0xd_ffcc_cfa7_bede, 0x2_ad8f_9258_32ad, 0xc_1cd9_fb0b_4ded, 0x7_c793_1f65_53c9,
            ]),
            k_xy: FieldElement([
                0x4_bdb1_2286_e604, 0xa_4541_3867_7f8c, 0xd_9343_6561_2598, 0xb_7ce1_79a8_0273,
                0xe_88ea_1f42_531d, 0xd_47dc_d71a_0498, 0xd_e14a_2631_f046, 0xa_b672_9550_195a,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x4_df68_ef46_6b5e, 0x8_e274_4a57_0c20, 0x9_a348_5729_fb4e, 0xe_f118_1d48_df90,
                0xf_d888_d59c_eef5, 0xc_5a57_f795_55c7, 0x1_f4f9_e566_44de, 0xb_6b21_a1f7_4216,
            ]),
            y: FieldElement([
                0x9_6d07_569d_d3b8, 0x5_7f04_19b9_6a17, 0xa_2182_7a6d_fbfe, 0xd_12f7_cad3_3e70,
                0x4_81c6_7942_0696, 0xd_3c2d_7242_a056, 0x3_54c7_73a8_a88a, 0xc_703a_94f7_d395,
            ]),
            k_xy: FieldElement([
                0xc_b8e1_7c40_9263, 0xf_5bda_fbbb_4f12, 0x3_51a3_0883_fd31, 0xb_36a5_ef6f_dc91,
                0x3_ed41_4bb3_3f1a, 0x4_bace_c799_9186, 0xf_2b8c_0526_823a, 0x7_2e47_4450_964e,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x6_353d_4841_9966, 0x5_f352_03c7_499b, 0x0_08a6_e43b_2f2c, 0xe_7371_ad12_90c0,
                0xa_4aaf_c436_b54a, 0x2_c521_e376_70a1, 0xc_dfa7_44e1_fb60, 0x2_2448_84ff_2631,
            ]),
            y: FieldElement([
                0x3_0403_d039_a5bf, 0x4_f2df_bc64_ff4e, 0xd_1d50_69c8_dd12, 0xe_b1a5_2a53_4582,
                0x2_2fd1_b7ea_da83, 0x1_412d_6104_e670, 0xe_d023_543a_31b3, 0x0_f4c8_e5e6_14c2,
            ]),
            k_xy: FieldElement([
                0xd_b25d_5276_d929, 0x3_754f_4fae_a659, 0xc_342f_d7af_d717, 0x3_b3de_e692_6671,
                0xf_7eac_f7e9_21bd, 0xa_c1b5_7eab_1b7e, 0xc_bcb6_9cc4_7075, 0xc_844c_2a13_5224,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x2_0202_148b_01cf, 0xf_6edc_dbf6_9678, 0xc_4fe8_6a83_3a4f, 0x0_4e0b_b094_59c3,
                0x3_51b4_88bf_9eee, 0xb_2f97_7fe8_725d, 0x1_297b_e4fe_f456, 0x0_ecb9_6507_01d6,
            ]),
            y: FieldElement([
                0x8_5e4f_468f_6d32, 0xf_81a7_9d11_fcd5, 0xb_04a3_871d_7c8a, 0xc_cedb_89af_8d66,
                0x4_2b5b_d281_7ec7, 0x6_7de7_1ba5_dd73, 0x8_72e7_02af_0854, 0x6_7a4f_4bb4_55ef,
            ]),
            k_xy: FieldElement([
                0x9_d00d_d6f5_2700, 0xd_5d19_a821_0724, 0xb_08b6_5f1d_43b9, 0x4_4eaa_20bf_54a7,
                0x3_15e2_869b_4e56, 0x0_a942_519b_c113, 0x8_9cd1_5bda_d07e, 0x3_d3d9_a655_2486,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xc_496b_7db7_d923, 0x4_557d_788c_5098, 0xe_1c4f_30f4_380c, 0x8_cdb2_0d79_ce87,
                0xd_0944_6f82_b0a8, 0xa_2fbd_8352_e6fa, 0xa_e85a_fbbc_fbe2, 0x8_dfe9_3e7c_c397,
            ]),
            y: FieldElement([
                0xf_4757_63b6_ea9b, 0x7_2d42_ab3a_658e, 0x0_b454_8c08_f775, 0xe_0ccc_2ed2_3976,
                0x7_f67d_57d7_6e2d, 0xb_a194_8d56_db6a, 0xe_76d7_b3f3_e595, 0x0_546c_1bd8_480b,
            ]),
            k_xy: FieldElement([
                0xf_ba43_cc5a_bdb9, 0xc_50e7_3e9e_09d6, 0xa_2e94_fb96_d230, 0x4_8a12_6a1e_f36c,
                0xf_fd72_1ba9_22f6, 0xe_2145_a331_7bc5, 0x9_1e92_cb77_f2b6, 0x9_425c_aa53_a92f,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x4_cbaf_6fae_5796, 0x5_969a_55be_982d, 0x0_1032_01c4_4b54, 0xa_93c1_6b71_dc6a,
                0xc_7533_bd3b_3dae, 0xe_f79b_db74_96b6, 0xd_289f_122a_de14, 0xe_37c6_2d49_2f96,
            ]),
            y: FieldElement([
                0x2_c1b6_b265_8188, 0x6_617b_da2b_02ed, 0x1_a8f8_5124_b984, 0x6_adc3_00d7_f6d5,
                0x7_35fb_0906_e54e, 0xa_e173_511e_59ee, 0xf_159b_5f7c_384e, 0x0_2072_20d7_ccb8,
            ]),
            k_xy: FieldElement([
                0x7_d86f_a0dd_479f, 0x8_ede9_f2fc_3aaa, 0xc_4a0f_56a1_fbde, 0xa_4ea2_ce4d_d46e,
                0x4_9fbd_cfdf_e299, 0xe_04a2_acb3_d4f6, 0x6_c89f_b724_6b17, 0x6_bf89_952f_cd38,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xc_416c_fa1c_0c0a, 0xe_26fc_a750_a658, 0x1_b168_2a2f_006b, 0x0_58de_9acf_3f14,
                0x6_0747_2f19_36ba, 0xd_a370_7646_40c9, 0x8_aea0_9470_01c3, 0x3_a8d9_8977_522e,
            ]),
            y: FieldElement([
                0xd_50eb_4709_cbff, 0x4_6de1_f6b8_3d7f, 0xc_22f9_6f67_c06b, 0x6_e45a_46cc_c2d8,
                0xc_0f53_0f71_91c4, 0x1_f747_16a5_2815, 0xf_e8eb_c102_f199, 0x4_8462_3164_3102,
            ]),
            k_xy: FieldElement([
                0x4_4a97_5693_7376, 0x1_1679_6a94_287b, 0xb_23d2_5a68_5125, 0xd_2923_4a11_4d17,
                0x2_184d_b6be_d782, 0xc_ce6f_712a_f7e6, 0xb_c027_c6f9_27ce, 0xa_cddb_5f1d_7fb9,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xf_83e6_bf98_03f9, 0x2_9c5e_ff3c_a633, 0xe_633f_dfbc_b709, 0x0_0ac1_4507_590c,
                0x4_ed68_1601_6b23, 0x2_a7a3_f5b5_4edf, 0xd_ba80_c120_c79c, 0x4_ee84_e752_6ccd,
            ]),
            y: FieldElement([
                0xa_982e_d4fc_a34b, 0x7_c55f_c5a8_40d3, 0x0_2622_883f_c2c9, 0xf_dc82_ee13_a777,
                0x0_6ca8_68ae_64e4, 0xd_4ec9_aaf2_7c74, 0x7_0ce5_5715_a84a, 0x0_bfd7_d8ad_7a0f,
            ]),
            k_xy: FieldElement([
                0x9_bbb3_c8ce_48f1, 0x5_4e21_4225_7f36, 0x1_c829_7324_2505, 0x3_c397_f356_a673,
                0xf_00b7_73d7_e42d, 0x9_3d32_6bbc_d854, 0x3_f5a9_3ed9_569c, 0x9_8cbc_a2e5_447c,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x9_eabd_ef5c_6147, 0xd_52dc_f1be_9505, 0xc_f1d1_e14c_e4b3, 0x9_088e_fa16_5cec,
                0x5_c0ad_1202_7dd5, 0xa_094a_fe5e_261d, 0xb_1741_3d9e_a8d6, 0x7_1fc1_607d_ebc5,
            ]),
            y: FieldElement([
                0xd_96a2_7281_cf8d, 0xc_a12b_9834_633d, 0x0_fd28_dffa_f58a, 0x0_ba95_e2e2_183d,
                0xb_a1b0_a637_5aad, 0x2_65b5_5add_0166, 0x6_0170_df57_7f6b, 0x6_7e50_f4e7_ebdd,
            ]),
            k_xy: FieldElement([
                0x5_9ddd_1178_4627, 0x5_0de5_a7ef_a453, 0x9_8b32_7025_2e8e, 0x2_b882_be41_04e4,
                0xd_362b_dad0_1460, 0x3_56a0_c3d5_45d3, 0x9_2253_eaf2_65e4, 0x0_0c60_33c6_eb18,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xb_ce6c_64c6_a6c3, 0x1_25c4_4d41_b860, 0xb_6563_84c8_8381, 0xe_e41a_e226_ebca,
                0x7_617f_1c46_1253, 0xb_e865_493c_70ce, 0xf_fba8_da2b_2690, 0x9_cebe_05a9_07fa,
            ]),
            y: FieldElement([
                0x7_aaf7_673b_eecc, 0xf_ce01_bb5a_b2e4, 0x4_c42a_727a_4467, 0x8_af9d_45ef_5c33,
                0x0_bd19_d9de_ff16, 0xf_8a4d_b546_0999, 0x9_6631_d2ff_6576, 0xa_96b5_cab0_3f7d,
            ]),
            k_xy: FieldElement([
                0x2_8f3e_69c1_c96b, 0xf_42a6_8837_0332, 0x6_54c3_727f_ff2c, 0xd_13eb_0a1a_cfcf,
                0xa_bbea_51a1_2074, 0x3_4a92_31a5_65f3, 0x8_aa1e_fb2c_9d3c, 0xd_e443_f7f5_108c,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x0_1473_1833_d0b8, 0xb_ecac_e9ab_e8bd, 0xd_0375_5268_daed, 0x3_5f65_3af9_9c24,
                0xd_f904_3bf4_2de5, 0x0_901f_8b87_f4f7, 0x2_6f72_1b0c_2416, 0x9_8e21_b1ef_bc12,
            ]),
            y: FieldElement([
                0x7_b4f8_b0fd_f3a9, 0x8_23cd_df2d_ef93, 0x6_a8b4_ca73_df3f, 0xf_0777_d2f7_2c10,
                0x6_f522_f3dd_e605, 0x5_ae57_1014_b390, 0x4_f130_3e88_76c7, 0xd_1d9a_e66a_6b3f,
            ]),
            k_xy: FieldElement([
                0x4_73c2_82bb_736a, 0x5_8331_8021_1c4f, 0xd_1e62_a04f_1648, 0x3_2fe6_6bf2_0579,
                0x1_8978_d0a2_cf3a, 0x0_f0fc_fa79_b71f, 0x8_0052_56f9_e1f0, 0xd_5bfd_9b80_9346,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xb_abe1_77e1_c67e, 0x4_249e_2114_1b7f, 0x4_7c5b_7cf8_cb9f, 0x7_f83d_dca5_ad4b,
                0xd_e967_19c2_17e6, 0x8_2fcd_531f_4a03, 0xa_cc44_52ff_e773, 0x8_7b8c_ccb1_609c,
            ]),
            y: FieldElement([
                0xf_6398_fdf5_541f, 0x4_6b93_7335_ce83, 0x9_efa3_811a_9b2c, 0x6_c3fd_c4ac_b3f1,
                0x4_a4a6_4ff5_15fe, 0x9_9a80_7daa_ce1b, 0x5_62ef_2d3a_1dc9, 0xf_a7f0_21d3_da53,
            ]),
            k_xy: FieldElement([
                0xa_5966_3457_1cc0, 0xe_76ec_0717_c686, 0x0_6c22_e659_f605, 0x1_a984_bf8e_e3e8,
                0x7_24b5_4794_4324, 0xf_cb72_07ce_fd9e, 0x7_ba8c_aefe_c336, 0x8_8180_acdc_26c5,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x2_ff92_abb8_2547, 0x1_4178_15df_16b9, 0xa_06bf_a9b3_33ba, 0xb_5dae_82cb_7ab4,
                0x2_e6a8_2270_5348, 0xa_2bcd_98a0_7091, 0x2_1127_0c48_2a86, 0x5_cdb3_e94a_d4cc,
            ]),
            y: FieldElement([
                0xb_2fed_e225_7894, 0x0_5b40_b981_4bfb, 0x3_b427_af83_1320, 0x1_1d7e_08f8_866d,
                0xc_c679_7ec3_5829, 0x2_1baa_dea0_4204, 0x7_ff9d_0921_3eaa, 0x0_ae0e_8d01_5941,
            ]),
            k_xy: FieldElement([
                0x1_768e_55a7_4a12, 0xe_beac_3646_73a8, 0xa_76d4_11c8_654b, 0xf_43b7_fc01_d8c2,
                0xf_2093_4d78_06aa, 0x2_4835_8df6_897a, 0xd_0e91_c44f_381f, 0x3_2735_5734_1f50,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xb_55d1_0cc1_fcae, 0x2_9cc5_add4_d13e, 0x3_49c3_483f_26ba, 0x3_1198_11c5_1822,
                0x5_7ae0_402c_b2ac, 0x2_a554_2038_0376, 0x4_cddb_cc48_b56d, 0x7_08d9_1d2c_6048,
            ]),
            y: FieldElement([
                0x5_342a_7863_a887, 0x3_bc8e_eb06_4c02, 0xf_41a2_ee79_7b21, 0xd_de73_d13b_70d6,
                0x7_f444_bf3f_a292, 0x1_1a82_6f02_53a4, 0x0_e198_560b_564b, 0xe_d096_c7ad_f737,
            ]),
            k_xy: FieldElement([
                0x9_b8c3_a255_364d, 0x0_170c_c65a_ba98, 0x3_6561_950a_ae58, 0x8_3da3_4250_00af,
                0x8_7e38_3eab_7e49, 0xb_7b28_b74c_be50, 0xf_4167_c516_0b29, 0xb_63cb_ad53_b0d5,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xc_4030_0867_54b7, 0x6_2220_6775_c6d2, 0x3_22b0_1587_5276, 0x5_b821_6502_3388,
                0xf_c05d_0616_323a, 0xd_91e7_8127_42c5, 0x6_a56e_48f7_dcd1, 0xc_4b71_435b_d556,
            ]),
            y: FieldElement([
                0x0_272d_0d6f_53ca, 0xf_8f37_d57a_0b1e, 0x5_744e_9691_e194, 0x5_808c_3b27_1001,
                0xf_7b8f_9618_54b6, 0x3_fad6_10c1_f6e2, 0xe_361a_73f9_0d6c, 0x1_68f4_a0f0_495c,
            ]),
            k_xy: FieldElement([
                0xc_15d8_09b8_4f98, 0xa_8087_5c99_9992, 0xb_8091_59a6_2b80, 0x0_a671_4c21_7f62,
                0x5_d491_4e06_4031, 0x6_2f5b_d25e_a268, 0x7_605e_1e1d_af4a, 0x9_e4c1_f536_a9b2,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x6_2a70_a8f2_331a, 0xc_2e41_e8b5_5a50, 0x6_ac16_1afd_98cb, 0x1_3b16_e2a7_b4a6,
                0xb_da65_856f_c00e, 0xc_6464_b85f_6a12, 0xf_0389_255e_5bb0, 0x0_8ba4_5d46_131b,
            ]),
            y: FieldElement([
                0x4_dc5c_69aa_ea17, 0xd_f779_fe4c_1dcb, 0x4_094f_aa4d_2f30, 0xd_3c80_6fde_10f9,
                0xf_f21e_8262_c0a4, 0xc_5905_84f5_97c7, 0x9_f684_2776_273e, 0xc_eb1e_c5e9_8c1a,
            ]),
            k_xy: FieldElement([
                0x6_bac4_07e2_a0be, 0xf_8510_92ef_02d8, 0xd_ac37_41bc_24d7, 0xf_ea25_64a4_57c2,
                0x5_405c_cb98_4ba0, 0x7_8a92_ee91_e50f, 0x7_7b50_c06c_f26c, 0xb_267f_7564_3717,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xe_2d32_be8c_3d1b, 0xc_1e53_8807_5645, 0xd_ab17_1622_f0e2, 0x1_aaeb_3c9a_eb86,
                0x6_77dc_23d7_b37e, 0xe_25e6_a360_fbb4, 0x4_a458_41f6_643e, 0x8_53ae_3a10_c983,
            ]),
            y: FieldElement([
                0x9_9388_00c1_37fc, 0xa_d61e_deb5_f9e2, 0xa_3d79_e176_c863, 0x4_8b73_7603_5e1c,
                0x8_7b59_01a9_36b7, 0xa_a63c_733c_a891, 0xa_09a2_4006_eaed, 0x2_095b_61b1_b9aa,
            ]),
            k_xy: FieldElement([
                0xf_f0a3_8e16_d043, 0xf_d784_61da_d696, 0xd_ec2b_0160_e6fd, 0x9_807b_3a2c_f00d,
                0x6_3794_fbfa_6410, 0x1_1481_cdf7_4588, 0xd_e5e0_2f97_7b15, 0x7_980b_f4a3_ad8b,
            ]),
        },
    ],
    [
        AffineNiels {
            x: FieldElement([
                0xd_cf90_6723_5c3d, 0x6_d304_a9f1_0d8b, 0x6_3c0f_6e1f_29a1, 0x0_c7e1_a308_bf16,
                0x0_ae05_bf70_342b, 0x5_bffa_4c9a_fc46, 0x4_9c2c_c664_878e, 0xe_45c7_02c7_cbb1,
            ]),
            y: FieldElement([
                0x5_d543_f3d5_b2fd, 0x2_ec39_35e4_ef78, 0xf_6a5a_e39e_9ad0, 0x8_05ed_b138_f49a,
                0x4_ffbb_90e7_4126, 0x9_0472_0e0f_681f, 0xe_d1f9_2efb_0571, 0x6_de97_0577_0cc0,
            ]),
            k_xy: FieldElement([
                0x0_1236_afcb_34cc, 0x2_cd18_7f4e_a39c, 0x6_8d84_ce27_3441, 0xa_f39e_98e7_611e,
                0x7_6eb5_954c_6511, 0xd_3ec4_301f_e709, 0x7_d9b8_ce5c_5326, 0x2_ec42_ea7f_3baa,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x9_c1bf_f0e2_7799, 0xe_cee0_7c9c_fc87, 0xe_3933_97fa_7575, 0x8_7a8e_39ef_3bcf,
                0x8_00be_97bb_8ad6, 0x2_e67a_09f9_a60b, 0xc_4c7e_fb22_76dc, 0xe_30a8_5cba_8f84,
            ]),
            y: FieldElement([
                0xa_918a_b9eb_07f0, 0x1_4807_4905_72c2, 0x8_b51f_0abb_e803, 0x5_10af_550d_31ce,
                0x4_5bf6_702d_3f0a, 0x8_16e1_de46_7766, 0xc_2838_bf99_01b7, 0xd_ad85_b7a6_b7e4,
            ]),
            k_xy: FieldElement([
                0x4_08c7_32a5_c3b7, 0x8_93f2_deb7_ae14, 0x6_0b20_48d0_63bb, 0x9_ce43_1c9a_2205,
                0x4_6dc3_3815_1b03, 0x1_deb8_c880_4de3, 0xa_5354_02e0_6882, 0xc_0952_9431_bcd1,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x4_97e7_30c8_2c18, 0x4_d882_3ad1_16c1, 0xe_8962_7420_6d9f, 0x0_5a12_bb0b_4808,
                0x3_30a1_817c_b0e7, 0x2_c2e2_0341_394f, 0x0_08e2_a7f3_c6a7, 0x3_4d20_1f08_a78e,
            ]),
            y: FieldElement([
                0x1_428a_ec84_e729, 0xc_f5fa_4826_a74e, 0x4_c17e_00e9_58dc, 0xe_7186_4883_79af,
                0x3_d77d_9cc0_4aec, 0xc_5087_b743_ce2b, 0xb_e179_08c1_7354, 0xb_9982_d211_c3d1,
            ]),
            k_xy: FieldElement([
                0x0_2148_a0e5_cd27, 0xa_c6e3_4ed8_41fb, 0x4_90de_21d7_9583, 0xf_abca_c971_5555,
                0x7_084a_ea30_7782, 0xf_2d63_133f_c86d, 0xf_5afa_9cde_c8c8, 0xa_68ef_8658_1a33,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xa_1f05_9365_5f75, 0xb_181c_0395_b1a2, 0x3_b0bc_6a28_774c, 0x3_2869_8c54_5ffd,
                0xf_7df5_897b_f0c7, 0x7_f2d1_d9a9_293c, 0x7_c86f_f00b_3f88, 0x8_bdf3_48e3_871d,
            ]),
            y: FieldElement([
                0x6_9484_8507_5b7c, 0xb_3958_4a6b_3644, 0xf_0cc0_d5cb_b2de, 0xb_e8ce_df42_60c4,
                0xf_9651_da0c_b9eb, 0x4_0280_c83f_05ee, 0x3_7898_911f_b9ce, 0x0_eb21_c8b4_9d07,
            ]),
            k_xy: FieldElement([
                0xd_dac7_5ed8_fbb1, 0x2_f164_8151_06a8, 0x5_2430_cbdb_faf4, 0xa_35f1_5ef7_b9d2,
                0x1_fbe0_0700_a153, 0xa_7719_1dd0_a2ed, 0x3_a0dc_8078_ce08, 0x7_6300_3119_5ec1,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xd_79bb_a019_2d07, 0xf_a38f_8680_ae76, 0xf_1682_530f_2f33, 0xa_84e9_303f_b813,
                0xb_c021_5254_ac10, 0xb_581d_3403_48c6, 0x9_1cb7_9311_86b0, 0x8_0fb9_f87a_f887,
            ]),
            y: FieldElement([
                0x1_ac60_d1be_57a2, 0x1_e930_39c0_ce1e, 0x8_3323_c0dc_00b2, 0x5_e43b_c5d2_2028,
                0xa_29ea_d34d_711f, 0x7_1f9d_02e4_b692, 0xf_17c7_43ea_6c6f, 0x7_6e3b_4b5b_4b3b,
            ]),
            k_xy: FieldElement([
                0xb_65ba_ac59_c7b5, 0xc_cf26_08ef_1db4, 0x6_92f5_386e_48eb, 0xb_f638_b74d_973c,
                0x3_a246_bba5_3949, 0x3_9825_250f_d9da, 0xd_1d59_8b89_e0de, 0xa_ba9a_4b97_927b,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x9_589a_005b_20b1, 0xe_9629_774f_2e46, 0xb_7449_4573_9b06, 0x7_9147_e0c5_3510,
                0x4_db13_47bc_e678, 0x5_fe3a_826f_baba, 0xd_fe30_6648_a5e5, 0xa_d167_3ebb_0417,
            ]),
            y: FieldElement([
                0x7_1fa5_4ce1_64f5, 0x7_99d2_0da7_cce4, 0xd_214d_a124_04a9, 0x1_fd79_84b8_c440,
                0xd_2ad5_18ac_71d9, 0x8_439f_4c61_df00, 0xc_dbb8_df6b_eac1, 0x8_8379_d436_0d63,
            ]),
            k_xy: FieldElement([
                0x8_673e_5ddb_8835, 0x6_4101_7e7c_8438, 0x3_d3d4_f328_9e9d, 0xf_7e3b_ed79_5110,
                0x8_8d0b_6359_a19c, 0x3_5c9b_620c_3521, 0x5_7f8e_c1b0_91fb, 0x0_3a99_138a_2723,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x2_2f22_f97e_d632, 0x9_ea05_a113_f0e9, 0xf_fb9a_d6c5_fafb, 0x8_91d3_e71d_d995,
                0x6_36ef_82dd_4ba0, 0x4_660d_f0bd_f352, 0xb_3115_cf14_e3cc, 0xe_9bfa_0dce_a02a,
            ]),
            y: FieldElement([
                0xe_61ca_d9f6_92cb, 0x7_eb6c_ea29_d11d, 0x8_1eb5_f8d7_ce97, 0x3_c72e_414b_a719,
                0xd_2f15_e777_bd6b, 0x0_317f_d35f_0c89, 0xf_d50c_ddbc_f310, 0x7_3bfa_20fd_9eec,
            ]),
            k_xy: FieldElement([
                0xf_22ea_fd5f_88bb, 0xc_33a7_ba44_4779, 0x8_9fdf_c19f_6430, 0x2_2be4_d226_9406,
                0xe_f1f4_47b4_14f5, 0x2_38f3_e321_900c, 0x8_be62_cad5_c96a, 0xe_6e5f_58a6_d42a,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xd_0c40_268f_bb85, 0x9_f69a_5c19_9c9a, 0xa_0a5a_49ab_1b25, 0x9_4c01_53e4_b30f,
                0xf_58ec_3050_0445, 0x2_afe3_802f_2c9c, 0xe_b12c_3f6d_77b4, 0x9_55e7_8e1a_f284,
            ]),
            y: FieldElement([
                0x0_10f1_295c_d9ca, 0xa_c1d2_e84a_c63f, 0xe_2437_f238_fd61, 0xb_1ac0_c428_9dfc,
                0x7_a80d_f282_0c99, 0xa_852b_5cae_93e6, 0x0_8566_35d0_5db8, 0x2_2008_8661_7626,
            ]),
            k_xy: FieldElement([
                0x0_dd6e_dead_d4cc, 0xa_dab2_5fb4_45f8, 0xa_6510_d434_a464, 0x5_ee5a_c3f4_c7d1,
                0xd_a04b_aaa5_296c, 0xb_ea50_7a14_78a7, 0xd_01c9_d2a0_0440, 0x1_deb2_1ce0_abd1,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xf_f594_fe5f_2de1, 0x7_a64e_092c_c092, 0x9_cc17_64cb_de8e, 0x9_f846_272e_3b1c,
                0x0_a0fd_c42f_c5f1, 0x1_ef7a_d825_41b7, 0x5_5cb7_d3d7_5fd9, 0xc_a0a7_4609_bf2f,
            ]),
            y: FieldElement([
                0xe_0566_4e58_849c, 0xe_7aec_ee0d_90b6, 0x6_4998_5f91_2b43, 0x8_6f65_b103_dbbe,
                0x0_0300_247a_83c7, 0xe_76b6_30d6_123f, 0x7_73c6_8e99_29c8, 0x1_1451_b388_fc79,
            ]),
            k_xy: FieldElement([
                0x3_4484_8115_01d4, 0x6_9330_7e7e_e9f4, 0xc_36fa_887c_a745, 0x2_7275_2853_fe1f,
                0xa_6e6f_4ea6_a0e8, 0x1_fa5b_10b7_08e8, 0xb_eca4_cac1_4e7c, 0x5_6e02_6c10_df46,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xd_9669_e5c8_5d5a, 0xf_ee0c_621a_518d, 0x6_044a_70ae_8e85, 0x8_725f_cc37_cf37,
                0x0_586c_a7c9_af50, 0x5_3304_3d2d_d2cd, 0x7_c00f_fbbc_08dc, 0x4_bcb7_36dd_6d7d,
            ]),
            y: FieldElement([
                0xf_69ed_3b73_ab15, 0x2_e11c_7151_345d, 0xf_0518_a175_aab7, 0xd_9a98_5b22_830d,
                0x0_cf5d_7e94_506d, 0x2_6712_0c47_0f0a, 0x1_adec_f264_08cd, 0xd_b9ff_3b5b_0e3e,
            ]),
            k_xy: FieldElement([
                0x0_a1bc_d0df_5396, 0x7_2ed1_e2e5_4e94, 0xa_c519_72d0_099f, 0xc_0256_623f_6b71,
                0x1_7776_1fcd_58f3, 0x9_3c1a_d5eb_281a, 0x9_4d33_981e_218a, 0x8_b4e0_1acc_de2b,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xe_2adf_b980_2616, 0xd_a00c_8b9e_9c91, 0x6_7de6_2b70_922a, 0x8_6de0_055e_ccee,
                0xf_2f91_c1e1_d119, 0x4_fab1_0433_6609, 0x7_b6b5_5b67_42ca, 0x2_e6b8_82b8_62b6,
            ]),
            y: FieldElement([
                0x6_27cf_0d9e_bb4f, 0x3_a6b9_ec9d_d011, 0x1_1c3d_1fcd_0062, 0x7_b9a0_1cb7_a4ea,
                0x8_22c2_bc3a_12f8, 0xa_99ce_3081_e140, 0x0_d16f_ccad_664c, 0x6_8023_e55d_ae94,
            ]),
            k_xy: FieldElement([
                0x2_1d16_e27d_a534, 0x8_2e89_0fdc_32b8, 0x0_6a11_bc04_c98f, 0xc_7110_1059_99c0,
                0x2_df74_198f_0acd, 0x2_c1e0_df12_5083, 0xc_15f3_6cb1_1ea0, 0x1_41b4_2e9b_9b19,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x5_d6df_8fc6_e691, 0xd_50c2_e5ec_ee95, 0xd_0368_fb4a_abb3, 0x8_97ae_0f65_f4f6,
                0xf_6404_c347_54e5, 0x9_89b7_71a4_f429, 0xc_5142_4e2a_9d01, 0xa_69a9_6e9d_83d4,
            ]),
            y: FieldElement([
                0xa_ead9_7f16_905a, 0xb_73b4_4a69_7005, 0xd_8527_613f_8fea, 0x5_bae6_bb73_68b4,
                0x0_b74d_cda3_b873, 0xa_ed13_1607_8433, 0x5_b77d_5a51_cec3, 0x6_e74b_302f_811c,
            ]),
            k_xy: FieldElement([
                0x6_3382_38f1_59f9, 0xc_b3ca_4006_d9d6, 0xc_b107_e5fc_d9af, 0xa_11bd_8b71_f148,
                0xc_6dac_ad39_a778, 0xe_29af_36de_27ba, 0xc_d0fe_67b9_c5c8, 0x6_72ea_a931_07db,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x4_f5a3_1212_e984, 0xb_554e_a1fd_a06e, 0xd_3fa1_5cd0_07ac, 0x6_7fbf_493c_47b8,
                0xa_e156_4c5d_de36, 0xd_810d_de8f_6b54, 0x3_c6bf_292f_a176, 0xe_bc01_6f7a_333c,
            ]),
            y: FieldElement([
                0xd_1e9a_c10a_0dd7, 0x9_72a6_24d5_4df3, 0x1_31da_3406_d12c, 0xf_bb9b_eff0_2a97,
                0xc_4474_bdd4_15f4, 0x9_eeb7_cf65_0899, 0x6_dd78_28a9_22c6, 0xc_bb8c_7614_9b16,
            ]),
            k_xy: FieldElement([
                0x2_0db0_3eb6_edec, 0xc_7496_7b67_77bb, 0x6_fde7_1f8c_e1b7, 0x7_5f38_b2d6_b7ce,
                0x9_ae0b_b32d_2c88, 0x6_f480_1229_c683, 0xa_c16b_0aae_6f20, 0x1_7dbc_bf1e_372a,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x9_75d4_64d8_edcf, 0xf_2884_d088_d387, 0xd_8ba9_be4c_28c5, 0x3_753d_e56d_53f3,
                0x1_ce40_726e_c8dd, 0x5_8faf_6d45_c872, 0x4_661d_4eb4_892e, 0xe_68da_02e6_1c4f,
            ]),
            y: FieldElement([
                0x8_b7e0_1c49_13d6, 0x8_76bd_9c79_d7a8, 0xa_ac79_6d5a_102e, 0xc_809f_fefb_157b,
                0xb_e24f_53b4_cd9f, 0xb_0413_261c_a3d0, 0xc_6c8b_7ead_1328, 0xa_e598_7c25_2d69,
            ]),
            k_xy: FieldElement([
                0x2_7b0f_f547_5bfc, 0xb_4f01_71f6_b9dc, 0x6_5c4b_88a3_6c38, 0xc_eff3_aa1f_e34c,
                0x4_fc0f_7db7_5a2a, 0xc_86dc_c6f0_0100, 0xb_bf99_2478_540e, 0x4_c8fe_da00_0859,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xb_f255_afc2_761c, 0x3_6a18_996d_635a, 0xa_7bdc_0935_d59b, 0x4_0731_275f_e5f7,
                0x2_4a44_c728_ae81, 0x6_8440_0e73_51d9, 0xc_9ee3_d1e8_a045, 0xa_ade1_30ee_3ea7,
            ]),
            y: FieldElement([
                0xe_0b74_880b_83fa, 0xa_cf3f_b1c0_e1a9, 0xe_b727_3d1a_2351, 0xa_d291_cb04_cdc1,
                0x2_a186_9cb1_a055, 0x2_339c_b21f_f36c, 0x2_0097_d8c5_2e06, 0xc_1cb6_3ab9_07a8,
            ]),
            k_xy: FieldElement([
                0x4_874a_df05_3d2a, 0x1_8d00_74ff_504f, 0x4_b331_cd12_1685, 0x1_b3b6_efbc_9e9b,
                0xb_6148_1383_c159, 0xe_c8bf_f108_cc2b, 0x9_9997_f825_8e65, 0x0_5a76_83cc_e122,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x5_1a73_7ae7_6020, 0x1_31a1_eabe_a6cb, 0xe_c782_76c7_1f0c, 0xf_7ef5_cd86_f88e,
                0x1_429f_f060_72e4, 0x7_a515_feb0_5de8, 0x6_83f6_ce1c_6061, 0x0_c542_ac38_da09,
            ]),
            y: FieldElement([
                0xe_a7eb_1e9d_59e1, 0xb_2a26_dd82_7072, 0x6_5235_3c0d_3f1b, 0xa_8927_7fe8_2cdc,
                0xd_e208_f76f_0aab, 0x3_77bb_37d2_0d07, 0xb_0adb_0de2_4084, 0x0_7094_26ca_7149,
            ]),
            k_xy: FieldElement([
                0x0_d42a_e8ac_0104, 0x3_5f00_b71f_9ad6, 0x4_6917_8e74_016b, 0x9_3b38_4979_3bfd,
                0x2_3529_b9c2_b93f, 0xe_c15b_74a6_3fd6, 0xb_cab8_b3e1_9ea3, 0x0_d62d_ec5e_d1cc,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xd_5aa2_4791_6713, 0x5_5e1e_cd64_14b3, 0xf_5833_140a_802b, 0x4_a634_916b_6800,
                0xb_b8cd_4137_b770, 0xc_784a_3a75_097d, 0x0_2e15_6f1b_d508, 0xc_ff16_1914_5815,
            ]),
            y: FieldElement([
                0xa_c6ae_5066_04c6, 0xc_1258_9e2d_822b, 0xd_cf41_61d0_11ce, 0x5_2fc2_b2b2_f8bd,
                0xe_0861_fca9_d646, 0xe_6264_f508_939f, 0x6_aba2_ce32_1fd2, 0x2_86ba_a74d_16f1,
            ]),
            k_xy: FieldElement([
                0xa_6ca4_08ab_83cb, 0x4_ac5c_25ba_b4f5, 0xc_a62d_fc58_4278, 0x6_b61c_5e11_ea06,
                0x1_4108_8bac_b003, 0x6_5aa8_b5d4_04b7, 0x5_c829_03f4_4e2b, 0x0_49ba_588f_5638,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x2_d74b_d05f_15f5, 0x9_7e4a_1c9b_16de, 0x5_ffb0_bcc1_c520, 0x8_6956_b3b8_b1d0,
                0x3_a602_6207_2afd, 0x0_0185_10fb_0507, 0xc_d59a_bc75_26cf, 0x2_81d0_b441_649c,
            ]),
            y: FieldElement([
                0x3_ae8b_e2a3_d153, 0xa_36b4_2d55_a44b, 0x8_b42c_680f_3695, 0xe_f86c_e2bd_1a72,
                0x2_5504_7c78_a86e, 0x5_1845_a6b8_f006, 0x6_1d38_3920_3a5e, 0xe_1498_d22d_5b03,
            ]),
            k_xy: FieldElement([
                0x1_77bb_5e43_3f6a, 0x1_6a10_01f4_9f43, 0x7_4a78_04a3_8909, 0xc_c315_b1c0_1d77,
                0x3_0e0b_77ac_d409, 0xb_c38e_43c9_de45, 0x2_3c4f_86ae_b59b, 0x8_014d_0a61_68e8,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xe_e86c_d5f7_0bc5, 0x1_fb86_fa3d_3e4f, 0xa_d13b_31a8_ff7b, 0x8_b8ba_57cf_425a,
                0x3_e87c_2d43_3efd, 0xc_9a54_4eaf_afa3, 0xf_eb95_cc68_3afe, 0xb_2eb1_70fe_2923,
            ]),
            y: FieldElement([
                0xf_b13c_a048_71c5, 0x9_070d_4f3a_6dfd, 0x8_cc48_c628_a64f, 0xf_776b_1f5b_7bbe,
                0xe_7346_ba87_05f2, 0xf_2cbe_acfd_c27b, 0x0_b1c3_160d_58df, 0x1_e268_8f45_83b1,
            ]),
            k_xy: FieldElement([
                0x2_09d9_6939_4939, 0xc_081b_4bc6_1053, 0x4_bb0b_3944_cec4, 0x7_1a3f_1d2e_91de,
                0xd_ab8a_a93c_333f, 0x4_c4ce_4404_1baf, 0x1_cdf3_0dc4_b21e, 0xc_80e1_a3ec_9751,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x5_8616_6843_3069, 0x9_45a0_9da4_b3d8, 0x3_a7f4_1230_f972, 0xc_431c_6614_2434,
                0xc_6494_1d81_6fb8, 0x6_1f78_2c7b_2de5, 0x5_1302_6ce8_f9cf, 0x8_4f01_b810_e80a,
            ]),
            y: FieldElement([
                0x3_293e_7241_ef57, 0x1_9cd2_730a_d0c0, 0xb_2207_b69d_6a87, 0x1_4c65_103f_c299,
                0x0_cbc5_9363_3bc2, 0x2_9172_8d2a_64c0, 0x7_0053_09e4_f3c2, 0x5_517a_1653_8dd5,
            ]),
            k_xy: FieldElement([
                0xa_9a40_6f09_237a, 0x3_2995_421a_896c, 0xc_b2e0_833a_07a2, 0xa_57f9_1ce2_4997,
                0x1_c310_a53d_d317, 0x9_fad7_eb50_a081, 0x1_a9bb_ea4f_9948, 0x6_dd78_9047_9a7e,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xe_acfc_eb28_001e, 0x6_916f_f598_dbbb, 0xd_92c8_096f_1554, 0x0_98b4_004d_3e86,
                0x0_b2bf_78ff_b592, 0x8_e501_272a_0c49, 0x6_66e6_51a0_45ae, 0xe_0279_bae1_20d2,
            ]),
            y: FieldElement([
                0xf_9f45_39a3_bbfa, 0xb_ebc5_a162_b10b, 0x5_2ded_d96c_eae9, 0x6_37bd_57dc_c892,
                0xf_7782_3d36_0d14, 0x1_ceaa_5f47_0320, 0x9_8a1b_569d_1b06, 0x4_0536_2adb_d547,
            ]),
            k_xy: FieldElement([
                0xf_f821_b18d_9634, 0x7_ce53_6d13_0296, 0xf_bc79_275e_2579, 0xe_6624_0440_bd3d,
                0x6_cc18_a081_f9c1, 0x1_f1ca_518d_7d86, 0xc_f1e2_03b9_b145, 0x7_88f3_8b21_cdbe,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xb_3ea3_d749_db57, 0x4_f5bc_911b_9b6a, 0x7_27be_2c3a_5f20, 0x8_c113_1cc3_7548,
                0x3_4d13_b751_1c09, 0x3_3787_ec7b_5d19, 0x9_cf6a_cbc3_4a85, 0x3_b695_ee5d_a631,
            ]),
            y: FieldElement([
                0x2_0fb0_673c_2793, 0x3_8aeb_5d5f_c159, 0x3_41b6_4bed_60ea, 0xc_ff5f_1a06_f6eb,
                0xb_5339_6b2d_d112, 0x0_fb9f_7018_a640, 0x2_18e6_f61a_f30c, 0x2_6f14_b63d_d798,
            ]),
            k_xy: FieldElement([
                0x9_d5bb_9779_7cc9, 0x2_2759_baa0_1049, 0x2_9f71_e2f2_8f8f, 0x4_189b_be3a_01f8,
                0xd_e538_aa88_66ae, 0x8_e05b_da5e_a684, 0x5_1f55_db43_2006, 0x8_527f_f735_2283,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x0_1f2b_c131_37e8, 0xe_2694_4174_b58e, 0x0_63d3_b1b7_4cc4, 0x6_5502_e351_2d5f,
                0x8_6679_a276_767a, 0x5_b4b3_a70c_6647, 0x6_9b28_a087_6f3f, 0x0_d5d6_ee21_263e,
            ]),
            y: FieldElement([
                0xc_7d1b_4d89_f234, 0xc_859f_a2bc_459f, 0x6_cc99_37fd_3bee, 0x5_1923_122a_389b,
                0xf_6001_9ba8_62df, 0x0_e264_b3c6_2ae3, 0x7_4500_6d69_3a48, 0xf_7782_cd45_e666,
            ]),
            k_xy: FieldElement([
                0xc_9b44_494d_b636, 0xf_b1d2_7301_2f6e, 0x3_c3f7_d216_f6d4, 0x7_96bd_e196_234b,
                0x4_b38f_5b83_14ae, 0x8_b765_b796_156c, 0x8_739c_223d_9011, 0x6_225c_53a5_ec43,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xc_61e5_01bf_4ca5, 0x2_02f4_ddb8_5780, 0x0_e2f6_571c_bfdd, 0xe_518d_b81f_0373,
                0x4_3f3f_15f4_e448, 0x1_2d83_dec9_30d0, 0x5_b7cb_422e_be3a, 0x8_2f86_9d7e_d3fe,
            ]),
            y: FieldElement([
                0xb_005b_a94c_6a66, 0x1_85bb_de26_5dac, 0x2_6ebc_37f9_f4c1, 0x1_cc3b_76a9_264d,
                0xe_433d_5494_1ea3, 0x2_f7f0_761b_76aa, 0xe_7546_be39_f8d0, 0x5_11cd_2b00_7da4,
            ]),
            k_xy: FieldElement([
                0x3_e575_b8ed_2a47, 0x2_f378_f1b5_c3dd, 0xd_3c02_c17a_8fbf, 0x1_ae29_8f81_09ce,
                0x6_ff1a_27ee_a276, 0x8_17a7_b7e7_5fb8, 0x9_db26_2979_a117, 0x5_e65a_535b_a72b,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x7_b374_3038_bca3, 0xe_7815_aa7c_81c7, 0x9_5481_be36_5be4, 0xe_8f17_8142_0ab9,
                0x3_5e2a_784b_7c72, 0x1_f676_9fe3_c764, 0x6_bdfb_0e23_8408, 0x8_ee54_6134_4485,
            ]),
            y: FieldElement([
                0x7_53f7_9f49_c9b9, 0x0_2c2f_4db9_9bf6, 0xa_2462_26f8_7e7a, 0x4_f6cb_bcd2_237b,
                0x7_19b2_9814_975e, 0xf_ee96_6a2f_0524, 0xa_88e4_759d_e1e9, 0x6_fc03_acfd_a8e8,
            ]),
            k_xy: FieldElement([
                0x2_c402_c6ed_a4d1, 0x0_e8b3_ea35_d4ac, 0x0_8059_50b3_a072, 0x4_40c9_08be_a722,
                0xc_f95a_2e25_08a0, 0x7_50bd_f407_5cef, 0x8_94ec_56ef_d615, 0xc_0423_c411_82d1,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xe_26b5_bf6a_97db, 0x3_8667_776d_8665, 0x5_4412_d2f2_7977, 0x3_d735_3f4d_4c61,
                0x2_dd31_bbd1_372d, 0xe_403f_c997_7992, 0xc_9b09_9125_f48d, 0x3_70b8_f1e2_018d,
            ]),
            y: FieldElement([
                0xf_0f55_e230_3272, 0x9_7b6f_b0cc_6583, 0xe_8f80_e8f3_21a0, 0xc_8528_965a_bebc,
                0x8_8a1f_806d_19ba, 0x8_6d88_e77d_059b, 0xb_8163_7254_1402, 0x2_0fa1_c8d8_50ec,
            ]),
            k_xy: FieldElement([
                0xe_298a_97bf_ca7f, 0x4_86e6_8119_25d5, 0xd_1f6b_65ab_3bc4, 0x8_c7b2_76f4_a44e,
                0x4_a93e_70b3_2425, 0x8_5397_ab22_09a0, 0xd_1837_b93d_36b6, 0x2_247f_27a3_48b8,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xc_46fe_b3b0_862a, 0x5_ddd5_9351_4c07, 0x8_fc00_c1ac_aee3, 0x9_93dd_f275_165a,
                0x6_c99c_5f7c_2da8, 0x9_11ab_d1af_1fe4, 0xa_0d64_abc4_acc3, 0xc_894c_2da4_c652,
            ]),
            y: FieldElement([
                0xa_0ca9_2aba_248d, 0x6_3865_ffc7_7e0c, 0xc_1b78_361b_5fa2, 0x5_a970_1326_2b9c,
                0xd_0325_cb59_65fe, 0x3_e646_3a7b_d58e, 0x9_b8b9_3f8b_7214, 0x2_2fa5_5d46_2bc7,
            ]),
            k_xy: FieldElement([
                0xe_a9f0_9371_d2ac, 0x1_4a0e_ddc3_7ce1, 0x3_d1ce_0ad0_5cb1, 0x5_6565_a900_2628,
                0x0_425c_7cf3_b50d, 0xb_8f04_bc1c_1ea3, 0x5_a904_9852_a6e2, 0xd_91a1_2e1a_785b,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x5_c1ef_1081_175f, 0xf_f7b9_7a70_9b4e, 0x6_a639_47f8_ddf0, 0x0_6a9f_6ee5_a066,
                0x5_e51f_60bb_4a12, 0xc_c30d_a662_f216, 0x1_da5a_8c94_7ac0, 0x2_11fe_7822_094f,
            ]),
            y: FieldElement([
                0xd_1bea_101a_de6f, 0x4_e7f4_e0bc_f6c7, 0x9_5e7f_8d56_f2ef, 0xe_5ecc_6acb_d505,
                0xb_2400_c9ae_da09, 0xe_1dcd_edd5_3cb2, 0x0_3a67_b0ea_d23e, 0xe_9394_c1a0_2950,
            ]),
            k_xy: FieldElement([
                0x3_42a7_5e75_1938, 0x0_1c4e_4b5c_ed6c, 0x5_f9ec_5b3c_8686, 0x6_e6e3_b5fa_34a6,
                0x1_9463_e753_bf5d, 0xe_fa70_eab5_0722, 0x4_bbfe_6792_13b5, 0x1_65fd_689b_276c,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x2_f3e6_9a4f_2616, 0x6_e817_9c4e_a21e, 0xc_a558_7eb0_f94c, 0x4_3abf_2a93_d86d,
                0x9_d789_11ea_b388, 0x6_99ce_8f38_bc84, 0xb_3233_69f6_f380, 0xa_1a3e_9621_d992,
            ]),
            y: FieldElement([
                0x4_0e10_02ec_b8f3, 0xe_fba1_3450_a7dd, 0x4_1319_01b9_2663, 0xb_816e_5471_c26e,
                0x6_d2e3_208b_df45, 0x3_f89e_eb3f_6377, 0xb_42d8_50aa_120b, 0x5_a6ea_0e3d_55b1,
            ]),
            k_xy: FieldElement([
                0x4_15e0_8a25_1f0f, 0xf_59e1_d6aa_c635, 0x2_3008_df03_16f8, 0x4_76cf_41e8_88ac,
                0x3_6451_4ee4_0277, 0xd_a5fd_8613_6aa6, 0xc_89f5_6738_faf2, 0x4_5982_d8a2_740f,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x4_d60f_6d3b_7e03, 0x6_d161_8753_c3be, 0xa_6777_1c4a_58b7, 0xb_7317_c790_6232,
                0x0_d293_59a6_af47, 0xd_10a0_406b_e385, 0x4_6e1d_44b0_0a12, 0x5_da24_6aee_8643,
            ]),
            y: FieldElement([
                0xf_d8ce_54e9_6ee9, 0xd_7809_8560_76eb, 0xf_e70b_9471_501e, 0x8_2dc8_d059_9575,
                0xc_885f_f511_894b, 0xd_2251_85d5_5fc1, 0xa_9320_6fb0_318f, 0xb_7fc9_fe62_9d26,
            ]),
            k_xy: FieldElement([
                0xa_74e1_f5fc_2008, 0x5_6d16_a5cd_b84d, 0xe_233e_ac57_8c46, 0xf_4189_2ee5_d210,
                0xe_2cf8_5f1e_31b3, 0x5_4174_2ca4_5565, 0x5_7c2c_267b_b790, 0x1_7d42_941c_2289,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x0_44eb_9477_7022, 0xc_c3cb_dd94_52d5, 0x6_6cce_31cf_cff4, 0xf_7b55_792f_82bb,
                0x1_5f62_0e53_4ba3, 0xf_8935_1292_d63b, 0x5_c03d_f891_1f55, 0x2_74ec_2819_20df,
            ]),
            y: FieldElement([
                0x5_bd59_e0a6_e3c7, 0x1_cce0_72c5_81ea, 0xf_263e_54b3_d81b, 0xa_b2f4_d012_6587,
                0x7_ff89_972f_d044, 0x3_d3d1_4c2f_3383, 0x2_0924_2583_6633, 0x7_20e6_e61f_d335,
            ]),
            k_xy: FieldElement([
                0x6_98de_3319_922d, 0x5_903c_9767_3be2, 0xc_c176_72b1_1bdc, 0x3_7e08_8c28_3621,
                0xd_6ca4_4170_2ef2, 0x3_2bf4_7e26_d087, 0x5_6f15_1b7b_e990, 0x9_8b49_9839_64a9,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x1_9ca2_a4bc_e30f, 0xa_d142_03e2_c929, 0x9_4209_d91d_f6ca, 0x2_c658_6f58_030b,
                0x3_3e21_04ee_171f, 0xa_282d_06bf_ce0b, 0xe_f466_2b89_f0bb, 0x9_b1d4_fbfb_11b0,
            ]),
            y: FieldElement([
                0x5_8d62_ef0f_8054, 0xe_4894_a007_037d, 0x5_45ea_235f_31ad, 0xc_7bf4_853e_ef26,
                0xc_76a9_0aca_4c8c, 0x3_95d6_9898_b9ed, 0xa_2301_e16f_5ed3, 0x0_fa4a_b2b8_b59f,
            ]),
            k_xy: FieldElement([
                0x9_2e40_9fc7_bef4, 0x9_46c3_1539_5580, 0xb_9212_e015_6c82, 0x1_1055_25a7_8430,
                0xe_fd5f_be09_66bf, 0x3_993e_560e_d44b, 0xc_8ecc_ab6b_f4f8, 0x9_0089_6302_4769,
            ]),
        },
    ],
    [
        AffineNiels {
            x: FieldElement([
                0x4_480d_c89d_ab9e, 0x1_71f2_cf4a_00e2, 0x2_a686_3fb2_2f3d, 0x8_fb2f_cdc1_e5bf,
                0x8_00e6_b68f_ab37, 0x6_dc47_911d_2d35, 0x9_138d_aea7_65d0, 0xc_c62c_0e9f_c1af,
            ]),
            y: FieldElement([
                0x0_ff4c_e481_2863, 0x1_5ba5_2398_929c, 0xb_880e_ab1a_7db8, 0xa_0473_98f7_bcaf,
                0x9_eeb4_cca5_87e0, 0x9_d8a0_a041_7d37, 0x1_7e3f_0e9f_6610, 0x3_ea01_895b_2155,
            ]),
            k_xy: FieldElement([
                0xe_a47e_c450_480a, 0xb_0b65_864e_16b5, 0x4_a020_c8d9_d8bb, 0xc_0fe3_8d1a_cb21,
                0x8_5072_b77e_add5, 0x1_0c33_18f5_c476, 0x6_8ebb_22cf_a08b, 0x6_c0ed_5c0d_d5e6,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xc_d20b_7a28_c272, 0xa_46f0_3aa5_e54d, 0x6_8e68_effb_959b, 0x6_8594_beb3_e2fa,
                0x8_c1f8_4627_bb01, 0xf_f89b_445b_3ee1, 0xc_e925_a677_eb82, 0xd_a36f_5d6f_dce6,
            ]),
            y: FieldElement([
                0x9_d88b_2d8d_4079, 0xe_9e1a_95d1_d8b4, 0x1_3446_eab0_71b2, 0xc_9033_3813_5b3a,
                0x1_465d_9937_2af4, 0x8_1de5_bf84_81fc, 0x8_5a2b_6af9_76ce, 0x5_7ccb_9bc1_41dc,
            ]),
            k_xy: FieldElement([
                0x5_3249_728e_73f3, 0x0_ef89_66a9_d623, 0x4_b164_c23d_1550, 0xc_853c_f157_3428,
                0x1_cbf2_c697_cc66, 0xe_b495_28c8_293f, 0xf_fadb_1278_2923, 0x5_1652_559f_6f24,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x9_aa98_3a87_68bc, 0x5_b63c_0e10_b2a7, 0x9_880a_64d9_c1ef, 0x1_ceee_38a4_b16e,
                0xd_d84d_65d4_c156, 0x1_6a48_b1c4_875f, 0x4_674f_82b1_e4db, 0xf_1438_5a68_43df,
            ]),
            y: FieldElement([
                0xd_9283_7eaa_56e1, 0x6_11f4_7f22_5734, 0x9_d006_8deb_fbf7, 0xc_5518_8305_aeb9,
                0x2_5721_60bc_681d, 0x6_7f02_24a4_28c3, 0x8_2c77_f47d_240a, 0x9_cc9b_bec9_d0bb,
            ]),
            k_xy: FieldElement([
                0xc_5b6f_a47c_0611, 0x1_1e0c_9210_b5c1, 0x5_0aa6_622e_7b3a, 0x2_6e53_0424_ff3c,
                0x8_5818_efb3_bdda, 0x6_ee94_cfa1_31fe, 0x6_db77_3c7d_3868, 0x3_139c_0cc0_dd93,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xd_a570_32ff_e20d, 0x1_be05_140e_b7fe, 0x9_e545_b426_234c, 0x2_aa35_9173_0c0b,
                0xa_63a1_d145_55f4, 0x5_13ab_d4ac_d58f, 0x7_28c3_49a0_87c8, 0xb_3079_4024_5d63,
            ]),
            y: FieldElement([
                0xe_42d8_204c_2c53, 0xc_c1e4_4312_eb6e, 0xb_02ee_d6d7_dc2b, 0x6_2d6c_cc42_4f95,
                0x8_c20f_0948_f9d3, 0xd_6a49_bfe8_2178, 0x9_60d0_1b01_f232, 0x0_5ddc_599d_a5f6,
            ]),
            k_xy: FieldElement([
                0x8_1f24_aa6e_4118, 0x7_94b7_a115_0a1a, 0xe_f21a_c943_e4b4, 0xa_f17a_1e56_a0ff,
                0xd_cc79_4ac0_dc9b, 0xe_dc27_18c4_8f90, 0x3_32b0_a7ef_37e5, 0x0_230a_c751_2678,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xc_bde7_4434_2ee5, 0x3_2d8c_9b36_8fec, 0xb_e528_28b8_1c7b, 0x0_d6e9_e70c_c854,
                0xe_45f1_336d_39d2, 0x2_cfaf_cf6c_11d2, 0xd_a542_3695_6836, 0xd_7e10_ce62_d940,
            ]),
            y: FieldElement([
                0x6_3ead_73a9_f95f, 0x7_d348_1cb1_2b5b, 0x8_4082_b612_0305, 0x4_93d6_f90a_8dbe,
                0xf_da2d_40f3_4080, 0x1_623a_4bf0_be34, 0x7_1e9a_9db9_cfa0, 0xb_4974_6ccf_508c,
            ]),
            k_xy: FieldElement([
                0x1_bbd5_acf7_f3ae, 0x5_6c0b_fe24_f371, 0xc_e87b_8150_bf22, 0x6_6dfe_fe65_28ff,
                0xa_b461_43e9_c652, 0xf_7381_0ef9_35cf, 0x6_fc71_5c3d_51c9, 0x2_ee6c_1882_8f88,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xd_0997_4ec2_1fc1, 0xe_e048_cd99_685c, 0xe_2438_02c9_9083, 0x1_bc8d_f17e_fa76,
                0xe_06b8_6982_42f9, 0x6_42b6_ff18_8c39, 0x0_e672_e9b0_9ee5, 0x0_a515_7d1d_031f,
            ]),
            y: FieldElement([
                0x7_8229_0080_20ae, 0x9_24aa_2ad5_4a06, 0x0_408c_e8d8_5f72, 0x9_0310_19ab_7c9d,
                0x9_dd21_495a_2c48, 0x8_ec01_a49f_d7c5, 0xc_8e8a_c693_31bf, 0x8_885c_dace_33b4,
            ]),
            k_xy: FieldElement([
                0x4_eab2_04e2_41c8, 0x6_136d_23db_9268, 0xc_c35b_bfc1_0d8a, 0x1_d34b_2025_8c50,
                0x0_b3ac_ae3a_4d1d, 0x7_9fa1_e479_19a4, 0xd_34da_1578_e185, 0x9_208b_5dab_239b,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xb_5452_e0e2_f4ca, 0x5_9961_f0d6_779e, 0x7_38d4_1b4a_82ae, 0x9_028d_8b77_14bb,
                0x5_9bde_5bc6_6411, 0xa_6aea_90d4_7797, 0x2_cf61_bb5b_a34c, 0xe_6d8c_77c8_a86f,
            ]),
            y: FieldElement([
                0xa_39ca_f8d3_0826, 0xd_d85a_d8a8_4bb4, 0xb_6df7_fd35_5177, 0xd_e490_fd75_8784,
                0xd_18af_a4ec_594d, 0xa_8023_78cb_5d18, 0x1_ed86_c527_1785, 0x4_65ae_1d10_b3bb,
            ]),
            k_xy: FieldElement([
                0x5_a98e_0683_d7e3, 0x2_b1ad_d1eb_a7a0, 0x2_e1c0_b41c_7a9f, 0x1_9e4e_f126_f682,
                0x0_ecb0_5e23_0225, 0x3_bc3c_e514_a6ec, 0x8_67dc_d102_146e, 0x1_1a0e_e5e6_cb60,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xd_45de_d31c_3a1f, 0xb_65a6_ec17_f329, 0xa_8ee1_08a3_8018, 0x0_a894_78ba_1b21,
                0x7_2c95_916d_44f1, 0x5_25ae_7c29_dc86, 0xa_93ab_2aff_f6e8, 0xd_2464_3d88_6133,
            ]),
            y: FieldElement([
                0x7_bdbc_8bce_e4fa, 0x2_dffc_bf11_ae3d, 0x4_023a_9baa_1340, 0xa_b3b0_29fa_8728,
                0xc_26c3_cf4e_2d92, 0x5_3662_242f_60e3, 0x3_ee84_7f57_8574, 0xc_5dd2_d2dc_15f9,
            ]),
            k_xy: FieldElement([
                0x8_1731_c55c_2877, 0xd_7435_2839_de17, 0x8_5cf3_9d45_a7a6, 0x6_5931_4c75_d64b,
                0x2_f076_a311_0072, 0xa_55fe_1b66_7e7c, 0x4_5305_b4b4_bd36, 0xc_2f63_7ba5_24e1,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xc_8340_e2c2_f30a, 0x4_8dc1_3e7a_c19f, 0xd_85f2_4dc1_92e0, 0x8_f3d2_9a24_ac49,
                0xf_5ecb_05b8_39c1, 0xc_1204_8b81_efc2, 0x4_dab1_110f_3466, 0x0_aada_4ccc_4487,
            ]),
            y: FieldElement([
                0x9_70eb_f7f0_e52b, 0x1_df29_3e56_d390, 0x7_832b_9c5c_abbb, 0x8_57cd_3108_ceef,
                0x6_7364_6959_3d55, 0x8_ccf1_6e7d_ae6c, 0x1_b475_3db2_8488, 0xc_92eb_5db6_73b5,
            ]),
            k_xy: FieldElement([
                0xc_4380_3580_b3be, 0x9_8d6d_ff83_2c28, 0xc_7f91_dc69_1d10, 0x7_6387_957b_7088,
                0x6_8697_7b75_3677, 0x9_0de3_d40d_8c48, 0xc_13fc_e99d_abdf, 0xd_a86e_3c74_2e3b,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x5_7b59_00c2_6059, 0xf_6752_234a_acd6, 0x2_fc1c_cdba_e6f1, 0xf_29e1_59fd_d137,
                0x3_a738_a26d_b6f3, 0x3_f9be_65af_4898, 0xb_9e40_71bf_e1d9, 0x6_f359_3888_40bc,
            ]),
            y: FieldElement([
                0x1_9396_d8c8_fbda, 0xd_287b_dd48_300e, 0x6_9fc0_82b1_a9fa, 0xf_9e31_4198_ee29,
                0xd_3cd5_333a_0b24, 0xd_ffe3_0beb_2b2b, 0xf_bab6_8b79_2d66, 0xc_dc4e_a211_d748,
            ]),
            k_xy: FieldElement([
                0x5_78e5_25bb_d19c, 0x4_77a2_e174_470e, 0x8_b848_adb7_8b62, 0xb_3706_e6e1_6933,
                0xe_6a74_aa94_7ee1, 0x9_6bf2_1667_376b, 0x1_f628_3f29_ab7a, 0x5_b6ef_5b5d_2b99,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x4_8ef5_fd7c_6c48, 0x7_33a6_27e3_8fcb, 0xd_30f7_367a_8c6f, 0x1_6e1b_49f0_7cbe,
                0xe_8ae1_8d66_db9d, 0x2_8fdc_4649_837d, 0x0_2913_fea2_811f, 0x9_ab8c_c4bb_a436,
            ]),
            y: FieldElement([
                0x4_3d82_a93a_8833, 0xc_cc45_8a0d_5c76, 0x8_c400_c005_6db7, 0xb_1d10_b059_aa0d,
                0x9_df23_80a1_f5a9, 0xa_2cc0_a4e9_8f7c, 0x9_527e_fa58_6cb1, 0x0_c343_de6a_c7d9,
            ]),
            k_xy: FieldElement([
                0x0_f461_fc1a_05b7, 0x5_3358_9ad2_1b09, 0x5_6e1b_03b5_7bd0, 0x8_2a13_07f8_8ef4,
                0x2_e68d_94db_be4c, 0xa_9947_75c7_95b1, 0x2_712a_4eff_2f86, 0x9_4844_39e4_3370,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xf_c4b1_2b48_b5bb, 0xb_1710_6a07_6a75, 0x7_892b_9b0e_3c70, 0xf_81e8_1aa1_c6ef,
                0x2_ee3a_42fa_e16e, 0x5_62ad_0a65_4fb2, 0x6_26d5_3bd4_3920, 0xb_3a77_e8a9_237b,
            ]),
            y: FieldElement([
                0xf_3ff4_ee2b_efb8, 0x1_c6ce_3013_0cec, 0x1_fdd7_f929_941a, 0x8_1ba6_8e23_b391,
                0xc_757f_b4ce_c115, 0x7_86fd_fb62_5edd, 0x4_f6e7_880f_8c8a, 0x0_8adc_ee7b_ac48,
            ]),
            k_xy: FieldElement([
                0x9_195a_e75c_a1dd, 0x6_865a_bb34_00b3, 0xa_5c77_fa7a_5f99, 0x6_1729_e7e1_dc8b,
                0x2_e021_64f6_aa87, 0x0_eb77_3a95_9dcb, 0x8_47e2_f77b_1188, 0xc_7f52_292f_d9dd,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xd_a56d_a80c_9d66, 0xf_9aa7_48f1_06d9, 0xe_0bd6_1d01_4b6f, 0x4_2161_4ff0_9ba4,
                0x5_e129_ab3d_faf9, 0x9_fd9e_171a_b861, 0xe_e4cc_302b_9cde, 0xd_bc72_124a_913c,
            ]),
            y: FieldElement([
                0xf_36c5_0188_b850, 0xa_5afc_e63b_d2dd, 0x3_4fc9_fe07_fbfd, 0xf_1990_6039_c28c,
                0x7_8112_de84_09fe, 0x8_39f2_09c9_2efb, 0x0_62f6_f83d_845b, 0x9_0900_12dd_383e,
            ]),
            k_xy: FieldElement([
                0x8_5545_7dd1_8255, 0xd_6960_ef36_026c, 0x2_42f1_caf2_732c, 0xb_8a8f_14e8_3b35,
                0x6_94b1_32b5_86b9, 0x5_95e3_3079_23cf, 0x2_f883_d1cf_6ae3, 0xb_76b6_47bf_ef8b,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xf_5bc9_b242_22a9, 0x8_05de_670f_369f, 0xd_7275_b7f7_e3dd, 0x2_519f_32d8_82a2,
                0x8_0ea2_1b40_fcb7, 0x3_b71f_72e2_3dc5, 0x7_b641_a9e2_5690, 0x6_37cb_8f70_9dee,
            ]),
            y: FieldElement([
                0xb_7a07_253f_3704, 0xd_db89_f690_c4bd, 0x3_e62b_4b7f_ff9b, 0xc_675b_4ae1_39c0,
                0x7_00e1_78e2_55ce, 0x0_e01d_77d3_e47b, 0x9_9c16_0029_73dd, 0x7_1bf6_b29b_93f5,
            ]),
            k_xy: FieldElement([
                0x9_8ec1_fac0_f394, 0x2_f5c2_220b_5127, 0x2_f79e_269c_fccb, 0xb_bd0b_ec3b_e4af,
                0xc_508e_ea92_cf20, 0x2_be33_26f1_e012, 0xd_a5be_2a00_2dee, 0x5_f02c_92fb_cb76,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x5_6c7c_bae2_bbb3, 0x7_4fc6_a8dc_d786, 0x2_0882_9c9f_454a, 0xa_30d4_2bfa_0861,
                0x5_79ef_33d0_c470, 0xb_f508_df63_a303, 0x8_78d3_760c_3109, 0xf_2add_96c9_f774,
            ]),
            y: FieldElement([
                0x8_d978_2007_5dbd, 0xe_9788_5866_f3d1, 0x6_63a2_9f4b_5416, 0x7_840f_5b99_0df6,
                0xf_ce80_a96a_de1e, 0x3_4e9d_85ab_56eb, 0x2_78e9_2291_0dc9, 0x2_1603_e93b_92f8,
            ]),
            k_xy: FieldElement([
                0x3_8fe9_ece7_5e4b, 0x6_395f_015d_367c, 0x0_fe3a_4c92_47ed, 0xc_2295_53ab_1c29,
                0x2_3441_f53b_13f5, 0xb_3522_149a_da22, 0x8_ca8a_0471_fe65, 0x2_5806_3864_1c70,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x3_55bd_d53c_f595, 0xb_62dc_abf7_638f, 0xc_96ee_9f8a_ced5, 0x0_6f8c_04b3_a81b,
                0x5_ad97_5ab6_5fbc, 0x2_ca9c_096f_1045, 0xf_f206_4b3d_7593, 0xf_1e09_b0b8_e4cc,
            ]),
            y: FieldElement([
                0x4_11bd_0ff2_c720, 0xd_3291_035f_1731, 0xc_a373_e239_ed6d, 0xd_b5aa_7e1a_a354,
                0xc_7450_dea1_7a27, 0xe_badc_c8fc_37e8, 0xf_822a_85b3_5962, 0x2_527b_c0a7_f1f3,
            ]),
            k_xy: FieldElement([
                0xe_72ff_c709_6f75, 0x0_410c_561a_1f87, 0x1_5eba_b9d7_12c1, 0xa_71a6_9471_ba09,
                0x1_1e4b_e219_da8a, 0xd_0489_7fff_33ba, 0x5_2694_51a2_b68e, 0x1_9534_6b3a_23e8,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x0_7592_6597_2fd5, 0xf_beee_2ced_5624, 0x0_8229_8e24_93de, 0xf_a620_d6cb_1921,
                0x5_8d72_4081_d91d, 0x1_5644_044b_39c0, 0xb_bb5a_d925_1b65, 0x0_ebe1_f9ee_255a,
            ]),
            y: FieldElement([
                0xf_5960_9bae_cde3, 0xd_75f6_cb27_8a58, 0xa_5b47_bd80_2ee3, 0xc_8fb8_3fd9_655d,
                0xb_0de0_8de9_7396, 0x5_5873_5fd4_a91a, 0xd_6adb_1f08_8803, 0x4_4e04_fa08_eb8b,
            ]),
            k_xy: FieldElement([
                0x3_b7c3_e9dc_bccf, 0xa_b6d4_7957_8632, 0x1_a434_76fd_6f79, 0xd_a4dd_243e_3119,
                0x4_8d26_6e8c_746c, 0x1_ef94_b73f_6070, 0x3_df3d_f090_0d3e, 0xe_95b3_69a7_5896,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x3_a850_b1e9_57ec, 0x2_0c9a_6db3_3a38, 0xf_fee0_ae0b_a515, 0xa_8460_7432_a5ba,
                0x7_325b_82ee_225c, 0xd_01b8_5f42_1831, 0x8_602e_a517_3ad6, 0xe_853f_5f51_8893,
            ]),
            y: FieldElement([
                0x7_2f80_3211_abe4, 0x3_4a90_eccb_35ae, 0xc_57a7_f4c7_f57a, 0xc_4e7e_3e5a_4da2,
                0x3_c04b_3239_f7e5, 0x9_2201_1de0_aca4, 0xb_a8fa_d020_386d, 0x4_c9aa_9935_3d77,
            ]),
            k_xy: FieldElement([
                0x8_4758_90e5_58f1, 0xa_fa39_859f_efbb, 0x6_4336_231a_7752, 0x4_d5e4_c587_00ef,
                0x4_6478_e2f3_a7de, 0x5_e21d_8a33_51e0, 0x4_0bce_3174_6977, 0x0_b962_9840_7e4e,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x7_018c_45bc_d41c, 0x8_d4cb_7e91_50bd, 0x6_b543_2486_43bd, 0x1_c2eb_9fc4_d046,
                0x6_4d2d_82a5_fb15, 0xb_76a4_7bd2_bd19, 0x4_d57e_dda4_3c60, 0xb_d2a2_b7f6_2941,
            ]),
            y: FieldElement([
                0x1_0427_6bb0_2c4c, 0xd_924d_5a0d_345b, 0x1_69fc_0238_62a5, 0xd_cee0_78c1_727c,
                0x9_0855_e7b0_0928, 0x5_d881_4dda_10f7, 0x6_6906_fc7e_008c, 0x6_4476_5dd6_a30d,
            ]),
            k_xy: FieldElement([
                0x9_111e_3196_302a, 0x9_e648_0415_34fa, 0x3_ac3f_f689_d4a2, 0xd_1e67_3635_7c4d,
                0xf_5365_332a_6f3a, 0xa_f0a0_7132_4b1e, 0x4_a2a4_43b7_2251, 0xa_9d8a_e3ea_f9da,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xd_54dc_f7ac_0520, 0x8_2242_2a4b_8439, 0x6_444f_cc6e_8f5c, 0x5_4162_1a11_9f65,
                0x2_d046_7331_65c4, 0x1_d07a_78ee_981c, 0xe_90f7_d6e7_31da, 0xb_8151_6a2f_f3ad,
            ]),
            y: FieldElement([
                0xf_c0e3_60b8_ebe8, 0x3_5793_5015_6af1, 0x9_9cab_f5df_cf2a, 0x3_e272_315c_8d9f,
                0x9_2213_f3eb_2bc0, 0xb_f62e_ef4b_1067, 0x4_022c_4f02_bf19, 0xe_3cd3_3d4b_405b,
            ]),
            k_xy: FieldElement([
                0xb_625e_71aa_f164, 0xa_1e36_947a_9197, 0x1_72c4_4a46_a7e0, 0xc_106d_1175_830c,
                0x2_addd_b3fe_93da, 0x1_19c9_ac6e_fcde, 0xa_d51a_70c4_914a, 0xc_aa34_5bde_b40f,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x9_a31f_df42_1d26, 0x6_3714_6ae5_9649, 0x2_75dd_8e12_0209, 0x7_b01c_be30_e16b,
                0xa_e864_78d5_a78a, 0x6_b662_e606_a440, 0x7_350d_cbcd_8bb9, 0xc_cea0_c6b8_ed93,
            ]),
            y: FieldElement([
                0x3_66cd_c240_b901, 0x7_73d8_af02_5180, 0x1_e7d5_e55e_dd0f, 0xd_3564_b8e5_9355,
                0x8_e450_8a48_16cb, 0xe_637b_447f_1f57, 0xf_a308_f8a6_cda1, 0x2_26be_30d0_e7ee,
            ]),
            k_xy: FieldElement([
                0x9_73d3_26c7_6d2d, 0x6_c4b3_d56c_96e4, 0x4_7ce6_7e3f_7352, 0x6_13eb_49cc_35f7,
                0x9_b850_9ce1_604a, 0xe_f117_50e0_388a, 0xf_7a5a_6fbc_a839, 0xb_61c9_7f76_33f9,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xc_8919_7bfe_5d41, 0xa_bae4_4be7_96e9, 0x0_b560_984c_c7c9, 0x8_bc82_9502_c7ca,
                0x2_173d_44b8_165c, 0xf_5f56_1d94_9035, 0x3_165b_8317_0bbc, 0x2_1aea_9c69_de83,
            ]),
            y: FieldElement([
                0xb_a390_4016_58d5, 0x8_e017_d7d8_5d61, 0xd_d25e_2c3e_238a, 0xe_e003_e445_153d,
                0xd_c067_61b5_4151, 0x0_f1cc_15ac_7c90, 0xe_baab_d7a3_394f, 0x4_2097_c947_e804,
            ]),
            k_xy: FieldElement([
                0x4_9168_d119_4340, 0xb_7e36_d46f_d2e8, 0x3_ef71_562c_e68a, 0x9_0491_62d9_518f,
                0x6_ef31_4e68_0e0f, 0x4_ec8a_d771_4330, 0xe_b1fd_c944_eb31, 0x1_0a62_30e2_ebcf,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xb_6bf1_ca8b_6f8f, 0x6_c534_eb7f_6a56, 0xf_7be6_051d_8544, 0x8_4488_2bec_4ba6,
                0x0_1093_9164_a015, 0x7_d86d_44ec_0838, 0xe_ef2d_1933_2817, 0x4_9318_3cd5_e62c,
            ]),
            y: FieldElement([
                0x0_e573_a068_4256, 0xe_acdc_bac4_3138, 0xa_cf00_fb32_60fa, 0xa_b6b9_93ba_1715,
                0xb_b245_d2e9_f607, 0x7_a06b_12de_c08a, 0xa_91f0_cc6c_5020, 0xc_df85_7639_ba65,
            ]),
            k_xy: FieldElement([
                0xa_c6b5_d2a9_e6ea, 0xe_63f9_7168_c486, 0x4_de7c_c57f_d687, 0xa_7693_b665_2869,
                0xc_8ae9_749a_660f, 0xa_555e_73db_5dc6, 0x2_d4cd_4ffe_d1ea, 0x5_b56f_cbc5_fffe,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x3_dd6f_b121_4480, 0xa_8890_5dfe_3bdf, 0x9_5f0b_7077_f28f, 0x7_23a4_8a92_9dfb,
                0xe_a8b2_f8af_5c13, 0xe_3d3b_8dab_457e, 0xd_1ee4_7220_9be1, 0xf_126f_7859_4b09,
            ]),
            y: FieldElement([
                0xc_5cfd_8b46_31e7, 0xb_5a25_d5df_d414, 0xf_ea4e_e052_e3d5, 0x9_edc6_6a48_8a6b,
                0xc_7946_93c2_b217, 0x3_aa5b_b21c_a61c, 0xd_7a28_8bc0_e454, 0xb_f2bc_d6ed_3486,
            ]),
            k_xy: FieldElement([
                0xc_5df1_cbe6_77aa, 0xd_c4f3_4f42_30af, 0xe_7c8a_48de_b8d6, 0xb_ec80_b277_03b5,
                0xb_f095_b62a_466e, 0xf_811a_833d_149f, 0x2_2544_72dd_78f8, 0xe_21ff_ff08_7b2f,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x6_8e19_ac32_590c, 0x4_d5db_9664_332a, 0xb_2078_4a98_305d, 0x6_415f_5828_1b81,
                0x9_7453_9050_8f2f, 0x8_35df_af17_b4e2, 0xb_84e4_c780_578d, 0xa_3489_bd02_23ea,
            ]),
            y: FieldElement([
                0x9_2baf_5d80_2007, 0xc_269e_5f37_9b4a, 0x8_1541_0780_1f30, 0xc_9bce_0c91_3fb0,
                0xf_08ea_3b12_fb3f, 0xe_15b8_7461_c066, 0x9_9510_c71d_c8c3, 0xf_a9b5_13f8_f6ed,
            ]),
            k_xy: FieldElement([
                0x4_e114_e4c5_b2b9, 0xb_1699_324b_b1a6, 0x5_ce01_7b4a_fdf2, 0xe_4495_fe8c_4941,
                0x1_04f0_9986_812d, 0xd_d61d_8e7d_7881, 0x4_37f3_f93b_0d6c, 0xe_738c_95f9_9bf0,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x8_1bee_25d7_2f4e, 0x5_4b36_c428_2ad8, 0x3_76b4_706a_c2d2, 0xc_cd48_1d35_8321,
                0x0_e2cf_aa4e_953f, 0x6_7532_408c_8bd7, 0xc_9b20_8798_800e, 0xc_fd7a_a443_9cc0,
            ]),
            y: FieldElement([
                0x9_75d2_43ac_8cfa, 0xd_fe7c_06c3_b8de, 0xe_32e8_6b07_6bd5, 0xb_1d3f_4945_3530,
                0x2_82f6_96e1_deb5, 0x0_47af_b057_cf82, 0xd_db9c_f7cb_317f, 0x9_0b67_ffc4_d593,
            ]),
            k_xy: FieldElement([
                0xc_e648_2bd2_17d0, 0x1_2895_46aa_9ee1, 0xa_1d14_2085_bd27, 0x6_0bda_cec1_663c,
                0x2_518a_de91_a372, 0xa_7aee_7693_333c, 0xf_955e_4e2c_6b1a, 0x2_9666_9f58_483e,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x8_049e_1bc9_2464, 0xd_32fc_65c3_72ce, 0x3_b1be_d2cc_ae0b, 0x5_aa25_ec95_f192,
                0xe_cd4a_9da9_eff5, 0x5_576b_6095_4fdb, 0xd_ba8f_0f09_8466, 0x7_8a8d_0c07_2e8c,
            ]),
            y: FieldElement([
                0x2_b195_672e_c311, 0x3_a9d4_72ab_d972, 0x9_9b3f_7d47_bb7a, 0x1_e915_b47d_2bba,
                0xe_e135_5e2a_5bca, 0x4_3c13_d5b0_eb8f, 0xd_900e_ee19_9185, 0xf_30e7_5488_999a,
            ]),
            k_xy: FieldElement([
                0x1_3ff2_c3a4_164f, 0xf_0a8f_9edc_cabe, 0x5_26cc_c370_836f, 0xc_2fb9_c10b_9960,
                0x8_a8a0_4546_b013, 0x6_a5fc_148a_7d48, 0x7_0d69_8cf3_1781, 0x1_083b_5c55_82b4,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xe_294b_e2da_79f3, 0x4_2c74_9a09_c094, 0xb_49c9_89c5_b130, 0xb_ea9e_6c17_030b,
                0xf_e0d6_2c56_3d7d, 0x7_1794_fad8_c07e, 0x0_08a4_7681_3916, 0x3_9a8b_01ae_9531,
            ]),
            y: FieldElement([
                0xd_36af_b6ae_5efa, 0x1_0d72_afe2_26ab, 0xd_ae20_453d_09b0, 0x8_c7e4_155a_4372,
                0xe_41f1_6c68_de35, 0xc_e3ac_3139_872a, 0xd_5731_b9c7_5e99, 0x6_9edb_8f4b_d53c,
            ]),
            k_xy: FieldElement([
                0x3_aad6_916f_df89, 0x4_7454_7852_1434, 0x3_8ff5_395d_83b0, 0x4_9b6c_5450_6b61,
                0x3_b415_1c8e_85c9, 0x9_9668_c7b3_4517, 0x3_da3a_fd51_5084, 0x0_b108_78e9_d480,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x9_73ec_d344_3ca0, 0xa_d2b9_a0b7_166c, 0x6_42cf_df40_b4c7, 0x6_a6c1_be2d_0c3c,
                0x5_9925_58b6_832b, 0x4_a2b6_2e60_6961, 0x5_1951_8656_a217, 0x0_4846_14ea_2796,
            ]),
            y: FieldElement([
                0x2_165d_8098_e9ec, 0x3_6e51_1b85_e862, 0x7_ad1d_892d_cdc0, 0x3_243b_f6b3_b866,
                0x3_5dd5_8eb6_1c5b, 0xd_2e56_4b1a_ef4c, 0xd_a7b3_a72b_39b3, 0x9_55fd_4716_8dc2,
            ]),
            k_xy: FieldElement([
                0x4_6071_4ea5_c142, 0x9_cee9_9a2b_6feb, 0xb_3be5_8fad_1640, 0x0_0047_8025_cdc2,
                0x3_0c9b_ea73_1822, 0x6_25c3_f1f4_18eb, 0xc_20cb_63de_6348, 0x0_86cd_30c2_48c4,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x7_5cb2_bd89_b322, 0x3_2b36_5499_1244, 0x7_b626_68a6_eeb1, 0x1_38ee_1021_8ea2,
                0x8_e18f_0e00_0fa8, 0x6_3db5_3312_48cd, 0xb_66f3_9a56_9e10, 0x3_5ce5_0587_d809,
            ]),
            y: FieldElement([
                0x9_720c_92f8_e51b, 0xb_3652_4130_9548, 0xb_a8da_9af4_f22d, 0xb_980f_160e_5ea1,
                0x7_f7c1_1d94_c81f, 0x0_4b1f_ba3f_34c0, 0x2_5a81_61db_7ad9, 0x1_b14a_ba54_d647,
            ]),
            k_xy: FieldElement([
                0xe_7bdd_8ffd_d60d, 0xd_5c40_1aa7_ba54, 0x1_1131_61f0_fe39, 0x3_00ea_830d_f016,
                0x7_6187_73eb_ab16, 0x1_5a14_02a2_c9f6, 0xa_1164_f3ca_f176, 0x1_7088_033c_159b,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x7_dea7_6027_5973, 0xb_a1c4_966d_89e9, 0x3_8887_d4a5_ab3e, 0xa_c1b7_05ab_8f74,
                0x4_c49c_e7ca_ffa6, 0x0_f459_ac3d_0c3f, 0xb_2bd9_e249_e72f, 0xc_7c9f_c2d7_b71a,
            ]),
            y: FieldElement([
                0xb_5771_e917_1f3c, 0x7_f9c6_5099_59f6, 0x7_c3b6_bda1_6242, 0xe_ed27_b9ad_e921,
                0xb_deef_d616_71ad, 0x2_6109_16a4_2747, 0x1_8ccd_c3a1_d002, 0x8_ac16_0d9c_e691,
            ]),
            k_xy: FieldElement([
                0x6_c31d_c09e_efcd, 0x6_54f6_150e_8790, 0xe_7394_4791_0307, 0x9_149a_88ed_ab05,
                0xc_85bd_8a31_7e27, 0x6_f9c9_8377_e608, 0x9_8473_630c_073b, 0x3_6e10_b79d_e288,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xc_7e12_9d86_39e4, 0xa_70bf_2f04_1da9, 0x0_bfa1_acfd_4c0a, 0x5_bda3_897f_bbe6,
                0x7_1636_09a6_d370, 0x1_2401_dfbf_96dc, 0x5_84a0_5e96_3cbc, 0x8_f30b_9468_0255,
            ]),
            y: FieldElement([
                0x4_ca36_86cf_a1e5, 0xd_cc22_f793_ee60, 0x9_7be7_6ef9_47b3, 0xc_f6ad_4a92_651e,
                0xe_87be_9691_7611, 0xa_acab_1a5b_7e01, 0x5_9a72_335b_d485, 0xb_b77c_7782_254c,
            ]),
            k_xy: FieldElement([
                0xf_a51f_0e20_7375, 0x9_b0a3_aab5_c52c, 0xa_4bc0_9738_23aa, 0x6_e0f4_289e_f95d,
                0x4_7c6a_4251_f970, 0xa_ecad_0dcc_c097, 0xf_e323_64ee_316f, 0x9_89ef_1910_d8dd,
            ]),
        },
    ],
    [
        AffineNiels {
            x: FieldElement([
                0xa_3d3a_482c_d4c0, 0xf_e793_7734_40ee, 0x3_562c_46af_72a8, 0x7_1a01_5197_ff64,
                0x6_92fb_c66a_92dd, 0xe_d162_42c1_774b, 0x5_e11e_907a_9348, 0x1_cad2_8848_92d7,
            ]),
            y: FieldElement([
                0xa_9b7d_5bc0_5aa2, 0x0_b5e7_c86f_c3aa, 0x5_3ecc_d54b_1809, 0xd_6345_fe7b_dfc4,
                0x6_da2a_0291_d35a, 0x9_8bc0_7979_43f2, 0x5_3eb4_455d_25a8, 0xf_d4e4_e14f_a469,
            ]),
            k_xy: FieldElement([
                0x8_3234_5f18_d7a6, 0xa_526f_955c_11a3, 0x1_941c_11e9_b51f, 0x4_0b33_3717_f3fe,
                0x0_9caa_bfaf_d7bb, 0xa_1bd3_6852_830c, 0x9_8589_f882_325e, 0xf_6f26_b554_208f,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x6_d3c6_94e5_2561, 0x6_0336_355e_a1dd, 0x9_0689_30e9_baef, 0xe_b0a8_6e70_7ad9,
                0x0_e92c_05e9_0ab9, 0xe_b7e7_cc63_8a08, 0x2_2eec_627b_800a, 0x3_133f_a3cb_d981,
            ]),
            y: FieldElement([
                0x7_91fe_867c_8a62, 0x2_2b3a_8d53_e12c, 0x5_4540_5f1d_44bc, 0x3_0ea6_3e16_c886,
                0x3_b530_7c10_d111, 0x5_6397_48d3_8f2f, 0xc_1d5c_23b0_11be, 0x4_d209_8000_2896,
            ]),
            k_xy: FieldElement([
                0x5_a649_922c_3f59, 0x9_5fcb_5ff6_29da, 0x9_55a3_06c0_2040, 0xe_60eb_86e9_0b76,
                0xd_6b22_bd41_4636, 0x8_ec20_32f0_2729, 0xa_6a1d_daa6_58bf, 0xe_a6a5_88b8_43db,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x3_c8e7_0192_edcc, 0x3_0749_8e9e_0093, 0xc_9a9c_c810_78df, 0xb_1152_9907_0cbe,
                0x4_4293_64b3_3870, 0x5_4337_6e57_9f03, 0xa_e407_d7c9_6fa8, 0x8_bc3b_f44b_fb49,
            ]),
            y: FieldElement([
                0x4_226a_0fa4_031a, 0x8_f6be_43bc_552e, 0xb_bc54_5b76_744a, 0x8_66ff_7067_b007,
                0x3_3186_baf5_1f47, 0x2_5dcb_078e_d976, 0xe_861c_0aba_f5db, 0xd_a1ea_8696_7cd4,
            ]),
            k_xy: FieldElement([
                0xa_4723_820f_e289, 0x7_c470_6b71_5fbd, 0xb_0a1f_3b53_d39c, 0x5_cd9b_9dfd_44c5,
                0x5_1078_e1bf_c774, 0xd_c66f_b09f_bac9, 0x6_c3f1_27aa_3dd4, 0x9_d219_b170_7451,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x5_54a0_9f18_551e, 0x3_e4f6_ec94_f560, 0x2_49df_6388_d9cc, 0x4_eb2c_2986_8952,
                0x2_6e6a_3d09_0f4e, 0x4_9e39_4432_2be9, 0x9_c978_f3eb_ad8b, 0xb_66a1_9a37_c46a,
            ]),
            y: FieldElement([
                0x3_41b7_b10d_0c6f, 0x0_8b15_7fd0_91a8, 0xf_655e_0419_63d2, 0xe_201f_d5c3_7b44,
                0x5_5f0b_370d_4c3b, 0xa_f932_8d74_723e, 0xb_adf6_752f_2222, 0xe_1119_22e6_d628,
            ]),
            k_xy: FieldElement([
                0x4_bdd7_dc8b_75b4, 0x4_3763_3c13_3d49, 0xb_bc0c_db84_2ed2, 0xc_55cd_a3d3_cde3,
                0x9_2535_38a4_3ab1, 0x2_afe7_0f56_4384, 0x1_a8ee_e9e2_b667, 0x2_28b9_477a_50b3,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x4_a9d5_6bd0_ca6c, 0x9_5489_97a2_e96a, 0x7_cbf7_1025_08da, 0x4_06f3_ad8d_5117,
                0xa_667d_01aa_f79e, 0x9_588a_4e0d_0a23, 0xf_84fa_9532_0df6, 0x4_a6a7_3ef7_d2c5,
            ]),
            y: FieldElement([
                0xc_539f_c77d_9c22, 0x6_0843_0cd1_cf5a, 0xa_02a6_6fee_2f5e, 0x8_5532_9b2c_e84e,
                0x0_8ec2_5e90_038c, 0xb_221d_dba5_c237, 0x7_aaaa_891a_eddf, 0xa_4375_a524_e8f4,
            ]),
            k_xy: FieldElement([
                0x1_5100_3ef4_cd52, 0x9_029f_8f79_c843, 0x9_94ed_d77c_acf7, 0x8_e4a9_b98c_ead0,
                0xc_be2f_1835_51c9, 0x9_573e_5041_dd56, 0xc_53f3_e0e7_ab45, 0x0_3ece_ab86_441d,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x5_0e22_eef2_6501, 0xa_5b0b_b676_2abe, 0x9_a625_ebe2_322f, 0x8_72d9_4b6d_7f82,
                0x6_2de9_0857_b322, 0x5_6d60_f20e_31a2, 0xd_cc26_de84_2167, 0xb_edb1_78e0_9b46,
            ]),
            y: FieldElement([
                0x4_f6da_5a02_76bb, 0xe_a756_b6fc_b9ea, 0x7_0a6b_d716_b651, 0xf_f24c_b82f_d6fe,
                0xa_f346_e293_25aa, 0xe_d634_3f95_feaa, 0xf_4462_557e_fb0a, 0x8_3b06_6d1e_93a4,
            ]),
            k_xy: FieldElement([
                0x1_71f8_975a_a397, 0xf_f537_ef60_7880, 0x2_2d13_abdd_3682, 0x9_b9c3_62ff_2e18,
                0x5_b412_32cd_364f, 0xd_ce3f_3856_0192, 0x2_d51c_c728_2f80, 0x5_1ec6_a216_64bd,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x0_a196_caa0_1197, 0xc_af31_3816_e825, 0xf_2178_69bc_36b9, 0xe_6fbb_d83e_1d86,
                0xf_abd2_7b3a_0f98, 0xa_21bf_dcc8_fff1, 0xd_1491_380a_02bf, 0xc_344a_9294_9cc6,
            ]),
            y: FieldElement([
                0x7_54fd_b68c_01e3, 0x9_3d14_5a2e_adf9, 0x6_65cf_bab7_6b59, 0xd_cda7_dfe0_ad7f,
                0x3_03c3_c092_0f9a, 0x8_c195_7279_ef0d, 0x1_813b_e047_df52, 0x0_e570_77f5_b913,
            ]),
            k_xy: FieldElement([
                0x1_182d_58ae_ed1b, 0xc_b157_cf84_f9d1, 0x8_8704_a421_b90a, 0x3_83f1_59b4_a9c9,
                0xe_a75f_f6b9_fb64, 0xd_3cef_6c03_20d2, 0x0_85ba_af16_2870, 0x6_c61f_2090_9585,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x7_0fee_2b4e_af7e, 0xf_b287_6304_a499, 0x7_8bdf_ad39_5414, 0xf_0bec_6678_5482,
                0xd_60f4_d426_de9d, 0x8_9c5b_327c_a265, 0x1_a592_72bb_0739, 0xb_8413_a36e_a918,
            ]),
            y: FieldElement([
                0xe_aa3d_5ecd_3044, 0xc_afbd_93e5_bf40, 0x9_92ee_de0c_a03a, 0xc_de25_aee3_4fd5,
                0x2_ea18_cdf2_f1d7, 0xc_a2ae_0813_978a, 0xf_69ea_620c_9fb5, 0xc_1297_d3cd_189c,
            ]),
            k_xy: FieldElement([
                0x9_d591_baf4_14cd, 0x3_7eb5_6cc8_5144, 0xc_1a44_d9d4_3af7, 0xa_26a4_a83b_9f50,
                0xd_4495_8fb5_b5c6, 0x2_ef43_2fbe_cef2, 0x5_c5b4_7d18_ee02, 0x4_9316_1470_6f74,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x7_55fe_4399_a56e, 0x7_96c4_c63a_b651, 0x3_671c_ac96_2e0c, 0x4_82c6_6ad1_3957,
                0x3_4045_60dd_249e, 0xe_5d5b_bcdd_06da, 0x0_2991_fb1f_8ee0, 0x7_881b_01b1_29c0,
            ]),
            y: FieldElement([
                0x7_23c8_a973_1b54, 0x6_2a26_f826_0264, 0x3_a561_05c9_67b1, 0x2_b8c1_e1bd_cd64,
                0xd_46fe_0ded_f3e3, 0xa_655e_1a2f_7d51, 0xd_3f0c_08ed_18e0, 0x8_fc2d_a636_4a2f,
            ]),
            k_xy: FieldElement([
                0x7_2933_02fe_38ff, 0xa_6b43_46ef_9195, 0x6_40e5_b308_fd76, 0x3_8247_ec63_3bb1,
                0x9_049c_abb1_7e6e, 0xf_87b1_6d63_d016, 0x0_0701_32f9_ca17, 0x8_e982_299d_044e,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x1_c63c_ba5d_8e53, 0x4_9c9d_f494_d6b2, 0x7_8ef0_fd0e_f49f, 0x3_c625_6024_3a2c,
                0x9_7fcd_8a5e_a8c7, 0xb_6858_dccc_d8cc, 0xe_bb82_6296_2037, 0x7_06dd_face_c51d,
            ]),
            y: FieldElement([
                0x7_d19e_bdec_74ee, 0x2_dc35_2fcb_b43a, 0x3_3d71_af16_2a01, 0xd_dd44_8b7d_b831,
                0xb_52cb_869e_415c, 0xa_dc72_69b8_33b5, 0xb_5416_2672_2538, 0x1_63cf_0fbb_532e,
            ]),
            k_xy: FieldElement([
                0x3_e7e6_8d1d_7e6a, 0xd_f9b6_fee7_2e1f, 0x3_05b1_9c82_11a6, 0x5_52d6_8f7f_5c97,
                0x3_62b0_1e51_3fe8, 0xd_d557_af70_3fd8, 0x8_f242_e950_540c, 0xc_dc92_9f21_3a1c,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xe_96f1_0f16_8c2a, 0x4_a9ce_97e8_ba39, 0xb_e15d_3312_1125, 0xa_d629_9099_9fcc,
                0x9_229b_14bf_6cfa, 0x7_3a55_73aa_bd12, 0x1_6d70_b0cf_0439, 0x2_8bcd_17dc_a99d,
            ]),
            y: FieldElement([
                0x1_a56d_2c15_9645, 0x3_0dff_071d_cea8, 0xa_f4a4_33e9_3d97, 0x8_a1f6_ccc2_043c,
                0x6_8b22_5039_1a33, 0x5_e892_778b_5023, 0x6_d3e1_04fb_7441, 0x0_7bb8_e04a_567f,
            ]),
            k_xy: FieldElement([
                0xb_9b24_19da_3879, 0xb_493c_0edf_9943, 0x0_0219_2300_0417, 0x9_f438_8852_f234,
                0xc_5897_cef2_9f18, 0x3_a061_dddd_de4d, 0xe_620b_e1f0_5028, 0x9_796a_35b8_bf92,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x7_8697_7d2d_5616, 0x1_ad58_f528_f3c5, 0xa_0ed8_251b_c889, 0xf_b041_f5f3_b369,
                0xc_1fec_1426_00db, 0xe_d584_098a_5bcc, 0xf_9762_4514_eb9a, 0x3_28ae_d982_607d,
            ]),
            y: FieldElement([
                0x5_872e_e6cd_cae2, 0x4_5e96_e55f_b55b, 0xb_68de_1240_3421, 0xb_3335_1ded_09de,
                0xe_1781_c7f0_7927, 0xe_020c_8e9b_33fc, 0x6_161d_8ec1_c6db, 0x6_de85_5749_a0a6,
            ]),
            k_xy: FieldElement([
                0x8_faf9_01a5_de4f, 0x4_319c_db2a_e0a0, 0xd_f62e_339f_be3e, 0xa_0e71_f3ee_197e,
                0xf_394d_eae4_8e90, 0x9_d8ab_4114_5d95, 0x8_a791_4066_32df, 0xe_5bff_0e5e_d421,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xf_5332_b399_3126, 0x2_7456_3bea_6e07, 0x1_1be3_5777_578e, 0x2_a209_96c4_ad36,
                0xc_0bff_8e6d_f7dd, 0x3_39a8_2d1e_a106, 0x4_0518_e462_5cec, 0xa_59a1_bfd7_f8b1,
            ]),
            y: FieldElement([
                0x7_de83_f913_6b8d, 0x4_882f_d31b_c720, 0xd_cc97_f421_bd52, 0x9_2f13_d1ee_7792,
                0x7_478f_86c3_47d3, 0x4_519d_7527_bbfc, 0x8_ab0d_5f21_c50e, 0xf_9e93_d551_1695,
            ]),
            k_xy: FieldElement([
                0x1_db3e_33b4_6199, 0x1_0fee_8053_c86d, 0x6_1f7b_da1d_2e8b, 0xa_9262_ccef_56d5,
                0x3_f4b2_a85e_0261, 0x8_4a32_369b_f98f, 0x8_02a6_3236_3cea, 0x1_0eee_792f_1ff5,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x0_ae1a_2897_d54b, 0x1_21a3_3db1_e71e, 0xa_4d01_3b11_7e57, 0x2_815b_4d5a_30c9,
                0xe_5ca0_152e_1180, 0xc_9421_2348_c361, 0x4_393a_98be_874f, 0xb_3b7f_7357_d445,
            ]),
            y: FieldElement([
                0xe_69fb_9d05_98fb, 0x4_93a5_4573_26a3, 0xc_9912_678c_1f98, 0x5_0949_000d_4cf3,
                0x5_6f40_e368_68bb, 0x6_480d_2a6d_b33b, 0xb_8297_258e_7f67, 0xf_dd44_8cbe_3de0,
            ]),
            k_xy: FieldElement([
                0x8_ffad_b7fa_3cd0, 0xd_53d4_c414_a081, 0xb_c35b_01ce_c623, 0xa_d600_2069_835a,
                0x6_36e5_3dd8_188e, 0x9_d7e3_79ae_8e68, 0xf_afa2_b0cf_54c0, 0xa_ddf6_0450_e0b3,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xb_3062_795e_a26d, 0x3_c409_2486_4270, 0x0_62c0_99f0_1a33, 0xd_4ecb_afe9_4899,
                0xc_20f7_e40d_8dc1, 0x6_d761_b5b3_6bdb, 0x8_b314_90d5_e3ee, 0xd_1eba_85d3_c75c,
            ]),
            y: FieldElement([
                0xe_790e_1315_0942, 0x9_0aa9_ad04_1649, 0x5_542c_836b_aac6, 0x4_7d3e_2886_326e,
                0x5_6392_d8c4_4369, 0xb_bad6_7705_ee2c, 0xe_49ad_144a_e49d, 0xc_363d_56f4_c7a7,
            ]),
            k_xy: FieldElement([
                0x2_7422_9404_70e3, 0xd_0ac2_da21_5e3e, 0x4_acd3_6467_de9f, 0x0_75c4_bfcc_e141,
                0x6_a724_b1d8_7cd0, 0xf_f136_98e6_e32d, 0xe_6f67_febe_1a1f, 0x2_a39d_8c13_f5ea,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x6_4fb0_7195_1f12, 0xd_b13f_a69f_08b9, 0x3_098c_b291_40c0, 0x5_fc81_39e2_c44c,
                0x3_4c95_5347_4e56, 0x9_1729_6b3d_573d, 0x2_0826_ad22_9a65, 0xd_92ef_a2d1_1cde,
            ]),
            y: FieldElement([
                0xd_8ab0_b50f_4bb8, 0xc_a118_bd1f_da8a, 0x3_d28e_33c5_0a19, 0x6_69f1_b479_dbd4,
                0x9_3d96_20cb_b473, 0x5_acc0_8fd8_b2fc, 0xb_0110_1d2c_7256, 0x4_c25a_fc37_a870,
            ]),
            k_xy: FieldElement([
                0x1_aae1_2704_bf88, 0xe_01dc_f717_6d25, 0x8_6973_2908_1a90, 0x1_f00b_4ee9_c84a,
                0xe_a320_2e49_e6de, 0x9_a71c_d6ab_2731, 0x2_79c6_cf88_8e6f, 0xd_a7f2_cf2d_f90e,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xd_a1f7_0cf6_a761, 0x2_b358_0d3b_a430, 0x6_3ce0_0a8f_c16f, 0x1_14f7_2ec1_7ca6,
                0xa_3b53_b3a7_7d19, 0x6_250b_8ced_9308, 0x9_e3a4_2291_0888, 0xb_6cf6_89a9_f389,
            ]),
            y: FieldElement([
                0x9_060d_abc2_8b50, 0x4_f552_c256_2747, 0x1_8d00_c3d4_94fe, 0xd_d569_35a5_6c69,
                0xb_be08_a6fc_a118, 0xd_b9e1_7eb0_eb78, 0x0_5da1_3675_c574, 0x5_0d08_8fef_536f,
            ]),
            k_xy: FieldElement([
                0x5_690d_a18a_be63, 0x2_aab8_b3cc_88d7, 0x2_5c0f_8231_1371, 0xd_de2c_501e_8fb8,
                0x4_3288_0fb7_eab9, 0x2_3cd1_e259_031b, 0x4_07cd_0b32_2b27, 0x8_ca28_3bdc_7839,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x6_a072_6bba_14ee, 0xd_53b5_094b_edf1, 0x9_a0f6_c073_d78a, 0x3_5720_40d8_0566,
                0x0_9a2e_10ed_fe62, 0x6_3354_f198_d1a2, 0xc_e58e_19df_987f, 0xf_5b13_2a99_1693,
            ]),
            y: FieldElement([
                0xb_6020_d8df_43fb, 0xd_0060_bb3d_4043, 0x6_8862_1700_f713, 0xf_3bc2_b988_af32,
                0xe_f61b_bb54_b65f, 0x3_957f_fb21_6888, 0x6_9db7_d188_be89, 0xb_4ab5_b0bc_3682,
            ]),
            k_xy: FieldElement([
                0xe_c162_0387_ce8a, 0x5_fba1_0f40_7f10, 0x7_2384_b183_fd46, 0xd_de6c_3df4_afe9,
                0xd_71de_cbd4_6bb5, 0x8_1fd9_a074_8cb9, 0xf_1e5a_ae1d_193b, 0x8_2163_2cb3_f02f,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xd_e56e_8e04_ed04, 0x0_2674_8c1d_437e, 0xc_de28_a38e_b238, 0x9_42af_49c0_4ed5,
                0xc_19cf_e9e0_4ead, 0x4_5655_4e95_f737, 0x2_625f_1d2d_435a, 0x3_160d_2710_0ef3,
            ]),
            y: FieldElement([
                0x5_febb_6057_a6af, 0x9_00b4_510a_7344, 0xd_4526_352e_90c2, 0x7_108e_6d6e_8586,
                0x6_0626_0843_0962, 0xc_0acb_f1f8_6b49, 0x5_82d7_c7a0_7b3e, 0xc_125e_c550_6e6f,
            ]),
            k_xy: FieldElement([
                0x8_107c_61d4_a7e5, 0x9_29f8_e3c6_cebb, 0xa_fa70_b3e9_6b18, 0x0_7793_1cec_c57a,
                0xe_a5c4_91c5_8591, 0x4_175a_52f1_5089, 0x7_d2c5_bff8_2a46, 0xb_55cb_be58_533d,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xd_07e5_ab14_4991, 0x3_70af_1983_ee6a, 0x7_cec7_1c0f_ae8d, 0x2_19be_1a2d_ee56,
                0xd_60bb_d628_eead, 0x7_cbdf_8a5c_67fa, 0x3_48ad_06c6_aec5, 0xc_2d33_4377_95c2,
            ]),
            y: FieldElement([
                0xa_d940_0e07_e5a7, 0x8_f0ca_9d1a_944a, 0x2_319d_4ba4_18eb, 0xe_ce49_1030_c2fa,
                0x7_bd0d_1707_4f4d, 0xd_4d6b_0089_2d0b, 0x5_66ca_2530_1e92, 0x9_0556_b968_710a,
            ]),
            k_xy: FieldElement([
                0xb_59ed_96bf_5670, 0x5_385f_8ffc_f9e2, 0x1_3c7d_ec40_172b, 0x9_63be_e78b_8c1e,
                0xf_24c9_b467_14aa, 0xa_ab9f_459f_589e, 0x2_c0b3_662d_be1e, 0x3_8b0a_bd3e_de11,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xb_eb05_bbcd_41cf, 0x8_16fc_8836_0ad2, 0x2_315d_fd02_0160, 0xe_db6d_3aca_58f0,
                0xc_21a0_1e90_51f9, 0x6_ddf8_52c4_dabb, 0x8_6e2b_ff7a_353e, 0x9_b324_49d5_1925,
            ]),
            y: FieldElement([
                0x8_1732_f279_ceb2, 0x9_0329_af27_fae7, 0x1_316b_7fd8_4081, 0x5_364e_1101_12c4,
                0xb_ef63_46d4_fac2, 0x9_1f3c_47e1_0b6a, 0x8_07f0_9bfd_6b3c, 0x8_fbbb_90e0_c895,
            ]),
            k_xy: FieldElement([
                0x7_576f_bfc5_b201, 0x2_ec68_7a85_cdfd, 0xb_a2ef_500e_83c9, 0x1_db98_cd2b_6685,
                0xf_012a_39ae_a7ca, 0x4_3584_e979_37dc, 0xe_253e_8f6d_793d, 0x2_e6a5_2ba0_eae8,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xc_de98_6695_e62b, 0xf_a07a_d818_237c, 0x4_2ddc_f7a3_62df, 0xb_509c_c83b_3734,
                0x4_dd26_a154_0b88, 0x9_1bdc_6de4_2c69, 0xf_6241_764d_987b, 0x3_ff90_ef70_29d7,
            ]),
            y: FieldElement([
                0x9_f052_9f17_dc2a, 0xe_59a1_1304_49c6, 0xf_b61f_f150_b87d, 0x4_1e93_ea48_67ba,
                0x4_8832_4d55_a51e, 0x6_e201_afa8_7b18, 0x6_4013_5bd4_42b3, 0xa_6cf4_9f68_ff26,
            ]),
            k_xy: FieldElement([
                0xa_41e5_29f3_a70b, 0xf_3423_069b_e628, 0x3_75a4_378a_66d5, 0x2_f73c_a86b_4b15,
                0xd_c8ba_4ecb_1d13, 0xe_2565_4ba8_c7a4, 0x4_b096_ac4e_666b, 0xb_8948_f975_c47d,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x1_48a7_c0b3_707b, 0x1_6164_7260_06f5, 0x8_bcb8_dac6_c743, 0xa_dff3_afa4_25e1,
                0x8_60c7_c944_b37f, 0xe_3436_0b84_ec90, 0x6_7c58_690d_1ee9, 0xa_0e6c_c8f1_dac3,
            ]),
            y: FieldElement([
                0x8_3e2e_5b09_43a2, 0x2_626b_734e_386b, 0x8_be4c_aadd_ae93, 0x5_1f6b_7c2f_adc2,
                0xb_6b30_60dd_9f2f, 0x4_a619_13e3_bf91, 0x9_b97d_4772_3549, 0xa_d340_d816_ed71,
            ]),
            k_xy: FieldElement([
                0x7_1dc7_0d00_290c, 0x9_7846_9fa2_02ed, 0x4_84f3_7a71_9396, 0xc_5ad4_e5c0_9a89,
                0x7_e78f_689e_6249, 0xf_584e_46e5_beeb, 0x1_e186_9b80_b64a, 0x2_69a7_b67c_7e7c,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xd_9108_ca46_75fe, 0x0_d3c5_427e_1665, 0xe_f873_c283_603d, 0x3_f96e_6783_b147,
                0x7_f05b_2b4f_e14a, 0xf_98d2_a387_9c2a, 0x6_2edf_cce4_987c, 0x8_4e15_0411_f1a0,
            ]),
            y: FieldElement([
                0xc_8ebb_6e64_ac64, 0x6_3a45_6a47_cc11, 0x9_016f_1655_507c, 0x9_2406_3a59_2ea5,
                0x6_a2de_a626_3959, 0x4_daa5_12a7_b7ed, 0x7_9695_a5a1_a357, 0xf_534a_8656_2913,
            ]),
            k_xy: FieldElement([
                0x9_fad2_d4ca_417a, 0xa_f998_d58c_3dd2, 0xf_e1dd_957b_fc12, 0x3_a6f4_eb8c_07b3,
                0xa_0e7c_086e_6aa5, 0xa_e773_cb79_f9d4, 0x8_ea02_b105_3d0b, 0xa_1ba0_f435_a520,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x8_ec7f_5f3f_b1b9, 0xb_186c_084b_8a9b, 0x2_c988_f042_729b, 0x5_4595_de4b_18c7,
                0x8_4881_a920_d20a, 0xa_bef5_4f92_ba73, 0x5_1537_383f_e991, 0x6_2368_201c_5101,
            ]),
            y: FieldElement([
                0xd_fa3b_c331_7b1f, 0xd_a28c_447a_b4f0, 0x1_5b93_7ba8_0b09, 0x3_ef57_1fe4_38ae,
                0xd_0d62_e2bd_8a58, 0x2_1eb5_637a_6b43, 0x3_f900_823b_1e18, 0xd_689b_6401_cbfd,
            ]),
            k_xy: FieldElement([
                0x5_1258_1a9d_80ee, 0xc_57a9_23f2_c50d, 0xc_15b3_4ef2_ee0c, 0x8_3dd4_203b_d3e8,
                0x1_1198_5a87_44d6, 0xd_59ff_6053_cb9c, 0x8_7b53_3673_b2f4, 0x2_9421_25e8_3e40,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xf_8b29_b5e3_569e, 0xb_ec4b_1dfa_c15d, 0x3_4562_b994_81e5, 0x9_3c24_8ffb_d5a0,
                0x1_e39f_6148_a330, 0x2_f331_3bfa_28c4, 0xf_37be_3d11_6e2f, 0x9_5308_d5bb_166a,
            ]),
            y: FieldElement([
                0xe_ac1e_9b2d_d38a, 0xf_f932_7df5_44cf, 0x6_9642_ba28_a011, 0xc_afd3_ab1f_616e,
                0x6_e167_765b_a134, 0x4_e4b6_d8ac_b717, 0x7_0562_3825_4789, 0x5_8229_61ee_caf7,
            ]),
            k_xy: FieldElement([
                0x2_a04d_698c_c738, 0x2_ec6a_08f9_7289, 0x6_7ada_4aab_17ab, 0x9_e1bb_5817_09af,
                0x7_5675_7915_f5ca, 0x8_b5ae_e726_4b4b, 0xb_84cc_2892_1b07, 0x3_0a36_79cc_223c,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xc_ed22_09f0_db8b, 0x1_ed4b_bfd5_842e, 0xc_68ac_3e0a_6807, 0x5_1e95_ff67_d3cf,
                0x8_bbd4_86c8_7291, 0xa_151c_ad0c_9419, 0x4_f4be_94e8_abd4, 0x3_436d_f7cb_2315,
            ]),
            y: FieldElement([
                0xa_e8ac_6aab_3575, 0xc_4195_b818_ef7b, 0x0_7165_ca50_04c0, 0x1_d26f_ae0f_39f2,
                0x0_5dc1_ca20_35bb, 0xd_f4ba_3e05_b7bd, 0xf_6312_a4e7_ac3e, 0xb_a1ae_f7e2_9057,
            ]),
            k_xy: FieldElement([
                0xa_cd2e_1913_9d78, 0xf_f851_2ab7_57b8, 0xd_cdbb_734e_cda0, 0xc_242f_7b80_b18a,
                0x1_05dc_5031_d714, 0xc_7c36_14e8_909c, 0xd_77f2_778f_cc80, 0x4_5ee0_70b5_56b1,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x2_e8e8_d751_e6a4, 0xf_3e3b_c9b5_f0bc, 0x7_ae0f_5182_0454, 0x3_1962_896e_fe53,
                0xc_4acc_0e57_7b19, 0xb_d861_fd77_e8c1, 0x1_72d3_ebf1_9021, 0x6_cf93_f094_77e9,
            ]),
            y: FieldElement([
                0x1_59c7_1600_19da, 0x4_37e5_8482_4633, 0x8_2f7d_e8bd_86ab, 0x0_df18_565b_644d,
                0xb_8c67_3ccc_0d8b, 0xe_5b62_2827_1843, 0x4_586e_4548_43b4, 0x1_bdc7_abec_a82c,
            ]),
            k_xy: FieldElement([
                0x5_ccb8_25d7_2c15, 0x2_7c55_250f_b865, 0x1_b4d6_0ef8_33e3, 0x7_cc32_f99e_6ff4,
                0x5_5ac9_f6ad_cc93, 0x8_8c8b_98d8_4b56, 0xd_10ee_3625_3643, 0x0_e482_d1b7_f2d4,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xe_f599_5ad9_280d, 0x8_0a6f_97ae_330f, 0x9_10ad_8f63_e90e, 0xd_bebc_a9ee_4f1c,
                0x7_c259_d1d7_10bc, 0x4_b3f5_a458_2612, 0xc_0c0d_b34d_e91d, 0xf_9702_26bf_a1ed,
            ]),
            y: FieldElement([
                0x1_1ce2_c724_cdc5, 0x1_3e5f_9af4_e6cd, 0x8_60c6_16bb_49fb, 0x5_815c_c963_fa08,
                0xb_6fb1_df37_df9b, 0x3_716e_295c_b049, 0xd_16b0_21cb_52ef, 0xa_c438_4f70_3f11,
            ]),
            k_xy: FieldElement([
                0xa_a07f_fa1a_29d7, 0xa_f321_d298_d1a8, 0xc_b602_f352_755a, 0xb_013c_3f3f_f050,
                0x5_c09f_f108_e71f, 0x3_097d_8d22_b6e3, 0x6_6f96_b289_c838, 0x7_734d_2b68_82ec,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xf_bf30_680c_fcd0, 0x3_ac36_62a1_a15a, 0xe_9885_618f_bba9, 0xb_1230_4108_9c22,
                0x4_1a3a_dbc8_0315, 0x1_a0ad_7262_3b6a, 0x1_8120_4113_37bc, 0x8_6872_731a_2be3,
            ]),
            y: FieldElement([
                0x3_1b3f_b0d5_09e1, 0xb_8e05_16ae_92a3, 0x6_5fe5_7add_b4da, 0xb_cf78_9df7_0511,
                0x1_8a3a_c7e3_13ba, 0x4_4bb4_41d4_eed4, 0x6_0c33_db00_05e9, 0x2_56c3_07c5_8c0c,
            ]),
            k_xy: FieldElement([
                0x0_e392_a836_359d, 0x8_1a5e_00b9_cb10, 0xd_9b9c_0cff_3017, 0x0_610e_560a_257a,
                0x9_d85a_5f90_911c, 0x3_f0e3_5910_0057, 0x0_33f7_8745_ff81, 0xd_0e7f_559f_2bf2,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0x9_c9b1_087e_a4f1, 0x4_f1af_2ae7_f41d, 0x2_db7f_4eec_6c06, 0xb_46f6_83ab_ba9b,
                0x2_03ca_e25a_a386, 0x8_d77d_a06b_033a, 0x4_c6f4_3d5b_e04d, 0x9_953a_1c83_6db1,
            ]),
            y: FieldElement([
                0xb_789e_d850_efa0, 0xd_d216_982e_25c9, 0x6_8ea4_3a0a_36e9, 0x5_02b5_ca1f_ce52,
                0x6_4f01_068c_b050, 0x2_9f09_1ec8_0640, 0x0_54c9_4bdd_9c02, 0x6_d79b_b67f_5d98,
            ]),
            k_xy: FieldElement([
                0x0_0e51_d5d5_d102, 0xd_74f7_803e_0e77, 0x7_24ce_77d9_fcd5, 0x0_224c_df8f_e3c6,
                0xa_97c0_7fae_374b, 0xe_7c78_140d_2e60, 0xf_d512_4347_df66, 0xd_bf1d_cdac_a914,
            ]),
        },
        AffineNiels {
            x: FieldElement([
                0xb_5142_35c8_3628, 0x2_916b_6b25_6d15, 0x6_c182_207b_ad28, 0xe_8b40_fccf_be65,
                0xc_4e58_e0a7_e290, 0x5_f294_35d1_0e43, 0x8_f217_9d48_c630, 0x0_38e6_c0ad_e43c,
            ]),
            y: FieldElement([
                0xb_dad5_b76c_3a97, 0x7_11b7_47b1_cf03, 0x7_87a5_666c_32b9, 0x4_d702_0182_8da4,
                0x1_1073_bf77_c535, 0xb_a91e_328a_3d56, 0xa_7e1b_8d3f_d49d, 0xa_39b2_cbc5_f4ad,
            ]),
            k_xy: FieldElement([
                0x3_6ad6_6d48_1ce6, 0x9_7ef8_9027_7d33, 0x5_06a7_4d2b_9703, 0xf_b195_0798_912b,
                0x1_b98c_d971_007b, 0xd_f40c_f800_c629, 0xd_cd52_8547_04f2, 0x9_efd9_7e53_4e8f,
            ]),
        },
    ],
];

// Entry i is [(2*i + 1)]G.
#[rustfmt::skip]
pub(super) static BASEPOINT_ODD: [AffineNiels; 64] = [
    AffineNiels {
        x: FieldElement([
            0x0_3bf0_e934_9249, 0x3_b4ca_0685_9087, 0x3_b2e4_35a0_6223, 0x5_772f_6785_b965,
            0xe_cc91_0a1d_8636, 0x0_e20a_6e20_c468, 0x8_dae4_66a2_4623, 0x5_cc0b_3c8b_0af8,
        ]),
        y: FieldElement([
            0xe_ec0b_7bd2_002e, 0xe_e172_fc41_c76c, 0xb_a2bf_7f4d_bf73, 0x6_95d7_7c75_1bbd,
            0x7_5678_390d_dcda, 0x8_6048_d78b_e02a, 0x5_4651_e937_1b27, 0xd_062b_e6a9_0ff5,
        ]),
        k_xy: FieldElement([
            0x8_f213_55e1_0d95, 0x7_80f1_67ad_2bc1, 0xc_0887_d394_7cdd, 0x0_41d8_ab30_ba74,
            0xc_a2c0_2da1_ff82, 0x7_7244_0f31_7a48, 0x1_8350_a461_7785, 0xa_0cd0_3313_a928,
        ]),
    },
    AffineNiels {
        x: FieldElement([
            0x2_4936_bf2c_cfaf, 0xe_2a7e_6868_1c09, 0x2_0def_d36b_371d, 0xa_e926_48a9_d4da,
            0xd_2c80_cf2f_5b38, 0x8_058b_b29c_891c, 0x9_9a0b_fec2_9760, 0x5_9a69_caf7_ef3d,
        ]),
        y: FieldElement([
            0xe_5a9a_f4ed_e932, 0xe_4b79_4605_4cc4, 0xb_7701_7ad4_b4c7, 0x1_511d_1fd6_8a46,
            0xc_3914_87f7_8b40, 0xe_e2ad_7172_60aa, 0xd_169d_c4d3_92cb, 0x1_aec3_ed8a_ea6c,
        ]),
        k_xy: FieldElement([
            0x5_391c_9863_f15c, 0xb_44fc_fb67_8099, 0xf_bd78_bfce_799d, 0x3_e2ad_6d87_be3d,
            0x3_bdc9_3d34_9bb7, 0x9_ff88_716d_1e05, 0xc_7d2c_750d_b9e6, 0xe_2073_f6d5_818f,
        ]),
    },
    AffineNiels {
        x: FieldElement([
            0xa_7401_71e0_f9e7, 0xd_2b20_4dec_a080, 0xa_8c90_754e_14b2, 0x4_101c_526b_74a3,
            0xd_4ba0_124a_d4ef, 0xe_332c_c6e7_56de, 0xd_1a34_ecef_75fa, 0x4_7224_078a_b879,
        ]),
        y: FieldElement([
            0xb_3341_bb1c_0834, 0x0_c5ab_5feb_6916, 0xc_9b0c_a449_48cf, 0xc_ce47_5b9c_fbf9,
            0xe_bbcc_3f6c_3e32, 0xa_0111_b47b_c9fd, 0x7_0059_5b9e_86f1, 0xe_3649_38c6_adde,
        ]),
        k_xy: FieldElement([
            0xf_0d2f_7fb4_0b18, 0x5_d21b_f491_c171, 0x1_dd97_29d9_b520, 0x2_dd95_aef3_a95e,
            0x7_92f1_be56_6424, 0x6_6f76_bc45_246c, 0xd_5c50_591a_bea4, 0xf_ba0e_076d_fa75,
        ]),
    },
    AffineNiels {
        x: FieldElement([
            0xb_5ff3_7845_ce59, 0x5_1000_a94a_e3bc, 0xd_77bc_eeca_af26, 0xa_c6f0_5a18_79a4,
            0x4_41d0_fc5e_1c18, 0x9_96a2_0d3a_413c, 0x5_6df7_8afd_d5e4, 0x5_9bb9_ca3d_f8be,
        ]),
        y: FieldElement([
            0x3_83c0_c6ee_2824, 0x5_472f_b014_5b1b, 0xa_a998_52f4_aa92, 0xb_d681_21f6_0efb,
            0x5_4ebb_05a0_11f0, 0xa_ea60_ebee_813f, 0xb_42d6_ac6d_1625, 0xa_fcb2_c202_cbeb,
        ]),
        k_xy: FieldElement([
            0xf_67e7_ac87_b704, 0x8_33de_fb92_3453, 0x2_d793_7d0c_7004, 0x6_4dff_8341_2ae8,
            0xb_02e5_b4ab_144a, 0x8_ae42_5417_54ee, 0x7_96b5_4de5_17ed, 0x9_7d9b_78b3_4b69,
        ]),
    },
    AffineNiels {
        x: FieldElement([
            0x1_b159_eab0_e81f, 0xc_18cd_629f_8279, 0x6_6fc2_05d3_bf26, 0xf_425c_4165_f8fc,
            0xf_2268_6b3a_4c22, 0x4_ed0b_8139_d931, 0x5_aace_beea_7c03, 0x8_a013_832b_7271,
        ]),
        y: FieldElement([
            0x6_2d83_66b9_47ac, 0x5_d888_5584_cbba, 0x5_234e_1b90_23fc, 0x2_4809_42ad_6b3d,
            0x0_ea59_5ded_2596, 0x8_4bce_450e_beda, 0x7_fdf7_12e4_8265, 0xe_2187_e240_b8d9,
        ]),
        k_xy: FieldElement([
            0xc_d67f_c6b6_1137, 0xb_f297_a44d_82dc, 0x4_0215_55a6_9599, 0xd_827c_6029_2825,
            0x6_b0ae_0f60_3802, 0x2_5cd9_e42d_0841, 0x4_9365_5788_9331, 0x2_e29e_f246_3f15,
        ]),
    },
    AffineNiels {
        x: FieldElement([
            0xc_85f0_7d55_670f, 0xb_f5e7_6f00_2017, 0x9_df01_1d8d_30e2, 0x1_4914_144e_17a6,
            0xc_1323_d283_c93d, 0x2_47e2_63d8_5ac0, 0x7_acff_23a0_9d4d, 0x0_4e1a_714d_b4de,
        ]),
        y: FieldElement([
            0x7_ab0e_4313_198d, 0x2_c030_b0db_d142, 0x2_2262_9e81_ed26, 0xa_0c83_1220_1fe7,
            0x5_bac2_3de3_2d44, 0x5_9490_3dfb_a719, 0x1_f151_ca0e_3bc3, 0x5_78e9_447b_cf4c,
        ]),
        k_xy: FieldElement([
            0x8_d205_aafd_5f1c, 0x5_73f4_1808_1b38, 0xb_c6b7_5973_601a, 0x4_e191_82e0_6a3e,
            0x4_d1e9_7546_6830, 0xd_f485_8362_be3c, 0x7_f9c2_47cd_9334, 0x3_1d8c_d093_5618,
        ]),
    },
    AffineNiels {
        x: FieldElement([
            0xe_b962_e9aa_4722, 0xb_1d02_1558_d277, 0x2_3be6_0e69_2db6, 0x8_db06_9b69_8211,
            0x5_53bd_cbe8_6a8a, 0xc_4507_4cbf_2493, 0x1_9489_e2c1_2c67, 0x3_c65a_a06c_0cbe,
        ]),
        y: FieldElement([
            0x6_c116_8744_22a6, 0x1_6f72_f3f3_7dda, 0x8_6ab7_fad9_c89e, 0xa_5b30_7442_f2b9,
            0x7_0f6c_2b2e_9abd, 0xf_16c0_8e86_cc90, 0xa_9078_743d_67fe, 0x6_fb42_9e7e_c764,
        ]),
        k_xy: FieldElement([
            0x0_6a33_9ae3_9676, 0x7_8c09_6f99_0514, 0x9_dd53_0e91_a913, 0x5_27d6_5bb1_f7f5,
            0xe_ba10_31cc_f456, 0xd_8e74_536f_6cb0, 0x7_61cf_255d_fbc7, 0xb_ae69_c9b2_129c,
        ]),
    },
    AffineNiels {
        x: FieldElement([
            0x8_4a8d_a482_65e1, 0xb_2355_23e0_eea1, 0x6_c9bc_88a6_e9cb, 0x0_51fa_87a5_d35e,
            0x0_6dc2_6d26_c404, 0x0_50a1_a7e2_a8d8, 0x7_7403_fb13_c4d5, 0x1_b101_b00b_afe5,
        ]),
        y: FieldElement([
            0x0_b016_ae78_a60a, 0x3_4a3d_fb91_8d4b, 0xc_c36e_01d9_de3e, 0x5_c977_943c_ce39,
            0xd_2988_e190_f01b, 0x6_ec05_2e6c_4ddc, 0x1_1567_27ed_5f47, 0x2_15e9_e006_ac19,
        ]),
        k_xy: FieldElement([
            0x5_ede8_3a9d_cfc8, 0xb_957d_0b68_4cd8, 0x6_60fe_7eba_3252, 0xf_19fa_e08a_f0b1,
            0x0_198a_bf42_feac, 0x1_319d_6b92_dd95, 0xd_9b5e_da58_7eb5, 0x3_e607_97ca_3333,
        ]),
    },
    AffineNiels {
        x: FieldElement([
            0xf_f683_a328_b388, 0xe_a626_c5c1_6176, 0xd_18a9_5090_6517, 0x1_cf5c_2747_fc75,
            0xc_f8fa_16f7_a66a, 0x4_4447_cd9c_cb09, 0x3_942a_819e_ad9d, 0x4_2dfb_83c3_958a,
        ]),
        y: FieldElement([
            0xf_fd77_5361_036f, 0x1_a544_eaaf_6955, 0x3_d70d_9e68_e212, 0x9_f5c7_debc_f1d3,
            0xa_3b1b_9c41_5c07, 0xa_f27e_1638_c015, 0xd_bdb7_ace8_6509, 0xf_57a5_478a_8a64,
        ]),
        k_xy: FieldElement([
            0xc_ad66_7375_ecf3, 0x8_c6b5_96d8_310a, 0x5_77e7_4600_a869, 0x6_c62e_fa67_cabd,
            0xc_30af_a0d3_f93b, 0x7_ced3_4d37_f8bd, 0xc_2a96_357f_545d, 0x8_e743_9bc1_2c02,
        ]),
    },
    AffineNiels {
        x: FieldElement([
            0x0_dac1_1af7_ea63, 0x6_911e_cac5_a074, 0x7_3e9f_013a_ab91, 0x1_a1fa_4934_1c1e,
            0x8_795d_88e6_7b62, 0x8_3c16_3082_070b, 0xb_b22b_d669_a989, 0xc_dc2f_1812_6de9,
        ]),
        y: FieldElement([
            0x7_2467_73ab_855a, 0x5_1351_e13d_6458, 0x6_b487_2237_bdd1, 0xf_26e9_171c_f47a,
            0x6_17fb_df99_ce9f, 0xc_ec55_eea2_4718, 0xe_44af_7f1b_8a0b, 0x2_26cd_6c1a_af42,
        ]),
        k_xy: FieldElement([
            0xc_ee54_1e63_caec, 0xa_6a98_a58e_19d9, 0x9_e3dd_806e_e2a8, 0x7_34dd_5699_7e9c,
            0x7_2301_ad6b_86a8, 0x1_c87b_8f30_e9ed, 0x7_8d63_71d9_e00e, 0x3_ed1b_8b21_739d,
        ]),
    },
    AffineNiels {
        x: FieldElement([
            0x5_5a8a_4edb_e3d4, 0xe_f266_5cc8_4a89, 0xe_5f28_da34_e4c6, 0x9_4b41_70d1_84a3,
            0x6_e56f_2a57_2af8, 0x5_6b64_e29a_9388, 0xf_5182_1d05_4668, 0xe_e720_60c2_d6ed,
        ]),
        y: FieldElement([
            0x5_44f2_8b24_aab4, 0xe_7e8e_2037_9a8a, 0x7_9dbd_b569_65f4, 0x2_2e9f_8564_c2e5,
            0xd_10f3_153e_832c, 0x9_55d1_1299_d5ff, 0xc_33d6_fae4_c391, 0x4_b2a3_c24c_9d47,
        ]),
        k_xy: FieldElement([
            0xc_d775_587d_d3bb, 0x3_a928_1176_c776, 0x2_52d1_a7bb_43ba, 0x1_12d2_d7e9_bd14,
            0x5_134b_07cc_85fb, 0xd_4b0a_a28d_4821, 0x1_8c03_9c13_d35f, 0x5_5d6c_9157_d871,
        ]),
    },
    AffineNiels {
        x: FieldElement([
            0x4_2ba8_2bd2_c01c, 0x7_75f6_efa5_576f, 0x1_e39d_7feb_942c, 0xd_2e9b_3199_0999,
            0xa_7673_04c7_b22f, 0x9_6194_1e38_0512, 0x0_9750_505a_da83, 0x2_9318_bdb8_2cfb,
        ]),
        y: FieldElement([
            0x8_0211_8e57_6c17, 0xe_1226_6339_9a72, 0x9_6426_a763_afe4, 0xe_24c1_37db_8f42,
            0xf_e834_b9ea_0f65, 0x0_81cb_dbf2_a1d5, 0x8_41fb_68af_dd50, 0xf_5698_7de1_bded,
        ]),
        k_xy: FieldElement([
            0x7_63af_6f01_8a88, 0xe_f97f_3d3d_836c, 0x2_82ab_96fd_b463, 0x3_7198_71f7_4c40,
            0x7_0f5d_1947_cdb2, 0x5_a30f_f6fe_09e2, 0x8_eeff_7450_79c2, 0xe_0933_262e_15fe,
        ]),
    },
    AffineNiels {
        x: FieldElement([
            0xf_4e31_b36a_1421, 0x0_663f_69cd_d092, 0x2_c7fb_5fa3_9ee2, 0xb_a289_85b5_c3ca,
            0xc_4b02_80f6_142f, 0x8_59c5_3008_b380, 0x3_d46e_5c6e_0fa9, 0xa_13f0_d0bc_f775,
        ]),
        y: FieldElement([
            0xc_0fb3_6150_3da7, 0x8_abc2_0dbe_5f71, 0xc_2001_6c71_814d, 0xd_c591_a1e7_c876,
            0x8_8042_0d19_17be, 0xe_4e60_e01d_0cc1, 0x8_b233_5ecf_0edd, 0x4_7602_8425_9e50,
        ]),
        k_xy: FieldElement([
            0x0_09c5_442e_7718, 0xd_f21a_ae6f_530e, 0x1_ded6_3d98_a54a, 0x0_01e8_8c43_c6d6,
            0x5_622b_ae7d_b95a, 0x5_68c6_748b_f00d, 0x3_f0be_402a_0126, 0x2_7b58_b6dc_3ee1,
        ]),
    },
    AffineNiels {
        x: FieldElement([
            0x8_4d65_27c6_b545, 0xd_c939_106f_5006, 0xf_5d7d_bf54_1a15, 0xe_9728_83a3_06b7,
            0x8_2b7c_f8a1_2c21, 0x1_5274_dff5_957a, 0x5_a5aa_3d8a_c4b2, 0xf_519f_19dc_5a19,
        ]),
        y: FieldElement([
            0xc_b30a_820d_0a43, 0xa_9d84_1ec7_bb69, 0x0_0078_f1c6_2b0f, 0xf_3323_b108_6720,
            0xf_8fbe_a23e_8bdb, 0x5_4c81_46cf_4830, 0x2_a97c_4514_09f5, 0xf_30b2_ecb2_2c37,
        ]),
        k_xy: FieldElement([
            0xf_21b0_bc99_7021, 0x8_32b0_bf8d_5235, 0x9_fdd4_b12f_217f, 0x9_b78d_5a9f_ac12,
            0xc_ed34_2e7c_0ec9, 0xf_8979_1f32_2119, 0x8_b74e_b037_01c7, 0x0_5067_7b8a_3243,
        ]),
    },
    AffineNiels {
        x: FieldElement([
            0x9_b282_42a2_ed58, 0xc_39d8_b136_af82, 0x9_e275_d23b_990b, 0xa_2be8_9484_79de,
            0xc_cd19_7274_d498, 0x2_c50b_f73f_84ca, 0xe_6b3c_b116_e50e, 0x3_4f08_0d2f_ab03,
        ]),
        y: FieldElement([
            0x7_8cbd_e090_3e91, 0xb_c75e_30af_e0b8, 0xd_cf9a_6344_b199, 0xd_7b59_615c_d8e1,
            0x3_a787_a3e9_dd30, 0xb_7eff_5e0a_0107, 0x9_94f7_3775_7e6d, 0x7_968a_fc2b_ae10,
        ]),
        k_xy: FieldElement([
            0xb_5b08_9abb_0e29, 0xf_38f4_7bef_3654, 0x1_64b1_e584_1798, 0xb_e091_27c9_55f0,
            0x5_c574_d650_4d4a, 0x8_75bc_02e3_c3ec, 0xa_f692_f439_2e9a, 0xa_6430_7e72_c047,
        ]),
    },
    AffineNiels {
        x: FieldElement([
            0xe_ace7_c91d_7f0d, 0x8_ff42_c016_f47e, 0xd_6331_1d23_6089, 0x6_1328_195a_edbf,
            0xd_ba8f_432b_40ce, 0x5_e585_141d_092c, 0x8_b372_b2f4_1482, 0xd_b969_5b74_7421,
        ]),
        y: FieldElement([
            0x8_20f7_c244_1fda, 0xe_e7e0_974e_19b0, 0x9_1861_9667_0ad1, 0x0_b602_f374_3497,
            0x2_2152_2b5a_d0a5, 0x8_9fe1_f518_1253, 0xf_f1bc_7785_0330, 0x2_abf0_b441_e702,
        ]),
        k_xy: FieldElement([
            0xb_9fbb_fe82_dcef, 0x6_0bbb_d5a2_fefa, 0x3_dc8d_79a4_1135, 0xc_7e37_3f15_319c,
            0xf_4f99_02f7_4799, 0xf_fe0b_c82e_3254, 0x6_06d5_7f2d_ffac, 0x1_e0d6_6c04_ddc4,
        ]),
    },
    AffineNiels {
        x: FieldElement([
            0x6_d0ca_c870_db2d, 0xa_3120_4cf6_a486, 0x4_ff76_0534_d44f, 0x3_68c5_3757_5c3f,
            0x2_ed6f_95ff_43e0, 0xd_fc81_b0a9_f2dd, 0x3_af9c_fa1a_a326, 0x2_deba_1cec_e936,
        ]),
        y: FieldElement([
            0x0_d862_2603_59e2, 0x4_0b12_f653_1767, 0x1_9db8_bece_8949, 0x1_c547_d4d7_a652,
            0x7_4ea1_7a81_c755, 0xd_251e_1894_0787, 0x7_2990_b29c_ebc1, 0x8_4f3d_ccac_b7d9,
        ]),
        k_xy: FieldElement([
            0xb_6843_d37b_e6cb, 0x7_63ca_f248_1671, 0xb_3d3e_fef1_be2c, 0xd_3cb6_9af2_a05d,
            0x9_09ce_eb28_11ce, 0x4_f040_cded_959e, 0xb_2453_fe7a_4d6a, 0x3_b21c_0ede_1bc2,
        ]),
    },
    AffineNiels {
        x: FieldElement([
            0xd_8a94_5423_a717, 0x5_3334_1459_fe00, 0xb_c789_fb92_a478, 0x4_5986_52c7_aa9f,
            0x8_2778_b239_9f86, 0xb_1004_7498_1548, 0x9_9d4d_7ec2_d106, 0x2_13bb_b19f_3b56,
        ]),
        y: FieldElement([
            0xa_ed0e_3921_ab86, 0x2_5e15_80b3_861c, 0xc_6cb6_158c_6f72, 0x3_2770_75a6_e617,
            0xa_a371_0eba_38fd, 0xe_c498_0873_8e38, 0x9_dded_0d3d_f8e7, 0xc_54b7_1908_6e6a,
        ]),
        k_xy: FieldElement([
            0x5_3166_6fd7_8379, 0x4_8d92_6f0b_6fb2, 0xe_5829_3a3a_d182, 0x3_e85c_b15a_9339,
            0x6_c17f_8247_d5c7, 0xd_d53e_9dbd_38b4, 0x7_6b91_2c70_1856, 0xd_6017_755c_6621,
        ]),
    },
    AffineNiels {
        x: FieldElement([
            0x2_a660_5933_b399, 0x0_4af0_49f9_3084, 0x8_ef41_07de_5d35, 0xd_4c7c_4f20_2228,
            0xd_a9ea_e626_18b9, 0xf_10eb_6dc0_748d, 0xf_b813_7c39_bf76, 0x7_b88d_9ea7_6b99,
        ]),
        y: FieldElement([
            0xd_3862_5f2c_6b90, 0x3_b8b5_ea6f_4300, 0xa_a25e_1add_7d41, 0x3_4f21_6ef2_6c47,
            0x1_74cf_b3af_45ac, 0xb_cb4d_510b_62f0, 0xc_f7d6_1d8b_e6f5, 0x8_3133_9a9b_cef1,
        ]),
        k_xy: FieldElement([
            0x7_c08f_9f6e_a3ef, 0x3_2b5b_6a18_8780, 0x7_bef0_27cd_dce6, 0xb_e0f8_6e74_fe0e,
            0x7_365d_8b18_fcfa, 0x1_6fc8_316c_bcba, 0x5_11dc_1782_1952, 0x3_90f2_2652_0f5c,
        ]),
    },
    AffineNiels {
        x: FieldElement([
            0xe_bbda_f675_3961, 0x4_4d01_39ee_1c5e, 0x5_bb04_5ffc_2249, 0x0_49ae_bda3_84a4,
            0x4_460c_47b7_575e, 0x8_a027_3b60_91cc, 0x3_76c2_9158_92aa, 0x4_2826_680c_aa29,
        ]),
        y: FieldElement([
            0x8_974c_8569_09bc, 0xe_8a26_878f_1bbc, 0x1_35ef_d1f3_2dda, 0x9_bde4_eec0_a759,
            0x1_27ad_4a2f_53e8, 0xd_bdab_ae22_dd25, 0xb_c5f5_ba51_ded6, 0x6_24dd_4228_6a80,
        ]),
        k_xy: FieldElement([
            0x1_b4fa_eb41_d90a, 0x2_5efb_955d_cfb2, 0xd_5f79_1d14_b564, 0xd_572b_f3a0_a580,
            0x1_c761_bb0a_3bc8, 0x5_f1b3_aa1c_ad2b, 0x9_6d55_bbce_2948, 0x8_10a1_8065_362f,
        ]),
    },
    AffineNiels {
        x: FieldElement([
            0x8_d5cf_a459_9eb4, 0x8_1f40_8c05_8dce, 0x1_2128_b866_2e4a, 0x3_55a3_240d_0f24,
            0xe_1601_ddc7_79ab, 0x6_0405_5472_8add, 0x7_e122_e013_1671, 0x5_c0ec_0398_9775,
        ]),
        y: FieldElement([
            0xb_64e3_d8f2_9cd5, 0xa_021b_63af_d02f, 0x2_e840_d73e_b752, 0x2_7c68_bbc0_1fac,
            0xf_2714_efd9_cdeb, 0x4_9f70_0e22_0048, 0xf_cd53_83a9_1a92, 0xf_0a2d_717f_7291,
        ]),
        k_xy: FieldElement([
            0x0_d7d3_c297_35e1, 0xe_d2ea_d310_16a1, 0xe_d8b0_8153_71ed, 0xb_af4c_e104_1f8c,
            0xc_182f_fe93_0382, 0x8_2860_ce34_4519, 0x0_a045_9684_74f5, 0x8_081a_eb2e_0554,
        ]),
    },
    AffineNiels {
        x: FieldElement([
            0x3_7db7_b6e9_f449, 0xc_a108_e0d1_a155, 0x9_e1cb_90c5_9bab, 0x6_b067_9b15_1990,
            0x1_44ca_f3d1_449d, 0xd_f5c4_6ef0_ab6c, 0xd_c05d_a721_26f2, 0xf_a016_57e2_c28d,
        ]),
        y: FieldElement([
            0x4_2dfd_d5b1_23f3, 0xb_21df_35ea_d6c9, 0x4_6e2b_f831_264a, 0x3_b0fc_37d6_c743,
            0xc_495e_e760_e652, 0x8_4fe4_b844_b0da, 0x7_c837_1652_c927, 0xb_64d0_a34b_d555,
        ]),
        k_xy: FieldElement([
            0x2_c32f_ba90_5a44, 0xa_fe2f_4ff2_5b26, 0x8_d72b_3d9f_71a2, 0xd_b727_b192_2404,
            0x3_dd29_ce53_9667, 0x9_922a_b7df_dc38, 0xb_3563_4dac_29e0, 0x6_2c45_ca14_4bf9,
        ]),
    },
    AffineNiels {
        x: FieldElement([
            0xd_d185_331e_51fb, 0x6_b508_ae29_231d, 0x6_f18c_39d4_20c9, 0x4_b3db_6595_77a9,
            0x0_6f0f_2e8d_5ee2, 0xd_2f26_4b92_68a5, 0x6_ea80_b3de_0f84, 0x6_927d_7bb4_a981,
        ]),
        y: FieldElement([
            0x4_5c88_7167_f59f, 0x2_7dda_ea27_8ecc, 0xd_f594_d320_5eca, 0x7_877f_0d0e_2cd1,
            0xd_b722_efa3_d5bd, 0x1_655a_ecee_68e0, 0x3_0f05_ac17_17bc, 0xa_7f09_24c1_2222,
        ]),
        k_xy: FieldElement([
            0xc_41e1_f0c0_d4f0, 0x3_b8c7_e6f5_6201, 0x9_ab58_7586_c25c, 0x8_34b5_ee85_7126,
            0x9_170d_43c2_e4b4, 0x5_a10a_98d3_fe90, 0xe_e3c8_a5d3_7efb, 0x9_d1ed_40d5_9808,
        ]),
    },
    AffineNiels {
        x: FieldElement([
            0x3_9581_f646_9831, 0x9_47bb_2e8c_3ba2, 0xb_3c6d_7735_3687, 0xf_2c90_89d8_9d58,
            0x6_476d_500c_7b7d, 0x7_18c3_5f9c_7310, 0x4_9efc_9e2e_aee4, 0xa_b128_0f0d_90a9,
        ]),
        y: FieldElement([
            0xd_ae09_b7db_cc70, 0xb_8112_fadd_13d1, 0x0_2d55_3aab_749e, 0xe_e478_52fd_ffcb,
            0x2_b971_b8dd_8592, 0x9_036c_be8c_f378, 0x4_81ff_c86c_61a4, 0x7_57e9_0d89_89ad,
        ]),
        k_xy: FieldElement([
            0x1_959f_b70b_5f41, 0x5_95fc_62f3_1f2e, 0xb_65b0_e645_c498, 0x3_3380_afca_96a3,
            0xc_d971_586e_226c, 0x4_c94f_e3f5_46bd, 0x9_02ef_d19f_de55, 0x1_df44_67b6_f61d,
        ]),
    },
    AffineNiels {
        x: FieldElement([
            0x1_e60c_0c2c_53f9, 0xe_2fd2_3165_41ea, 0xf_43f4_96eb_c2b7, 0x5_8b40_c27f_f3a4,
            0x4_2540_8408_2dba, 0xb_5fc9_c1a5_246d, 0x9_8896_707f_99ce, 0x1_1619_e098_1395,
        ]),
        y: FieldElement([
            0x3_4fab_fde4_cd3b, 0x5_7fad_2445_d610, 0x1_8c62_af40_5d07, 0x8_3329_8339_7b8c,
            0xb_5085_d9cd_94a5, 0x0_11de_475c_bd78, 0x0_798c_bda7_d588, 0x7_92e4_db84_fb14,
        ]),
        k_xy: FieldElement([
            0x7_19d4_ba5f_c329, 0x4_8a27_f941_5e94, 0x4_2b30_ca47_9665, 0xc_cbc0_316c_7b06,
            0x8_973d_b742_d51d, 0xd_abb2_c53b_5240, 0x9_bd27_084a_2698, 0x3_7ce3_041f_4a69,
        ]),
    },
    AffineNiels {
        x: FieldElement([
            0x6_3883_f128_d7fd, 0x1_3f88_a39b_7c26, 0xd_32eb_b5d4_f4bb, 0x4_4afe_3df0_45f7,
            0x2_7878_a196_c8d8, 0x2_0cea_834c_12c4, 0x6_92a0_cdff_17b1, 0xf_f3ab_8f43_9f59,
        ]),
        y: FieldElement([
            0x8_409f_936b_7fbc, 0x1_c273_6589_13d5, 0x2_c8b8_858f_8a8b, 0x4_c85d_72f3_0827,
            0x5_9a2a_40ce_737f, 0xd_624b_2eb2_2f54, 0x2_b167_f491_0afd, 0xc_842e_b34f_805e,
        ]),
        k_xy: FieldElement([
            0x5_e1d5_4076_c188, 0x0_8eb5_2883_f825, 0x1_cf99_23af_7d34, 0x8_6560_97cd_1431,
            0x7_eaff_3eeb_e43b, 0x0_36a4_e760_7b77, 0x7_9de6_458c_2758, 0x3_a450_7df0_6988,
        ]),
    },
    AffineNiels {
        x: FieldElement([
            0x7_e71b_98d4_1182, 0xc_7dec_5700_4bac, 0x7_ae2e_3336_39b3, 0x5_d984_3569_8717,
            0x5_6ef6_c07b_7e00, 0xc_f01e_75d2_8d92, 0xe_ffe5_ff48_d01b, 0x4_b4ea_7216_6c70,
        ]),
        y: FieldElement([
            0xb_7569_da40_fd56, 0x0_037a_bb23_5355, 0x0_cb1c_99de_9412, 0xd_758b_fcfe_e8d1,
            0x9_8bde_765d_dc7e, 0x9_40c9_acd8_d343, 0xe_cd3f_9d0f_2d0f, 0xa_3be5_d530_f83b,
        ]),
        k_xy: FieldElement([
            0x0_38e7_275c_e046, 0xf_e010_6319_21e4, 0x2_a3a6_a3f3_9295, 0xa_2509_bbf7_a090,
            0xe_ea17_fc6f_c9b1, 0xb_841d_4067_36e2, 0x2_baee_df13_75bd, 0xe_ee3a_4c08_20e5,
        ]),
    },
    AffineNiels {
        x: FieldElement([
            0xa_d327_e9ac_dc12, 0x3_c173_627d_936a, 0x1_b635_2acc_bef2, 0xc_abe4_ad99_75ee,
            0xa_7e7e_24b6_06bd, 0xf_b4e1_b956_91d5, 0x4_31e4_e607_6259, 0xe_704c_34c7_649a,
        ]),
        y: FieldElement([
            0xa_b2eb_6542_9d0b, 0x7_b795_23df_f5df, 0xa_eced_f0aa_4102, 0x9_ba49_0ada_102f,
            0xf_548b_d5fd_90c6, 0xf_8280_803b_3641, 0x5_296d_af5b_84e1, 0xe_7362_1cfb_a63a,
        ]),
        k_xy: FieldElement([
            0x2_30b3_ebe2_73b1, 0xa_78e5_6023_2af7, 0x5_06bf_186f_1cb2, 0x8_c66b_03a0_e0d0,
            0x9_ae02_ec98_0503, 0x9_0aa1_ea08_ef96, 0x4_ec71_eda4_7e3e, 0xd_c11a_54c1_58eb,
        ]),
    },
    AffineNiels {
        x: FieldElement([
            0xf_1ed7_2d32_9593, 0xe_acff_3775_92d0, 0x6_20e6_9cf6_db77, 0xa_55d2_5b3e_be89,
            0xa_8e1f_5796_7565, 0x8_ef3d_81d4_c193, 0x0_21dc_6f21_6065, 0x3_121c_1f79_cf94,
        ]),
        y: FieldElement([
            0x3_fa72_a976_8627, 0x7_1394_58c1_ad14, 0x7_2f94_c129_3d12, 0x6_58e6_a4da_0d7a,
            0x1_6e8b_ddfb_3c4c, 0xe_3333_9dd6_cc11, 0x0_0d8a_2ea7_f847, 0xf_2df3_9cd8_d0ae,
        ]),
        k_xy: FieldElement([
            0x2_c377_f989_0020, 0x2_7a96_5079_e20a, 0x7_49f6_b28b_3434, 0x3_7a0e_0c15_11e0,
            0xc_a4ec_fb3e_93c7, 0xb_18aa_d2b9_7647, 0x2_eaef_8c9e_2900, 0xb_45e6_98a4_9df5,
        ]),
    },
    AffineNiels {
        x: FieldElement([
            0x2_89e8_4801_c005, 0x6_d7ce_f1ac_71cb, 0x1_2990_3166_b772, 0xd_f9db_0706_30fe,
            0x0_0866_d208_0f57, 0x0_d7de_f3e3_e5f8, 0xe_516f_2084_a404, 0x9_818e_e91d_4080,
        ]),
        y: FieldElement([
            0x3_7857_079f_76b9, 0xe_03e7_84c8_945c, 0xe_7966_98e6_0666, 0x6_8bd7_4843_4f13,
            0x4_04b9_0453_0601, 0xc_5429_1975_bfdf, 0x1_111f_8985_2075, 0xf_b092_962c_13ca,
        ]),
        k_xy: FieldElement([
            0x1_d554_2266_7f3d, 0x8_f427_083d_aada, 0x5_7943_bce2_0cbe, 0x8_8123_2cf5_dec1,
            0x3_e5bd_799d_5ff4, 0x8_e147_908a_231c, 0x6_dc58_2d06_71cc, 0x7_ec73_3ee7_a5c0,
        ]),
    },
    AffineNiels {
        x: FieldElement([
            0xa_5f19_af69_b4bb, 0x8_7281_1eee_e154, 0xa_a23b_5dfa_b859, 0x4_929a_f1ff_39a7,
            0x6_c03d_7d26_c609, 0x3_7fd6_70e9_1179, 0xf_7bfe_291c_802b, 0x1_b5b8_d361_ad2c,
        ]),
        y: FieldElement([
            0x7_6456_d379_7d23, 0x2_445a_4753_9d92, 0x3_b0b1_0b28_baea, 0x7_e816_cdd6_3b5c,
            0x9_7146_82a3_eefb, 0x7_0291_9426_99f0, 0x1_dbcb_8b19_dba5, 0x9_0cfc_85b0_3078,
        ]),
        k_xy: FieldElement([
            0x0_e955_ed85_d814, 0xc_b094_8045_1083, 0x9_f498_b25b_985f, 0x5_87e1_0734_be51,
            0xc_b53c_0b89_8295, 0xd_e9e0_9aca_5181, 0xc_9670_a05e_a7f6, 0x4_562c_0b11_d9c2,
        ]),
    },
    AffineNiels {
        x: FieldElement([
            0x5_9f95_948e_844a, 0xa_b794_f094_b423, 0x6_607e_08cf_b88f, 0xb_f4d2_2d86_0d42,
            0x9_21cb_3ae6_cdc8, 0x5_9700_9579_91b6, 0xe_b19a_c818_28d4, 0xd_1cca_822b_29d6,
        ]),
        y: FieldElement([
            0x3_9df1_f7c8_8e2d, 0x6_9d4c_adae_caf8, 0x8_3654_a7db_6561, 0x6_e415_93ba_04aa,
            0x5_adfb_33b7_1911, 0x7_28b9_5e02_3c26, 0xa_1e8b_7aaa_b1e3, 0x8_74dc_c934_2b05,
        ]),
        k_xy: FieldElement([
            0xf_4d93_c608_849e, 0x5_4be7_77a3_e0ed, 0x7_9c68_9c3c_2698, 0x5_15a8_5172_1f9b,
            0x0_e7c9_af7f_2212, 0xf_23f8_a69e_48d1, 0xd_fbca_ac33_c8da, 0x8_7e14_c0fc_c181,
        ]),
    },
    AffineNiels {
        x: FieldElement([
            0x0_b32e_6d7a_a684, 0x6_7891_6f92_2216, 0x5_4136_be15_091a, 0x0_6881_59e7_a32f,
            0x7_6b63_7682_48d7, 0x6_0104_47e1_a933, 0x2_c92e_6767_1e46, 0xa_0e26_bf5e_e986,
        ]),
        y: FieldElement([
            0x2_88ce_a620_aabd, 0xb_9954_943b_a219, 0x1_65e9_3137_fec0, 0xc_23b9_9062_fa0a,
            0x7_7dc1_11ee_909f, 0xd_9c78_e47f_2ddb, 0x9_850f_bd70_2432, 0x5_2593_6050_2f00,
        ]),
        k_xy: FieldElement([
            0x1_e60a_3077_72fc, 0x8_3ed6_0283_d92e, 0x3_0982_fa44_aa43, 0xd_72d4_466d_85cf,
            0x5_a61d_651b_58da, 0x7_4125_8030_a99e, 0x0_b276_0c65_f53d, 0x2_aaa5_d1e8_e05d,
        ]),
    },
    AffineNiels {
        x: FieldElement([
            0xa_decd_4443_f971, 0xf_68ca_b2db_e1d4, 0xa_861b_59d9_0e63, 0x9_5e65_ac7f_539c,
            0xd_c769_748a_6e88, 0xa_5ed9_cf1b_ff82, 0x4_cb06_6bd8_846b, 0x3_e375_1977_105d,
        ]),
        y: FieldElement([
            0x8_60dd_6429_c9c1, 0x9_e12b_a520_064e, 0x0_17a6_e536_51f6, 0xa_9e8e_b272_107f,
            0x9_1a52_2f74_cae4, 0x6_6152_021c_aab5, 0x6_c102_68f0_4515, 0xc_9e2c_d488_84f2,
        ]),
        k_xy: FieldElement([
            0x5_2b8d_9b4b_1559, 0x3_1b29_6821_6d27, 0xe_5d91_41b1_0b2f, 0x9_b485_8946_3012,
            0x3_e0a2_99bf_b501, 0x0_065c_02ae_1dff, 0xb_d6f1_9e7b_f67e, 0xb_ae50_8c34_eb36,
        ]),
    },
    AffineNiels {
        x: FieldElement([
            0xd_a5b5_778f_b627, 0xd_7f17_e2f5_c291, 0x3_391d_d315_6517, 0xc_105d_4d1c_30c1,
            0xb_2410_4059_b005, 0xf_096c_21fa_3c76, 0x3_56ea_53dc_5bb8, 0x6_8faa_2f67_79ce,
        ]),
        y: FieldElement([
            0xb_1845_0fcf_ec24, 0xd_0f3f_2614_4e31, 0x3_7351_0e18_b01d, 0x8_b0aa_52a1_05b8,
            0x1_9177_1e0a_2136, 0x3_32c6_63c9_bea7, 0xf_eab1_3688_3158, 0x6_f05c_e8d6_42d4,
        ]),
        k_xy: FieldElement([
            0xd_e8d0_3f1d_52d7, 0x2_8ce1_cdc1_d05b, 0xf_59d4_3422_335c, 0x2_e00f_e960_e5c0,
            0x3_bfc7_8aa4_de0e, 0x4_c681_517a_a205, 0x3_7af2_df1d_ea08, 0x2_c316_77fc_7b2f,
        ]),
    },
    AffineNiels {
        x: FieldElement([
            0xe_9201_48a5_f6ad, 0x3_eeb4_8d11_8f7e, 0xa_e045_0bb1_fe1e, 0x7_e9f9_42fb_0bd1,
            0x1_fcff_6c6e_f37d, 0x0_c961_57ed_c989, 0x8_e971_a9fe_3c0a, 0x0_950e_5920_7fff,
        ]),
        y: FieldElement([
            0x8_0ec3_eb30_2a71, 0x5_f2af_1eda_bfd5, 0xf_637d_2115_ce10, 0x8_41be_6969_7075,
            0xf_b4f3_8c37_65ae, 0x0_2c5c_7177_e87a, 0x1_879e_75ae_01fc, 0xa_8479_32e1_7e3a,
        ]),
        k_xy: FieldElement([
            0x1_f47d_d0d1_f2b5, 0x6_8f98_e63b_c273, 0x7_5dd7_1793_c82d, 0x8_836a_7627_cb67,
            0x0_ad77_82cc_f020, 0x2_bf12_2fca_5100, 0x0_8fc0_ddd0_bd06, 0x0_cf5b_57e8_cd23,
        ]),
    },
    AffineNiels {
        x: FieldElement([
            0x3_e18a_b939_3bb8, 0x3_1c5e_e6be_de70, 0x2_047d_d3da_e484, 0xf_1bf3_08fa_d776,
            0x0_e0c3_3276_c57f, 0x3_e01e_a056_898a, 0xa_e8a1_7101_882e, 0x5_2b83_b481_0cf9,
        ]),
        y: FieldElement([
            0x7_f841_8e86_503e, 0x6_04fc_75e7_44a0, 0xc_f572_1656_c195, 0x4_4739_5e54_0c4c,
            0xe_c1bb_836a_4f54, 0x5_ab53_f485_f07f, 0x1_49fe_895c_c21d, 0x2_b4b9_77a0_8700,
        ]),
        k_xy: FieldElement([
            0x9_5095_274f_3918, 0xf_fafe_3a26_65f1, 0x1_2868_cf8b_e310, 0xc_0008_616e_5998,
            0x3_369a_9320_71b5, 0x4_8273_60d8_3df6, 0x2_0978_1046_b389, 0x1_7588_bc37_88ff,
        ]),
    },
    AffineNiels {
        x: FieldElement([
            0xc_ee63_8a7a_72fb, 0xd_7676_31a7_7521, 0x9_a73e_bde7_2c17, 0x7_c080_9335_5dbb,
            0xa_5424_c358_746b, 0xf_366a_e7c8_115f, 0x5_e938_24dc_53e4, 0x0_74a6_9cbe_bb4f,
        ]),
        y: FieldElement([
            0xb_174a_81f9_da4f, 0x3_85cc_0755_bbea, 0x0_7408_2730_236e, 0x4_f85b_53fd_c736,
            0x1_190f_e09b_7428, 0x6_5015_3b5b_98e9, 0xf_c053_97bc_4bd0, 0x2_e9fd_5500_af44,
        ]),
        k_xy: FieldElement([
            0x0_d8f5_e474_fd62, 0x5_ab71_e7fc_7312, 0x2_5571_50ac_f62a, 0x8_35c6_92b3_d1ff,
            0x9_8dd1_dbfe_f5fb, 0x9_7291_eb15_4bf7, 0xc_188e_14c6_5e5d, 0xa_08cb_0360_1c0e,
        ]),
    },
    AffineNiels {
        x: FieldElement([
            0xc_3c8e_3c7c_0322, 0x6_1756_a74b_2c0a, 0xe_7a6f_d798_ea0f, 0xa_7fa2_6a0c_09fe,
            0x9_92e3_542e_f0d3, 0x3_5c0f_3dc6_27ca, 0x9_c5d9_3339_bf43, 0xa_01d4_f5e8_c06a,
        ]),
        y: FieldElement([
            0xf_98b6_0abb_1de4, 0x3_d836_287e_5bac, 0xb_604e_6aca_748d, 0x2_4d5a_523b_bb80,
            0xa_58f1_1eb2_61c5, 0x7_8c74_6f4d_407c, 0x7_1c7d_b9c7_96db, 0xe_dc35_cec9_a241,
        ]),
        k_xy: FieldElement([
            0xd_001c_60c2_1ed8, 0x2_002a_3df1_6799, 0x2_1a66_2718_958e, 0x1_5846_3750_0928,
            0x7_8f97_7ddd_e5e0, 0x5_a874_1a69_fd11, 0x9_dbdc_53d5_0bff, 0x9_94ca_b5a1_35eb,
        ]),
    },
    AffineNiels {
        x: FieldElement([
            0xa_b5ba_eda4_4c97, 0xc_eb9b_4d85_2ed3, 0x2_01da_3cfa_60e7, 0x2_414d_4d8e_0c39,
            0x7_ee97_36ec_087b, 0xc_4c79_090e_e5bb, 0xe_7774_7b4b_eebe, 0x9_70a2_a868_f245,
        ]),
        y: FieldElement([
            0x7_a5bb_30bf_70c6, 0xe_bea9_9113_68e7, 0x4_51bc_db93_ee4e, 0xa_f354_25bc_809a,
            0xa_1474_69d1_287f, 0x0_e8d4_1c9b_87cc, 0x1_7e9f_bddd_7924, 0xb_0dc1_eedf_96f3,
        ]),
        k_xy: FieldElement([
            0x0_e659_b826_8512, 0xe_d88f_c50a_d1ab, 0x8_bc71_d995_2652, 0x6_a124_5b30_8313,
            0x6_86b5_7c62_315d, 0xf_5d04_eb03_af8a, 0x1_c1bb_5194_a1bb, 0xe_6f38_22c8_6b07,
        ]),
    },
    AffineNiels {
        x: FieldElement([
            0x9_44e1_a09d_0320, 0x9_ea8f_65a5_b838, 0xa_f75c_99c4_ffbc, 0x7_94cf_dd66_6d54,
            0xb_a93f_03d6_42de, 0x7_bcb5_7c00_cfda, 0x1_f67c_6e9b_50a2, 0xb_47a1_5493_6f6e,
        ]),
        y: FieldElement([
            0x2_ffb0_9d54_f1d6, 0x1_225c_0ecb_a79e, 0x5_77b3_dc9c_25f2, 0x9_5efa_8cd0_b18b,
            0xf_c38e_e34f_1c75, 0xa_025d_dcb3_7a0f, 0x2_c6b7_5e80_1445, 0xa_a6de_4b5e_4e18,
        ]),
        k_xy: FieldElement([
            0x8_9b7a_5974_90bd, 0x7_637a_e6e7_7c5e, 0x1_8285_d7e1_29a9, 0x8_8b30_f48b_b874,
            0x6_ff53_e3e3_dd88, 0x3_a16d_a534_5d7f, 0x6_eb53_a89e_f1bd, 0xf_5c96_9bd4_ebcc,
        ]),
    },
    AffineNiels {
        x: FieldElement([
            0x6_85ee_d3cb_8a06, 0x0_c206_5e36_db90, 0xa_087d_228e_06f8, 0x4_5b41_c978_4dfa,
            0x1_2a82_b2af_6c1d, 0x6_d5d6_a3f8_191e, 0x2_f199_a1ba_3a56, 0x0_e3ee_2370_546f,
        ]),
        y: FieldElement([
            0x1_a482_b46a_5dc1, 0x9_9c28_9ebf_efe5, 0xc_61d0_6da9_c1a2, 0x3_0dbc_e95a_1e73,
            0x7_ee46_df1e_497d, 0x5_d31f_24bf_441e, 0x2_25f6_fccd_8e6c, 0x4_7cd0_49a0_d864,
        ]),
        k_xy: FieldElement([
            0xc_0ac8_57ae_b65f, 0xf_73dc_32b9_fb6c, 0x1_51d7_96ff_89ca, 0xd_894c_d4e9_35a5,
            0x4_53da_37aa_7aa8, 0x6_25bb_1e67_c3c1, 0x6_ba4e_e42c_258c, 0x8_b896_dd07_b70a,
        ]),
    },
    AffineNiels {
        x: FieldElement([
            0xe_242a_f41e_61e5, 0x6_0946_d23e_e0ca, 0xa_36f4_2725_a297, 0x5_28d5_d664_de3e,
            0x8_6d3a_0e98_a0ed, 0x1_9f74_1925_dec5, 0x0_88ce_1222_fea4, 0xc_1688_abd2_dac9,
        ]),
        y: FieldElement([
            0x9_a961_ddfc_4b25, 0x2_b5c8_4024_f4cd, 0xa_d773_6c10_944e, 0x6_0824_ca72_4299,
            0x8_20a1_c5de_96d9, 0x0_6da9_8bdd_fd1c, 0x2_b8d8_c573_d2dc, 0x4_baa0_109b_b99d,
        ]),
        k_xy: FieldElement([
            0xf_8fe7_957d_3b9c, 0x4_3f4c_34fa_5c4e, 0x1_01ca_3390_ae57, 0xc_b7b7_1ca8_fd16,
            0x3_9cdb_40e5_121f, 0xd_3b11_4940_e748, 0x5_1ea6_47cb_d22d, 0x3_bbc0_32f8_db53,
        ]),
    },
    AffineNiels {
        x: FieldElement([
            0x7_6326_0a1f_e91d, 0xc_c87b_4c4e_a65c, 0xd_4efe_8be3_514d, 0xd_35fe_8aaa_438e,
            0x2_49e9_940a_a204, 0x5_e3bd_5aba_062b, 0x6_6ba8_3394_9fff, 0x7_9c4e_9d3a_f78d,
        ]),
        y: FieldElement([
            0x1_792f_9e63_8f00, 0x4_e230_ca2f_d887, 0x3_90da_e287_7111, 0xd_b0d0_7a03_830d,
            0x0_5778_13af_d9c5, 0xf_b738_9efc_8575, 0x2_3467_22bc_3509, 0x5_d1cf_61c1_01ed,
        ]),
        k_xy: FieldElement([
            0x6_31c7_6136_7ea0, 0x1_5679_bc01_d183, 0xa_684c_9bd1_c428, 0x4_1536_6906_0f6e,
            0x8_8f2c_8df4_7cbe, 0x7_1728_0741_b659, 0xe_8b5b_e6cf_a504, 0xc_1985_b999_6a82,
        ]),
    },
    AffineNiels {
        x: FieldElement([
            0x9_9f0e_b020_67b1, 0xa_ea88_049b_a5f7, 0x8_8fd3_8710_c660, 0x3_ed5e_40fb_d149,
            0x3_a1dc_3b90_4503, 0x1_3254_1fa1_719b, 0xb_7321_6d94_232a, 0xc_7998_5ec4_7d12,
        ]),
        y: FieldElement([
            0x3_416a_b9a7_e3ab, 0x6_c539_6c36_ecf1, 0xe_e2a3_f685_2d3b, 0x0_362d_65ac_ff27,
            0x5_a733_eeb7_5191, 0xa_d4f3_e4ec_be88, 0x3_035f_35ae_7901, 0xe_0eda_0abe_82b2,
        ]),
        k_xy: FieldElement([
            0x4_a423_0ad9_d092, 0xf_a53f_e7b9_5ae8, 0xc_cf91_df14_86de, 0x3_c23f_aca9_4b92,
            0x2_b219_abff_9752, 0x8_8a25_a2f0_4fb3, 0x3_597c_02d8_551d, 0xf_b257_b005_9de5,
        ]),
    },
    AffineNiels {
        x: FieldElement([
            0xc_cb4f_cea4_f40e, 0x8_1d31_093f_afb6, 0x3_c566_58e9_1c30, 0x7_801a_00f1_faab,
            0xa_36f4_540c_ca76, 0x9_4e2f_7a29_ebd2, 0xe_2687_f20b_7b71, 0x6_d9d0_9b00_e767,
        ]),
        y: FieldElement([
            0x4_0a0c_029f_191b, 0x1_5ae1_4477_a92c, 0xe_0b91_74ce_6c8c, 0x2_163b_3936_c6ca,
            0x9_3fa8_f996_d96d, 0x6_4af3_b2f7_bda2, 0xc_aa68_650e_0555, 0x4_90af_e538_b58a,
        ]),
        k_xy: FieldElement([
            0x6_0c6d_dcb9_c6a5, 0x6_3e4f_1a86_e409, 0xf_b506_bd6a_6548, 0x2_3ad6_bd29_4bf6,
            0x9_7204_cd02_eff3, 0x6_d82c_9469_7b89, 0x1_8e7b_4489_bb33, 0xd_9b9d_da8b_9ec9,
        ]),
    },
    AffineNiels {
        x: FieldElement([
            0x4_5b27_ebb2_6226, 0x2_7310_8acf_1365, 0xa_d1ef_3202_52a6, 0x2_abd6_f08d_8a5d,
            0x4_589c_92af_f95c, 0x7_637a_431b_0999, 0xb_e7f9_e1d8_9208, 0x1_6678_5289_2e49,
        ]),
        y: FieldElement([
            0xd_9703_04ef_9d53, 0xc_03f5_873c_c6a8, 0x8_096a_d66f_17db, 0xd_e34c_a8ea_01b4,
            0x0_45ae_b763_f49e, 0x0_312f_177b_d122, 0xc_9187_fb4b_8958, 0xb_efe7_0f91_7e95,
        ]),
        k_xy: FieldElement([
            0x4_2898_64a2_1cdb, 0x4_5daa_82a9_1aff, 0xd_02a6_b1fc_f091, 0x0_0b2f_7b76_3cf0,
            0xc_a8ba_f3e9_9fd8, 0xd_88e4_a8ab_d595, 0xa_9b28_7c08_2ee2, 0x6_6fe0_93da_dcbc,
        ]),
    },
    AffineNiels {
        x: FieldElement([
            0x9_6278_c831_dd76, 0x8_ca8f_cb15_3ec8, 0x9_806b_f61b_cf67, 0xb_6f35_874e_748d,
            0x2_f8b4_1600_8eb4, 0xd_23b6_f073_d3f3, 0xc_d0e9_28c5_6cdc, 0x2_e952_e730_1a70,
        ]),
        y: FieldElement([
            0x8_b837_7286_2b9a, 0xb_f3ac_68e4_d022, 0x6_379c_b9e2_ad90, 0x0_3856_657f_900e,
            0x0_ba43_f935_8f7c, 0x9_e61d_5ec5_7c3a, 0x2_e03a_1daf_c6b3, 0x0_8086_00ad_421a,
        ]),
        k_xy: FieldElement([
            0x8_7ddc_3e78_caea, 0x4_15ba_8383_5d2a, 0x3_a902_b458_4565, 0xf_e18d_e318_01ba,
            0x7_39c9_caa0_7205, 0x1_8214_48bb_fcf3, 0x3_0417_7bd9_2039, 0x7_3637_6994_4222,
        ]),
    },
    AffineNiels {
        x: FieldElement([
            0xc_80c2_20e9_93c2, 0x0_f82a_bd07_22cc, 0x1_df9e_8c00_c4b9, 0xb_96c0_122c_b02c,
            0x3_3e13_2143_132a, 0xe_b748_9219_270d, 0x6_3ac1_c970_2bfe, 0x2_da5d_ecac_4913,
        ]),
        y: FieldElement([
            0x9_afa4_4c6d_1791, 0xb_c3e4_0197_7f11, 0xf_fe72_febf_0185, 0x0_978e_09c9_0b3a,
            0x9_35f1_2b25_5aa8, 0x0_e196_1a9b_5359, 0xe_3a3a_f560_cf41, 0x7_b32c_afa4_9ed8,
        ]),
        k_xy: FieldElement([
            0x6_e51a_f333_39ca, 0x5_bd19_2067_171d, 0x8_6684_0ef4_ff35, 0xb_5472_05bc_959b,
            0x6_7070_b2fc_c146, 0xf_c9da_d308_620b, 0x0_f2c1_7790_77e2, 0xd_a451_9147_32a4,
        ]),
    },
    AffineNiels {
        x: FieldElement([
            0x3_2295_ec8d_309a, 0xc_0de9_d1fb_1ad4, 0x8_6fd2_6e38_f7c2, 0xc_7c11_bf8d_d416,
            0xb_2e37_2cea_7c4d, 0xb_901f_5afc_94af, 0x8_da9d_6a48_6c8c, 0xa_d355_5c54_1110,
        ]),
        y: FieldElement([
            0x6_de31_0c67_4e2a, 0xd_c2ee_176c_5538, 0xf_6a4d_199d_5dd6, 0xf_8df9_28e6_1746,
            0x2_c76a_00df_db7b, 0x0_98d8_0028_0692, 0xa_bb44_3ab5_1be1, 0xa_93b8_f0af_a3bd,
        ]),
        k_xy: FieldElement([
            0x3_1e71_3947_e3c6, 0x8_1197_767e_b65e, 0xc_534f_417a_c7bf, 0x7_2d07_2d9c_defa,
            0xd_60c5_bb15_6f45, 0x5_53c8_0d39_361a, 0xa_6352_838d_a335, 0xb_2ad6_a69a_f41c,
        ]),
    },
    AffineNiels {
        x: FieldElement([
            0xd_f121_99fa_f07f, 0x9_0098_e0f3_172b, 0xc_0f1f_c6db_b18d, 0x5_b0d8_6c8e_34df,
            0x4_928a_5241_e0e3, 0xf_f88a_76e3_9eac, 0x9_30a5_9473_cc0a, 0xb_0945_def9_eaa2,
        ]),
        y: FieldElement([
            0xc_4734_4a5d_ff77, 0x8_7ded_d476_5462, 0x3_ec4d_4107_6fa5, 0x6_b59d_5f47_0b3f,
            0x9_e476_11b0_46b7, 0x4_5252_855c_db06, 0xf_6978_e671_17e0, 0xc_e3c9_ade8_baa8,
        ]),
        k_xy: FieldElement([
            0x6_51d4_602d_0b00, 0x1_5e9f_bd04_7f29, 0x4_747c_7b8f_6a49, 0x1_c29d_f713_93fc,
            0xf_c989_e70a_eb25, 0xd_18ba_c9fc_dab3, 0x4_dc97_3d19_639e, 0x6_07e6_eaf7_76aa,
        ]),
    },
    AffineNiels {
        x: FieldElement([
            0x6_7b51_1a60_9ff4, 0x7_d515_6f92_1146, 0x3_6cbc_f410_09a2, 0x6_5cef_35d6_e5cc,
            0x5_5fd1_e6f2_4077, 0xc_3792_6ee8_5f28, 0x7_0bb0_93bb_e00f, 0xc_4ed5_ec4b_7074,
        ]),
        y: FieldElement([
            0xd_6119_5bbb_4090, 0xe_6a47_9345_235b, 0xb_59a5_a814_279d, 0x1_e6d9_37be_4bca,
            0x2_9b94_6517_8109, 0x7_9819_8832_d405, 0xd_f499_3a24_9588, 0x9_8e45_3caa_e96f,
        ]),
        k_xy: FieldElement([
            0x4_87ae_cf5d_618b, 0xa_56e6_549c_1e75, 0x3_a6e2_f5d3_e922, 0xf_a877_dc28_f5ee,
            0xb_bf0c_f3b4_90c1, 0x8_4483_3db0_0840, 0xe_4c3b_5b37_b95a, 0x9_a299_d191_aca0,
        ]),
    },
    AffineNiels {
        x: FieldElement([
            0xa_7444_120b_1420, 0xf_1dfb_1229_88ca, 0xf_5b13_cccc_61fa, 0x9_0935_508f_e538,
            0x1_d7ca_2ff0_7817, 0xb_87bd_14f2_e626, 0x4_1c42_2c05_cc3e, 0xe_ff01_4709_7170,
        ]),
        y: FieldElement([
            0x2_5c52_6d7e_30ec, 0x5_73b5_65e8_d3a0, 0xa_cece_ad28_3a6a, 0x7_18df_88df_ee58,
            0x0_21a2_2ea3_6c3c, 0x6_5d94_34ff_2ca2, 0xe_d96b_4f21_40ea, 0x2_b4f4_b13f_f618,
        ]),
        k_xy: FieldElement([
            0x4_5851_97e6_8212, 0x2_211c_9804_b42c, 0xc_f7c0_6257_a554, 0xa_82fc_ac6c_2c17,
            0x3_4cac_94f7_0deb, 0xc_5934_0290_0338, 0x2_8cce_a183_7d12, 0xf_fc0b_94fc_a9a7,
        ]),
    },
    AffineNiels {
        x: FieldElement([
            0x7_b6e3_8273_bf6a, 0x5_e025_cdcb_f4da, 0xc_b656_5125_a5aa, 0xf_b4be_eba6_bfd7,
            0x4_c35e_7efb_2961, 0x6_2fa6_6882_3682, 0xa_95da_9f90_96ad, 0xc_7785_c14d_f8ef,
        ]),
        y: FieldElement([
            0x2_0078_7894_f979, 0xe_803f_246a_a508, 0x2_4108_9978_d50b, 0x6_30f9_3901_f44a,
            0xd_b836_4237_152e, 0x5_4791_70f4_19a6, 0xb_5e97_c20e_895a, 0x8_276c_70cf_cfa1,
        ]),
        k_xy: FieldElement([
            0x2_fc91_4b11_16a8, 0xa_d267_af4a_97a9, 0x3_0adc_efc3_6dae, 0x7_25f1_9461_8d38,
            0x9_dca9_6a58_8ea3, 0xd_0bb8_aee0_31f8, 0xf_1bbd_4800_a49a, 0x8_8ece_70a8_75a4,
        ]),
    },
    AffineNiels {
        x: FieldElement([
            0x5_6946_2014_2166, 0x1_c7c5_eff4_1e38, 0xf_f36b_dfdd_99d3, 0xb_1bd8_f981_3130,
            0xa_5924_0005_d664, 0xe_0985_9bb0_c663, 0x7_3830_64af_b71d, 0x6_f267_f57b_be55,
        ]),
        y: FieldElement([
            0x2_33c1_d6c4_1e6a, 0xf_c6aa_1b3f_5f63, 0x1_e504_6a8d_5658, 0x1_da82_3e6b_da24,
            0x3_bbce_04a0_bf51, 0xa_8fb7_4ab6_315c, 0x1_7c1f_2b02_58c3, 0x3_d9a0_2308_8833,
        ]),
        k_xy: FieldElement([
            0x6_de3b_5a8d_99f8, 0x7_52fd_c675_75d2, 0x7_78b9_dc9b_351d, 0x4_9b50_c06e_b9d7,
            0xb_2ed2_550e_6681, 0x0_fc41_4790_82f6, 0xb_7716_52ec_8c6c, 0x3_c434_fdb6_2cdb,
        ]),
    },
    AffineNiels {
        x: FieldElement([
            0xe_d55c_7b84_f762, 0x4_8aa8_f3e7_8f51, 0xb_f988_e62d_27d6, 0x7_9001_5dcf_a55d,
            0x8_a9be_0c98_5652, 0x0_37a9_6066_1b7c, 0x2_745d_b8cf_3a85, 0xc_555a_2cd1_8fe4,
        ]),
        y: FieldElement([
            0xd_6d5c_b101_3062, 0x6_6df9_38c9_47df, 0xe_0efb_518b_368e, 0xd_cb67_c499_a80e,
            0xc_176b_1c4a_0411, 0x5_4b4f_d2d5_e9cc, 0x7_5e95_be46_a493, 0x7_d125_7c16_48a2,
        ]),
        k_xy: FieldElement([
            0x4_1348_d81d_cb1c, 0x8_7ae4_c424_c459, 0xb_7726_c744_0654, 0x2_0596_f42c_d632,
            0x1_2a6f_8f67_bf8f, 0x3_e594_b456_b216, 0xc_7545_dcdb_98e4, 0xa_0a77_1358_9f5d,
        ]),
    },
    AffineNiels {
        x: FieldElement([
            0x2_edad_9d0d_c7b5, 0x4_1d1b_5d52_95a9, 0x4_3f23_3dd8_33c0, 0x5_9030_f77d_f4a7,
            0x0_f5bb_b9b9_071e, 0x4_5183_b7a8_34a4, 0xe_3213_a1a9_7808, 0x9_8457_ca4b_4ecf,
        ]),
        y: FieldElement([
            0x5_b846_96cf_21c6, 0x4_f38b_5ed0_39c1, 0x2_910c_edcd_035c, 0x0_6a0d_2119_28f5,
            0xe_d479_ddb9_64bf, 0x4_826f_f9c6_f5d1, 0x6_9b0f_b710_d2d7, 0x7_00a8_1317_0b32,
        ]),
        k_xy: FieldElement([
            0x2_414e_9709_a76d, 0xe_44d7_d77b_1e34, 0x3_6441_951e_961b, 0x6_214e_5209_1523,
            0x1_05be_ed64_cb1f, 0x8_3527_55b1_a38b, 0x0_899d_ace0_1742, 0x7_8956_1d1d_d438,
        ]),
    },
    AffineNiels {
        x: FieldElement([
            0xe_8e37_56a2_92ef, 0xe_ef3f_053b_fff8, 0xc_c13e_e3c6_e8d3, 0x8_807e_5c0d_5273,
            0xf_4e4d_e3bb_1572, 0xf_7a49_5eb5_4933, 0xe_a506_64e9_d545, 0xb_9320_49dd_9937,
        ]),
        y: FieldElement([
            0xb_5a60_5053_d7d2, 0xd_9ebd_64c5_f34a, 0x9_0036_1b98_024b, 0xa_b191_0000_00e6,
            0xc_217c_5b0f_0bb0, 0x4_6bb4_c379_efad, 0xb_c7f7_b45d_a7dc, 0x8_89df_a14e_6965,
        ]),
        k_xy: FieldElement([
            0x1_bb07_a999_1edb, 0xd_6544_b661_4d2b, 0x3_98cf_49fd_9f48, 0x2_9baa_b615_6bca,
            0x2_5701_1fae_1b61, 0x2_5849_b48c_f143, 0x0_8bfd_75d4_6130, 0x2_13eb_0e93_d392,
        ]),
    },
    AffineNiels {
        x: FieldElement([
            0xa_c334_1d79_52a0, 0x5_641f_bfde_b7a9, 0x0_885d_98c9_3836, 0xc_2d96_47ce_e77b,
            0x3_0f64_e62f_3251, 0x1_cf40_4053_4129, 0x4_98cb_708b_ec58, 0x3_a485_34fd_3be3,
        ]),
        y: FieldElement([
            0x6_02dd_f4dc_d2c1, 0x2_dace_3f9c_8321, 0xf_cce6_0947_4c00, 0x2_bb39_a7a3_8d92,
            0x4_b00c_f7ea_26df, 0xc_ba1e_585d_fc67, 0x3_4045_1400_a9b1, 0x1_edbf_ec5e_f46d,
        ]),
        k_xy: FieldElement([
            0x7_340b_e050_fec9, 0x9_1d5a_25c1_5bf4, 0xf_a156_0b06_7fd4, 0x3_64fd_0aee_84af,
            0x1_9cca_1ec3_6072, 0x1_64d6_b273_8246, 0x3_2005_3523_dae1, 0xe_9030_b61e_db50,
        ]),
    },
    AffineNiels {
        x: FieldElement([
            0xf_e1ed_b0a0_b421, 0xc_5113_279e_1b97, 0x2_2ceb_364f_8e80, 0xf_11e3_0546_7a3e,
            0x4_5721_bbfe_3e0d, 0xe_9d7d_1544_0c44, 0x9_bf22_e7cd_a2b1, 0xd_a0b6_ff27_f81c,
        ]),
        y: FieldElement([
            0x1_a061_3444_2ae4, 0x5_be85_3b22_4665, 0xa_5bf0_d35b_a3a2, 0x7_361f_1787_c8a4,
            0x2_a37e_56c0_921c, 0xd_bffa_e162_d368, 0xd_ef81_b5a0_ef06, 0x9_9030_0c90_ec03,
        ]),
        k_xy: FieldElement([
            0x6_f8c9_4426_f520, 0xb_7e73_bbc4_381b, 0x6_6f4e_62bf_a113, 0x7_3338_7141_c18e,
            0x9_0ff6_6352_1478, 0xd_df0b_d1ef_b63e, 0xc_7c08_9fd4_3696, 0x5_fbf7_3226_6ef8,
        ]),
    },
    AffineNiels {
        x: FieldElement([
            0x1_29d9_31b0_0a37, 0x2_87e6_42f3_1087, 0xa_9512_22c5_d7b8, 0x9_fb62_94f3_c303,
            0x6_5fb5_746c_4a90, 0xa_30ba_cf0a_fbb8, 0x7_5057_ad91_cfa2, 0x9_feb5_3604_1864,
        ]),
        y: FieldElement([
            0xf_c48d_6316_d7c1, 0x0_6e18_2246_0fd5, 0x4_010c_e4bc_9866, 0xe_17c2_67d4_54a9,
            0x4_c71b_c3b4_9bd9, 0xf_8a1a_a569_aa51, 0xd_27c7_a49e_8f0a, 0x5_d208_b7c8_3271,
        ]),
        k_xy: FieldElement([
            0x8_5a59_01b1_ea20, 0x1_0db2_8262_93c2, 0x3_f46f_a1e2_3543, 0xe_052f_e843_3378,
            0x4_628d_91d1_ff1b, 0x5_f17e_51b3_9fd1, 0x5_410c_ae77_84ed, 0x0_fb29_3a8d_ad1d,
        ]),
    },
    AffineNiels {
        x: FieldElement([
            0x4_33c7_f1b7_e9a3, 0x5_f885_8c15_eaa1, 0xd_8110_e72f_05f2, 0x4_9cf4_a6d9_25dc,
            0x6_31e1_a46e_1de6, 0xc_df81_434b_e8c6, 0x8_70c1_6845_e664, 0x6_4dd6_3196_347f,
        ]),
        y: FieldElement([
            0xd_feef_6d1c_1387, 0x3_9693_fc56_ce13, 0x0_24d0_8da0_d832, 0x8_1ae8_1c66_d62a,
            0x8_d96c_695c_37c8, 0x6_d06b_5021_a551, 0xd_4629_3a64_1613, 0x9_862c_63e9_f677,
        ]),
        k_xy: FieldElement([
            0x7_f083_76b0_4cbc, 0x5_9f84_4d6b_0837, 0x6_c66b_8105_58c9, 0x4_c769_1a05_1e56,
            0x1_ff29_5260_b651, 0x9_11fb_b8df_7b49, 0x7_fd47_c3bc_6802, 0x9_1ff4_1dc7_449f,
        ]),
    },
    AffineNiels {
        x: FieldElement([
            0x8_eb39_fb35_e395, 0x8_e150_f3b9_b7dd, 0xe_8799_f3d9_ab4b, 0x7_36eb_079d_6d31,
            0xe_47da_8d8a_9baf, 0x3_e993_1692_d0d0, 0xd_0cf7_bd5e_16c1, 0x2_734a_a77d_6fa8,
        ]),
        y: FieldElement([
            0xd_2e0e_8a07_56b5, 0xb_f51b_1dcd_3327, 0x4_cd69_3043_7372, 0xc_cd5e_1917_adcc,
            0x9_cf0e_5649_18fd, 0xb_2858_8861_476d, 0xf_b7e0_0de3_1a81, 0x5_5362_5b6a_4ca5,
        ]),
        k_xy: FieldElement([
            0x8_7b35_1127_d57c, 0x0_63ee_aec3_b9d7, 0x4_a4f8_9c51_3922, 0x2_3ea0_e73e_2da1,
            0x7_22ea_357a_5bf8, 0xd_29f6_84ce_5a5c, 0x3_98ab_d014_5608, 0x6_9d0a_e2c2_e7d2,
        ]),
    },
    AffineNiels {
        x: FieldElement([
            0x0_9fd4_b87c_a672, 0xb_9865_380c_0845, 0x9_f441_01c5_74a3, 0x6_d022_85b6_702a,
            0x6_70bd_ef32_d084, 0x1_4a7c_3a32_8e2a, 0x0_aba9_3e17_2897, 0x8_c0e4_e666_92f4,
        ]),
        y: FieldElement([
            0x5_ee60_8874_8f4f, 0xf_ed3b_eed0_42ca, 0x0_f555_1265_59e1, 0x1_c859_3a0e_f81b,
            0xa_fdd0_ae21_b986, 0x0_5ea9_3b10_c4db, 0xd_121a_a7f5_88ce, 0x8_c045_bd2a_6c6a,
        ]),
        k_xy: FieldElement([
            0xf_fec7_a7c7_d47f, 0x0_4926_16ad_17c8, 0xb_d27b_9e7e_425a, 0x6_efc6_1cc9_1c3c,
            0xc_253a_bedd_86fe, 0x5_3fba_f551_9f98, 0xd_7f82_a394_63af, 0x9_080f_3daa_ea0c,
        ]),
    },
];
