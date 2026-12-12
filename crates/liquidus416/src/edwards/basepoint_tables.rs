//! Precomputed Edwards generator multiples and the subgroup order chain.
//!
//! The generator coordinates and subgroup order come from
//! `spec/liquidus416_test_vectors.json`.

use super::{AffineNiels, AffinePoint, FieldElement};

pub(super) const GENERATOR: AffinePoint = AffinePoint {
    x: FieldElement::from_limbs([
        0xfea9_3a30_7e47_dec0,
        0x2769_9f80_6afe_c589,
        0x71b0_86e6_bc49_d243,
        0xc6a1_ed3e_99e6_d4fb,
        0xa3d4_1360_c22a_aa39,
        0x9b4f_6ff3_fc56_b6e6,
        0x0000_0000_323c_c317,
    ]),
    y: FieldElement::from_limbs([
        0xed14_653d_d009_e0e5,
        0xf3a6_05f1_6c09_b51c,
        0x4610_5814_380c_3d9d,
        0xa2e8_ba2e_8ba2_a928,
        0xba2e_8ba2_e8ba_2e8b,
        0x8ba2_e8ba_2e8b_a2e8,
        0x0000_0000_22e8_ba2e,
    ]),
};

pub(super) const GENERATOR_T: FieldElement = FieldElement::from_limbs([
    0x2b46_1442_f3aa_3a2b,
    0x9ac9_39b6_2d28_afcb,
    0x0b70_fc84_20f0_75f3,
    0xb9ca_4dbe_db02_ce0b,
    0xb496_3e66_7051_7400,
    0x0ab5_5b99_1446_f2bc,
    0x0000_0000_17a6_13fc,
]);

// Each tooth t of comb c is [2^(84*c + 14*t)]G. Entry [c][m] adds the
// sixth tooth and the first five teeth with signs given by the bits of m
// (one is positive). The multiples were computed on the Montgomery model,
// then mapped to Edwards with (u/v, (u-1)/(u+1)).
#[rustfmt::skip]
pub(super) static BASEPOINT_COMB: [[AffineNiels; 32]; 5] = [
    [
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x2c8e_2b51_8f58_6cb5, 0x8bbc_fdcd_ea2a_264e, 0x4d41_a581_d358_7b03, 0x4ca2_fcd5_62fd_ac96,
                0x114b_c402_906e_9c32, 0xf09c_a27f_8f66_072f, 0x0000_0000_2da5_3487,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0xf974_f9a6_17b0_07b4, 0xbedf_d8a8_7060_5941, 0xce10_1650_3cda_f784, 0xed1e_e950_48e9_3953,
                0x7714_9a00_fb10_f9b7, 0xbea5_f62a_7efc_8846, 0x0000_0000_1dfb_57ac,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x6c9a_d1f8_3d2c_4bbd, 0x5b54_f32e_c83b_42fc, 0xd246_7701_f2ac_858e, 0x612e_700a_d6a4_f723,
                0xc71e_d3ae_da09_f10c, 0xc969_7cbf_cabc_802d, 0x0000_0000_208c_3173,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0xe2a1_66b9_4144_7e02, 0xfa04_0e91_4b08_f011, 0xa35d_43f8_5cad_b2fd, 0x8402_ffca_d761_2d57,
                0xae61_315d_145d_73dd, 0x5cd7_4e02_7515_949c, 0x0000_0000_0927_c7fa,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0xad9a_5293_57c3_fe86, 0xaf1b_ee98_2bf4_c46d, 0xe6eb_7b90_c635_f265, 0x1cca_0c64_6e89_ac5c,
                0xbcc3_fde4_7b8c_a871, 0x3f6d_456c_bef5_b47c, 0x0000_0000_05ea_ea2c,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x4d10_2b6a_ba2b_c89b, 0xe2a3_45f2_c979_0b98, 0x9010_a56f_904d_49e1, 0x2f92_aff9_85ed_5190,
                0xcf2c_f695_218c_73f7, 0xd657_813a_54de_4e16, 0x0000_0000_27c2_f418,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x5f3a_7fd3_362a_363c, 0x5f6e_5cd0_f4d3_49d5, 0x29ed_3dcc_51fb_5a74, 0xd576_9ea5_9a4b_57e6,
                0x3c7b_f91b_ed29_9e8e, 0xd140_42d2_46e9_f338, 0x0000_0000_2388_2ad0,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x54ba_a80f_792c_be04, 0x8ace_22d7_0dbb_5008, 0xb7fb_33e5_6fa9_5617, 0xe443_2107_c4a3_c2f1,
                0xb68c_6683_7736_12a8, 0xb4ea_41ac_ee30_0526, 0x0000_0000_0764_37ca,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0xe210_034e_1fd6_e830, 0xd489_ebfa_6a69_b8b3, 0xc391_eb4f_c220_ba83, 0xb98d_88c4_f01f_3a04,
                0xb3a9_0fe3_a3d6_5781, 0xd7cc_ef2b_2ea7_59ec, 0x0000_0000_2447_8d8e,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x1a21_87a9_0d20_248a, 0xbd22_5de3_e4ed_13d9, 0x685b_2c82_424a_a612, 0x6308_4a60_3925_5511,
                0xad4e_a554_0ca3_7f56, 0x6a15_ebe8_fec7_28c4, 0x0000_0000_216b_fb2b,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x8e8b_414d_be53_f8dc, 0xac44_901e_7e1b_ffde, 0x74a0_0873_3b77_552e, 0x162f_0918_d634_7e62,
                0xd631_0c83_61d9_6737, 0x46e1_d3c6_f313_0d69, 0x0000_0000_08d1_87fa,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x806e_06a4_dabc_5abf, 0x3237_ba19_67ec_8230, 0x6da8_a336_03cb_014b, 0xc119_3d08_a58d_acba,
                0x736f_1e9d_ce2e_9067, 0xc682_5af8_2f23_7ed6, 0x0000_0000_3f98_c4b5,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x7053_bba8_982c_66e2, 0x9efa_f6fa_10b8_eba3, 0xc5bf_efa4_9aef_7042, 0xe8c1_081f_8eb5_2da0,
                0x82f1_449e_d3b3_80be, 0x26fe_b722_f659_131b, 0x0000_0000_30ea_82b4,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0xd0b1_ea4d_c10d_4525, 0xf99d_b9e0_59a9_b9b3, 0x8e26_85c4_ace5_5300, 0x1a77_22fe_67cd_062c,
                0xa4df_df22_9fb4_d48c, 0x9a30_1269_ae0f_a1fa, 0x0000_0000_1594_45e6,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x2f22_81cc_20a6_eb0c, 0x8336_3fce_a755_342f, 0x1c14_97db_f8e2_9325, 0x1584_bb48_7d1d_399d,
                0x609c_4c38_66e7_447d, 0x0ae6_de3e_7b4c_31d4, 0x0000_0000_31bf_dc70,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x1d19_2ef7_72d4_ca8c, 0xf0fd_6c73_58f0_becf, 0x5c61_0009_4436_b47d, 0x56fb_5900_b7ff_d5d7,
                0xcedf_1756_f3af_6490, 0xfe97_cfb3_7d79_9d8b, 0x0000_0000_1464_5f44,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x356a_5e84_29b8_519f, 0x616b_f34e_f1de_0bd0, 0xc6bd_00f7_9e61_d033, 0x51e5_ef05_1382_012c,
                0xbb59_59ec_ccda_c9c4, 0x6e8a_fba5_ad94_3d17, 0x0000_0000_3ee0_8c3b,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x024a_3364_fa14_ba45, 0x5552_30c9_5a29_8421, 0xc1dd_37f1_1b2b_24ff, 0xdd19_9094_c8b1_cab6,
                0x0d78_b48b_4deb_8ccc, 0xc484_d856_51e8_02c2, 0x0000_0000_2924_e012,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0xe754_d6e3_c22c_443c, 0x42ea_293a_0547_b3c6, 0x6f37_8506_ade6_6638, 0x29e4_c450_d735_a41d,
                0x4e69_ac04_8890_042c, 0xf5ad_c466_8366_217c, 0x0000_0000_2e58_db2e,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x1b1e_cedf_991f_66a8, 0x6e71_c35d_af06_a7ea, 0xecab_81e7_b4f6_0daa, 0x197a_87e7_1786_d51e,
                0xffd9_eddb_fe22_a30e, 0x2492_7c4c_73a3_5444, 0x0000_0000_240c_c080,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x449a_bdc8_4927_cb80, 0x2833_7503_28e5_21f7, 0x4c06_f80c_317c_ad1e, 0x7601_ac62_a35e_4d80,
                0x6a8d_d396_94df_be46, 0x88df_7e53_6cc3_2d4d, 0x0000_0000_0681_24f4,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0xbb4b_fe97_9554_148d, 0x3804_ab5c_5981_6292, 0x0e65_83e6_648e_1c7c, 0x796b_8eaa_62c4_7787,
                0x609d_fd7c_1d81_de74, 0xf218_6a15_9261_5b94, 0x0000_0000_33fd_40bd,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x800a_b6a4_ce57_d192, 0xfd49_4a3e_a3b6_f816, 0x067f_54a8_bc64_b2d1, 0x2336_cfcc_3a4c_3137,
                0x29f4_89b6_39b5_02db, 0x6f37_c25c_36cd_2383, 0x0000_0000_1c36_aa9d,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0xb4fd_1f0b_3753_a1a3, 0x0e64_f41e_b41a_0546, 0xec11_765b_56d6_2820, 0xedbc_620e_3afb_2672,
                0x590c_fbeb_570f_921c, 0x6406_06d3_cd15_0a61, 0x0000_0000_1bba_7cac,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x54cf_715f_dc47_4181, 0x8957_f873_1175_50ca, 0xd420_4f96_06b8_00bc, 0x99cf_c877_1aba_25c6,
                0xfa2e_15d7_87f9_b5d4, 0x97ec_c153_8344_d045, 0x0000_0000_3b49_62a5,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x94cb_d87b_8b3f_b584, 0xd738_37b1_ab56_39f4, 0xbbfa_0f0e_faff_1058, 0x2359_f865_9611_1a87,
                0x9c32_3483_4c19_241c, 0xdb2a_7d74_c902_5546, 0x0000_0000_1a3d_860f,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x02e1_4397_ee5b_2b02, 0xed99_7456_4288_512a, 0x2110_f812_c663_a93a, 0x0b76_27e7_6a16_b32d,
                0x1baf_be34_3a45_ce42, 0xf809_4343_ea61_573a, 0x0000_0000_093b_62c7,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x11fe_2e07_5863_9dc8, 0x6b8b_8812_99ca_8b44, 0x8d23_d7d6_c5d4_d81d, 0x4715_083e_b990_ae08,
                0x1f81_3674_b910_2c44, 0x7cc7_cf1d_e644_9399, 0x0000_0000_3268_060f,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x7315_63cc_04a0_bc1b, 0xcb3a_5444_93bd_b490, 0xc714_b47e_db66_f797, 0xac82_387b_f1ba_12db,
                0xd9fa_d18b_0c27_5d01, 0xe611_43c0_061b_7549, 0x0000_0000_2e9a_0689,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x54d2_ac1d_a638_db19, 0xf693_aca2_7857_fdc8, 0x41c8_3984_78b9_1bf4, 0x0433_fce7_caf9_604c,
                0xa325_35d5_7d99_8ee1, 0x9f18_879c_8267_ea9c, 0x0000_0000_207e_aa76,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0xf64e_f88c_c616_6155, 0xf549_4891_16ca_425e, 0xd558_8e21_2097_d627, 0x65c7_8ab8_ed16_64db,
                0xc9e5_730b_51ee_8de1, 0x3c64_f13b_b910_7820, 0x0000_0000_1c93_2769,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0xf3a3_a4e7_7157_567b, 0xd4f5_4c42_be96_2bd2, 0xd67e_8698_81f8_fa66, 0x9c3d_ae2c_e3c1_fc26,
                0x2c10_b8e2_f555_50f4, 0xd0bf_cdd9_88b4_30b8, 0x0000_0000_0036_b7b8,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x56eb_ca41_99b0_623b, 0x6496_6a01_5d78_fb6f, 0x1767_90cf_08e0_a8cf, 0xa7fb_a45c_8448_8680,
                0xdfe7_7fdd_81aa_30c7, 0xdeb3_2252_ea2b_a63f, 0x0000_0000_00e4_a4e6,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0xdc29_25a3_60f2_edf9, 0x6ba7_f8d9_8c39_9dd7, 0xfff6_6e80_fa52_27a7, 0xce55_d733_3630_5ee3,
                0xcda3_0a50_7be2_b3f1, 0xb2a5_b882_a926_ea78, 0x0000_0000_0e00_7b61,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x0987_207b_da82_019a, 0xfedb_ca3d_4bd1_4df4, 0xcb94_c441_2586_1b98, 0xa66b_9254_279e_5576,
                0x0605_b47a_8f4c_14a9, 0xe688_03c7_37be_9023, 0x0000_0000_1403_2a49,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x8e78_eb0a_9808_bca9, 0x3b89_ef23_72f7_c810, 0xc7ca_dc3b_6e58_64a7, 0x420e_bf58_021f_0134,
                0x70d0_a990_1557_b967, 0x26c4_69f7_fa30_a2a3, 0x0000_0000_2e37_be05,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0xd808_f708_e950_8a8c, 0x9946_f10f_758a_68ef, 0xd58f_7169_35ca_0066, 0xdfbd_d738_af28_6b12,
                0x724b_ef25_e7ff_7115, 0x41cf_13dd_a763_a450, 0x0000_0000_0529_48ec,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0xe95d_fdc6_3197_0d26, 0xf9f9_4239_1a68_58ce, 0xe66b_5521_bdcc_9292, 0xcd73_067c_e8c9_df48,
                0x8fca_c9bf_e790_952c, 0x1cae_3f1c_e659_5ca2, 0x0000_0000_2751_d2bc,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x59a9_452d_9dbe_7bbb, 0xb625_833c_9f5f_260d, 0x8e07_42d1_1c49_44af, 0xa955_e7e6_c1ea_bd48,
                0x5cee_316b_9b3c_fa8e, 0xfe8b_85d3_4d7f_8dfd, 0x0000_0000_0b07_336b,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0xcdd6_6dc6_c89a_e291, 0xc2f3_34bc_49bf_e465, 0x254e_7653_f809_12e7, 0x26ef_ba85_a75c_edbf,
                0x0cc4_787b_f069_cbe3, 0xffff_174f_6105_945f, 0x0000_0000_1347_6f31,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x4eac_17f6_df50_0db6, 0xfe17_87eb_2e43_8459, 0x68e2_ed42_bca8_000a, 0x4c28_5a73_58e1_d83a,
                0xe5cf_bbe0_3d0b_60cc, 0x3353_32ce_36cb_79b7, 0x0000_0000_15f2_4bf2,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0xbb9e_a5ff_efea_a395, 0x4f6c_aea7_92e7_cd64, 0xef7c_8c0a_fd4d_2d95, 0x41aa_50bd_a2fa_8066,
                0xc273_0b7a_aa0f_3d98, 0xfc67_3ec7_c20a_5c3a, 0x0000_0000_2cde_4aa9,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x0d92_048c_c072_ceb7, 0x840e_3a50_91e3_ed7f, 0xc852_46aa_9fdd_7358, 0xa2e1_464b_6d29_2691,
                0x6654_e85c_5b0c_fc33, 0xb85d_b2a0_72c8_b31a, 0x0000_0000_3321_6eb8,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0xd06c_0288_0f5d_ce64, 0x6b2a_9c83_5ce1_14ef, 0xff7d_0d57_e048_540f, 0x6f7f_0c6e_5ba6_90ba,
                0x4ee9_9444_749a_3792, 0x5627_6506_2e6e_3e98, 0x0000_0000_252d_cfeb,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x7117_3dbc_7bde_30b4, 0xdd87_970f_a682_58cc, 0xbb5d_a83a_70a9_f977, 0xdcba_4fd7_2777_c2c3,
                0x64e1_b312_cf28_dfd1, 0xe96f_1079_6c97_b89b, 0x0000_0000_21b6_4fcf,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x9aed_7ca7_7bca_e721, 0x0a27_41a2_3e32_02fc, 0x4066_9760_53e6_aeb1, 0x30e5_09c9_1305_c5eb,
                0xdc1d_9dac_4200_9a3f, 0x46b3_c188_9f25_2830, 0x0000_0000_257b_3baa,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x2b7a_04f3_f606_c707, 0xc55c_776b_bd12_1872, 0xb263_ec90_abce_7a6e, 0x8f73_df6e_84ee_1ba3,
                0xdf57_1fd6_46a1_4dc7, 0x139a_27bf_774a_6e55, 0x0000_0000_1afc_c5e3,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x6159_a98e_d6f2_35fb, 0xef5b_3bba_3486_f80b, 0x79ca_9aac_7119_b8aa, 0x0fe5_b0f9_f666_35d6,
                0x1567_67c2_a43d_5263, 0xb9f3_5fb6_130d_40ba, 0x0000_0000_1c34_641c,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x4d82_0f2f_990d_62d3, 0x7cc7_f4e1_85ca_21e6, 0xf34b_e675_843d_24d8, 0xc990_84c1_1d2b_b4c5,
                0xed88_9147_b644_dd64, 0x5c8f_58d1_79fe_8ef8, 0x0000_0000_36d9_1299,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x55c4_659e_7f7e_06c2, 0xa1d7_7487_a6a6_1f22, 0x5fca_dae2_832e_8c16, 0x6ff8_c1bd_2b2a_8cbc,
                0x1d52_9fec_f3b1_0a56, 0x206e_e467_b35d_0ae0, 0x0000_0000_16a5_3405,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0xb013_36ec_bbd2_cc94, 0xfcad_e10c_8dcb_508b, 0x5601_5afa_c2b7_957e, 0xaee0_5e73_7074_846e,
                0x064f_8878_51f3_202c, 0x89aa_1e52_73d5_14a2, 0x0000_0000_1205_f563,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0xf136_b81d_9106_f0f7, 0x05c5_9810_2cad_9c58, 0xb0a0_19f0_1326_2f91, 0x94ae_7817_1f7e_20b2,
                0xebb7_9e09_af7c_e696, 0x911a_d8e4_7987_5b6f, 0x0000_0000_0827_3161,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x4061_3d70_4899_9f2f, 0x490b_e066_afd5_5503, 0xfaae_557b_c285_8ed5, 0xb7b4_1cad_8bd1_e744,
                0xf5de_7356_89af_cc65, 0x4e69_5294_9cfb_b8b4, 0x0000_0000_2fb0_5d4c,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x0421_62a1_3bef_fc24, 0x8056_7010_808f_9736, 0x4fb3_a1af_f608_215a, 0xae5a_6511_ad87_c538,
                0xb4de_d3e1_1aa0_353e, 0xd0ef_34c2_a9cb_be00, 0x0000_0000_0763_d81e,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x1cfd_c631_6747_f40b, 0x5803_bcac_a60a_73cc, 0x3174_ba3a_3c04_450b, 0xdcc5_084a_8c9c_f3b1,
                0x31ad_fcb3_87c3_615a, 0x1d6e_e18b_4528_4c53, 0x0000_0000_334e_4049,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x0821_4192_0401_b799, 0x06ab_7706_4ff3_0ef2, 0x5d30_84ce_0a20_42de, 0xf335_54ab_33d2_c280,
                0x2d8e_0eb7_4ae0_2578, 0x4bdb_1e14_555d_fe0f, 0x0000_0000_31b3_c30d,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x0fe0_a1a6_efe1_5e18, 0x21b4_a494_42d9_fc99, 0x4692_c84d_5b62_7b48, 0x1573_b95f_6e9a_7d4e,
                0xf34f_92b0_fc37_ac2c, 0x1272_6038_b075_36d2, 0x0000_0000_2645_5fd2,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0xceb0_db4f_2088_c0f9, 0x3af4_ac79_6110_1337, 0x5e17_d4a4_3f82_c3db, 0xe5da_573e_d6fe_89ad,
                0x24ea_2f42_b32a_eaf8, 0x18d1_c5f2_3c83_2bba, 0x0000_0000_35d4_558d,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0xcf5e_5237_fff5_91ce, 0x85c1_2a96_2877_d010, 0x0999_5413_f97c_1cc1, 0xaa66_0f9e_d21a_1bd0,
                0xeaed_c131_e9a0_ca07, 0x8038_c016_6f34_6807, 0x0000_0000_16c6_779a,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0xbfe2_7445_9a0a_bd38, 0x3ec9_2be4_f7c4_3fe8, 0x496a_89a5_bb7b_87ca, 0x5229_082b_2b8c_60df,
                0x8b94_a1c0_687f_6c37, 0xb565_0589_3dd7_4e77, 0x0000_0000_1e55_8643,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x7859_6804_c4da_029b, 0x9efa_354e_35f4_e186, 0x8153_16a1_f9ce_080e, 0x21fe_fc72_4163_68d0,
                0xf5ab_e879_1352_5854, 0x95a4_533b_a8c4_5650, 0x0000_0000_375a_5c99,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x24cd_c739_a8e2_9c3f, 0xbd4f_f63c_74fc_481b, 0x63d1_52f1_02cd_6f4d, 0x55b3_af29_630a_b45f,
                0xbeba_2f0a_ca83_dcba, 0xe669_6eac_ac0d_f98f, 0x0000_0000_02da_7f4e,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x6c1a_3299_f11d_a83f, 0x80ca_39e4_ea4b_f203, 0xc9eb_e287_b9c3_9a41, 0x22b0_e1f7_3cb9_4c87,
                0xc175_8481_3b80_81bd, 0x55e2_9c71_7388_aaf6, 0x0000_0000_17dd_1a17,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x5753_47d0_537a_01bb, 0x9891_3df3_530a_a8f0, 0xa59c_b6f3_f2ba_1811, 0xdd58_d66d_972c_95e6,
                0xed94_ee7a_cb87_64d3, 0xbf76_7d8d_8eb5_b18b, 0x0000_0000_0d58_2610,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x03e0_0816_d380_5407, 0x4869_945a_9907_8989, 0x595e_0e15_ac7e_917b, 0xd1d3_2971_23e4_9aab,
                0xa2eb_3d2b_d9ee_72ed, 0x8743_0dbf_e67a_6b57, 0x0000_0000_1bba_b624,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0xcec0_6e15_64fd_5a29, 0xc130_e3a3_3b4f_af0a, 0xf2dc_be5e_8ab1_a012, 0x4232_3597_75dd_181c,
                0xb5b2_f2c7_b5c9_089c, 0x1e9c_282d_829f_31bf, 0x0000_0000_2f44_304a,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x95cf_5488_b5dc_7481, 0x1b08_7f29_b7ef_cea0, 0x713c_31b3_1811_c643, 0x4449_33b1_3462_7b49,
                0x7987_8c8c_401e_68a7, 0x9fac_00da_5d8e_ad93, 0x0000_0000_0dbd_4210,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0xf4d0_97ea_b6c6_6a9a, 0x4790_8a26_2995_f08f, 0x57ee_acbc_77c7_8b14, 0xfb0e_8cb2_0b48_10ec,
                0x409c_5c13_3647_f4c8, 0x33fa_a9dc_332d_2e51, 0x0000_0000_2177_0c41,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x8868_232d_c37b_bc58, 0x3fe0_a094_6c62_6ddc, 0x894f_bc3e_1e02_1bd3, 0x542a_7e99_a333_d688,
                0x1ba7_381b_c3e4_a0bd, 0x617a_6321_d70b_f39f, 0x0000_0000_3c98_78a5,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0xd186_de2e_453a_d4cb, 0x5bdd_b8d6_fdf1_747a, 0x7219_faea_5d30_a76b, 0x93dc_1741_7384_70bf,
                0x8b96_3b65_8545_9906, 0x2901_83d1_36f1_9acb, 0x0000_0000_12e2_6826,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0xcbbc_1378_4e36_586c, 0x4f83_d0c1_f48f_11f0, 0x41f6_d28a_3d3d_2c52, 0x0c5f_0a42_ee37_2546,
                0xd5e2_1c4f_a08c_1a1c, 0x7ecd_5b7b_0e9e_08f9, 0x0000_0000_1a53_a115,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x51b9_880b_a5d0_70f8, 0x739c_b5a0_4477_5a2c, 0x0bc6_05b5_f58e_17be, 0x48c0_3cce_4475_b4a2,
                0x1a08_7956_2581_0d54, 0x3d89_7667_d288_992b, 0x0000_0000_042c_5a53,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x044e_f2f8_6e6d_c592, 0x6f5f_854a_f497_1926, 0x4d6b_9f4c_669b_da24, 0xefd0_fdda_1e3a_ed39,
                0x5cf4_3e65_e9d0_0445, 0xf6b9_d1d8_6f02_586b, 0x0000_0000_39ef_d2fd,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x0680_34e5_c1d6_421a, 0x7c3f_8d13_77b3_cc41, 0x8ec7_9f6b_909e_31a7, 0x0ee4_8f5e_a5f0_a2d2,
                0x07c7_406a_0902_4da6, 0x6e8a_0ca7_5f20_bac0, 0x0000_0000_3aad_0c18,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0xcded_7698_1015_c076, 0x9ee2_f539_7dd3_3379, 0x222e_e5d7_ed46_00ac, 0xa288_c155_bbc0_afd9,
                0xc605_f005_3896_0ace, 0x73e8_12ea_a6e1_4294, 0x0000_0000_0e6c_e3eb,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x76e3_387a_7afc_4925, 0x485e_9547_1c7d_5fc3, 0x0f49_5f41_d2cc_3bf9, 0x69b8_94ab_f8ae_9702,
                0x81c2_0dcc_e930_3b3a, 0x2c8a_d864_e4c0_32f9, 0x0000_0000_38c6_5454,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0xc965_aeb7_109e_fef1, 0x90a1_9757_7acc_6a9d, 0xeca8_3889_fb63_240f, 0x3953_2bd7_5cde_4696,
                0xca26_40ac_64fb_5212, 0x4c30_5f14_0062_76c0, 0x0000_0000_0a0b_230c,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x943f_95cb_4f85_3661, 0xd9b3_0cb3_5ff7_f231, 0x3beb_30ed_1205_86c3, 0xf638_b507_4023_f6b0,
                0xcdbd_a45e_bba4_5e51, 0xf90a_1f59_0bfb_74ce, 0x0000_0000_0270_e264,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x3837_bfac_3b15_e10a, 0x4f23_3076_ccd2_2266, 0xab95_6183_3157_45aa, 0xeb07_91ab_53d1_45f4,
                0x2223_524f_028a_57e7, 0x5241_76d6_ffff_14f3, 0x0000_0000_3a2c_0817,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x88cb_5fa9_7124_fea7, 0xc2a0_01f7_c5c5_4558, 0x1339_e692_5dc4_82d4, 0x44e3_e96d_96ed_bda6,
                0x3aab_bc1b_81af_2670, 0x2772_004b_3f22_c501, 0x0000_0000_29a0_8315,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0xcd61_68d8_6d1a_e088, 0xd6db_19cf_4e82_cc98, 0xec5c_7d9e_f13b_a18c, 0x9990_8641_6049_65c4,
                0xfab4_26dd_7cb5_596c, 0x7826_61d1_bd02_6e84, 0x0000_0000_1b6f_edcf,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0xb231_ca74_c947_d660, 0x6b6d_64a4_df2b_4ae0, 0xfbfb_811c_af60_3bc3, 0xa358_cec8_a320_02ac,
                0xd2a5_5b35_c354_4820, 0xe070_b210_7788_b9d0, 0x0000_0000_39d0_59ce,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0xa4aa_1a0d_7ea8_b57c, 0x5e94_5e42_d2a1_a392, 0x097c_989a_bf7b_3abb, 0x619b_8fb8_378f_643c,
                0x2db4_5327_999a_4cf2, 0x01d7_33f0_d7d2_f096, 0x0000_0000_14e8_40a0,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0xff63_be51_084b_d566, 0x06f5_b747_8e60_ab0c, 0x5996_1d93_ef83_330d, 0xc8e8_28a6_0a26_004e,
                0xdad3_b3e8_5bac_a80f, 0xdb71_27bd_9427_4fde, 0x0000_0000_0d50_e389,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0xac30_78cf_5e7c_3eae, 0x821c_f303_3d81_d9f7, 0x4e49_9515_5946_e6d4, 0xae00_7069_75f3_7816,
                0x844b_c59c_1264_c25c, 0xbb8a_142b_0260_ad5e, 0x0000_0000_19dd_3f63,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0xe516_c95b_8503_6bc1, 0x6d70_7dfb_af26_ba7e, 0xf4e6_b293_fbe9_53aa, 0x2ab6_2eb3_53f9_258c,
                0x3979_cd11_1005_caed, 0x8dbf_aec3_5a8f_9fd0, 0x0000_0000_3161_ad0e,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x936b_707c_9387_8c75, 0xf640_53d0_08b8_0162, 0xbb30_74aa_d20c_ab25, 0xe038_5e4e_8e65_592f,
                0x0704_49cf_8f5c_5e2e, 0x5d17_9714_6ea3_6dce, 0x0000_0000_16f2_2b27,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x0451_3a62_6bcc_2fda, 0x0cf6_0c74_8a8d_c857, 0x2ef2_a3fb_3e58_fda4, 0x780c_3578_e948_f654,
                0x41ef_79c8_9193_04b3, 0xeb1c_bef5_317d_8910, 0x0000_0000_0205_9f04,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x3666_1ef0_2f2e_ae7f, 0x9046_6935_1eb2_1921, 0x0e2f_b484_cfd9_4d58, 0xcef2_40ec_78ba_ccc2,
                0xb463_c7bf_4e01_381f, 0x6109_2bf3_e49d_1e26, 0x0000_0000_14e8_574d,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x35bd_3b13_ac73_d962, 0x3370_ed85_5c68_9523, 0xf268_c9bc_2f57_1cf1, 0xd74c_5907_2e90_8705,
                0xe55d_2eb5_ebbd_2f1e, 0x8ec6_28e7_a173_e3a5, 0x0000_0000_072b_8c8f,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x83aa_8ffb_49f5_c7aa, 0xec4b_b2b7_7119_736e, 0x8263_9bed_21b7_3312, 0x1b03_a42b_6f2f_1dd9,
                0xf958_a64b_04bd_0a34, 0xa83e_a3fc_c42a_b6bc, 0x0000_0000_32cc_ff01,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0xbe4a_cf64_e00b_a8aa, 0x3686_f60d_af6a_1214, 0xb632_1a0f_b2f1_bfc2, 0xed2b_40e2_ede3_80e9,
                0xf02f_f9d1_1cdd_44c8, 0x2baa_61af_a4c0_9543, 0x0000_0000_0afc_294f,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x0bec_ecce_194c_6223, 0x5549_9ba0_404b_4063, 0xe63b_a3bf_b499_9b91, 0xc920_49af_de11_e08e,
                0x7e65_190e_54bf_37c4, 0x9e7f_1294_ebfe_1e62, 0x0000_0000_3929_7c47,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0xf57b_388e_435d_e79e, 0xe376_e83e_53ac_3fa4, 0x2eb4_848a_24c8_bd06, 0x3b99_45b7_c99e_ff95,
                0x95d1_41bc_ef10_2b78, 0xc19a_61dd_8921_73ec, 0x0000_0000_0d64_7066,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x9593_6856_ddbd_4b96, 0x556c_8d25_dbb9_8394, 0x482b_53ed_1b33_4b9b, 0xf95f_32d9_e0cd_a684,
                0xb201_1b85_788d_d3f5, 0x4bd3_006c_71e6_f50c, 0x0000_0000_3023_b7d8,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x1158_9d9d_1c8f_12d9, 0x6480_970e_62c5_24ab, 0xa942_9b86_8acd_54e2, 0x8155_64c7_7e89_2df3,
                0x1f84_d73b_460c_d52b, 0xadb6_f3f9_e269_170d, 0x0000_0000_110f_ff26,
            ]),
        },
    ],
    [
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x6707_5063_fc6e_0b62, 0x4f33_bfdd_feab_2726, 0x629d_8383_76df_c19a, 0xeaf5_0601_f6fc_cfde,
                0x0873_8b27_d905_8442, 0x7688_9ecd_de7a_f7d2, 0x0000_0000_12f5_b68f,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0xee12_51c1_5724_63da, 0xda30_9e5a_8cee_89c8, 0xf0ed_dea3_10fe_12f8, 0x5236_2631_2294_362e,
                0xba7e_51f0_f3cb_eeb3, 0x5a04_16d9_c05a_1075, 0x0000_0000_304e_08ca,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x5487_2207_bf03_f862, 0x1ede_bc1a_f501_be8c, 0x67b3_e400_d8dc_4240, 0x9a40_8533_c1b3_6400,
                0x3b91_c683_33d5_7912, 0xf53f_7e0a_66af_5099, 0x0000_0000_063d_7b6b,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x0f17_81c6_5ed2_0fe6, 0x48bb_f95a_8d85_c548, 0xec20_3b1b_a79c_7abb, 0x6bad_83ec_7f86_5985,
                0xfc90_7877_c77d_3cc0, 0xec7f_101e_31cd_5863, 0x0000_0000_2f35_2e23,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x2fce_1edf_19ca_a1de, 0x9c44_7388_3f5a_d63f, 0x09b4_c8d8_818b_2540, 0x8f10_9866_6861_d055,
                0xfc76_57d3_84e6_2413, 0x8d8b_c658_c270_af3b, 0x0000_0000_113a_d981,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x7090_410a_fcc2_9df6, 0x904a_8f0c_5b38_46a5, 0xe470_6e6d_a5bd_99e7, 0xc6a7_0319_f990_d5cc,
                0x7179_1e6a_62fc_7651, 0xdadc_16f1_fd31_7127, 0x0000_0000_234c_50a7,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x3479_9cd4_401a_085d, 0xc894_11e0_17d9_19da, 0xb741_df44_9fb6_d96b, 0xb4f6_a036_2322_443e,
                0x27d8_131b_a2ce_d7d6, 0x8b3e_5df2_0562_a26b, 0x0000_0000_3827_7daf,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x191c_2821_eb5d_66cf, 0xc91d_adff_58d5_12ea, 0xeac1_eaf5_f765_c9bf, 0x649c_6d79_90c2_9b53,
                0x5fb7_6f55_e885_e127, 0xe4a9_35b4_14ec_7fd0, 0x0000_0000_39e9_91aa,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0xf558_6786_5358_ea4f, 0x8451_6381_2aff_7642, 0x0f20_de0e_4519_9541, 0x90ac_c547_2a49_2e3a,
                0x945a_ceb4_d853_ac94, 0xcb0d_f431_5b88_2d65, 0x0000_0000_1e46_7db0,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0xf29f_7d6a_32bb_2549, 0xf7a3_a2a2_a5e8_66dd, 0xbc7c_f0c0_5c49_9ad3, 0xf73d_a9c8_8553_edfb,
                0x6253_c975_4a63_49e9, 0xccdd_7042_ff6d_494b, 0x0000_0000_23a0_c712,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x4ebc_b4c7_6975_2fda, 0x9c52_d667_c203_1e0e, 0xc2ad_7888_f3ef_1198, 0xbbb8_115b_f86c_b821,
                0xf5d5_3981_43fd_9b85, 0x7e3a_8a5f_50a9_5c4f, 0x0000_0000_1a39_4d7e,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0xb21a_c709_fd3d_d06a, 0x6fd8_190f_1778_12ab, 0xd942_d818_0793_80fd, 0x6b68_9d0c_4b65_ef62,
                0x77c6_b4ff_46ae_edab, 0xba1e_3a95_2643_6971, 0x0000_0000_089f_7891,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x54f8_1289_ae9e_a6dc, 0x465c_8d99_882a_db40, 0x1f83_bef9_f4c1_03bf, 0x4df9_311b_ad28_a230,
                0xfc10_9b41_4ea5_c6a8, 0x393c_47bb_efd9_22f3, 0x0000_0000_3931_0152,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x50e8_b95c_6200_46a3, 0x56a0_5ae9_1941_36e9, 0x295d_c264_ec1a_1fcd, 0xbcd2_4db9_555c_6886,
                0x4b53_6761_3f60_6286, 0xc416_c8e7_576a_7ef0, 0x0000_0000_1b00_46cd,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x52f0_cad7_a703_a79d, 0x181e_185d_2c03_9446, 0x9104_f76b_c8a9_a206, 0xe42c_286a_d8d9_d475,
                0x08d7_ab91_ba36_6706, 0xbf38_0e08_8bce_0810, 0x0000_0000_160a_803d,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x42e5_5aea_a5e8_b162, 0xac74_a6d7_942a_0de0, 0x1639_71aa_e0c0_9cc0, 0xb2ad_70eb_65ca_f8ce,
                0x8071_641e_fc7c_5938, 0xe971_edd2_7734_5e93, 0x0000_0000_21bf_09b1,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0xf62a_74ac_090a_3609, 0x4cf4_a82a_5364_8884, 0x7129_ebef_5834_ab8d, 0x580b_730e_3fef_8a5f,
                0xe2cf_a583_c809_87a7, 0xabe6_edb0_8afb_bc33, 0x0000_0000_1999_48fc,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x29fc_54c9_6f2c_3031, 0x71a6_4379_e377_ef56, 0x67c7_9bc7_b0f7_fc6d, 0x63d5_bdcd_0b39_f974,
                0x0ee3_0506_dc38_9040, 0x78fb_2e7e_e3b4_f8c0, 0x0000_0000_2cc4_0efb,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x576b_32c5_3d68_509f, 0xa346_2851_1d35_633b, 0x5007_7201_55c3_c9d1, 0x0e84_7f08_907d_f7dd,
                0x4920_0eb8_d907_7af7, 0xd243_0ec7_25c7_4c27, 0x0000_0000_3d28_13b8,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x25fa_b8cc_9287_cbb6, 0xd258_5d0b_f062_bab6, 0x184b_aaa5_7604_c924, 0x6252_ade6_f3f2_7e66,
                0xf79a_c54a_9ec4_a450, 0x5924_5c02_50b9_6104, 0x0000_0000_297f_91c7,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0xf42f_1cab_e9b9_9ca2, 0x4532_c0ec_bfba_7c5d, 0x9739_b766_72bb_5b3d, 0xaada_6e06_b7a7_aaa1,
                0xc609_f7e7_a9f0_8d6c, 0x5960_115f_483f_bd27, 0x0000_0000_12c5_9ea4,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0xcde3_93f9_cb86_199b, 0x96ea_a90b_01a5_e1e1, 0xca11_b828_722b_3063, 0x6a2a_62de_b070_5bb7,
                0x7a99_8690_ef08_876a, 0x2a86_91bd_99ca_63dc, 0x0000_0000_1ea0_e9e1,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x7b73_fb3f_1af7_2c26, 0xd697_769c_668d_7306, 0x4b71_e162_154d_dcfa, 0x7cc9_162b_5734_26cc,
                0xbf51_f027_4a2e_11c5, 0xf075_b7ec_91ff_9c1c, 0x0000_0000_0329_8bf1,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0xffe2_3cf4_cb55_f989, 0x22ac_11be_7aee_d36c, 0x4056_9fc5_7634_6bab, 0xe3ca_e923_5555_e761,
                0xfdd4_a03c_1789_6ed0, 0x3ca5_866b_b4a2_8077, 0x0000_0000_1804_b072,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x3cd8_8b88_c121_5383, 0x979f_24ca_b856_f290, 0xaddf_d18e_2878_beb7, 0x2ab9_da55_084b_4d82,
                0x6ad1_e0fd_b653_6744, 0x8d39_a401_a968_525a, 0x0000_0000_327a_d178,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x8665_d560_1f39_272d, 0x7c43_7f4c_a4fe_0ad2, 0x3c60_5008_c366_1049, 0x20b1_bd3b_a022_618b,
                0xdb2c_e956_5002_6b1c, 0x74d0_7c1b_accf_4599, 0x0000_0000_1075_a984,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0xdf9e_9a4d_f51d_ed26, 0x5701_dc65_0d0d_23b0, 0x2d03_22be_467e_5661, 0x1815_5399_5caa_1e86,
                0x49de_8e4e_4a79_a850, 0xb086_c990_38ff_2101, 0x0000_0000_06cc_61db,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x62a1_ea8b_7a8f_cbb2, 0x3801_ca18_529b_d20e, 0x2c85_693b_acf2_3bef, 0x3de5_d3d5_383d_f345,
                0x504b_19c6_3998_bb10, 0xb6ba_777a_10c0_22cf, 0x0000_0000_0ef0_d0fa,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x2dae_921b_86c6_fd94, 0xd616_f0d1_0b50_3420, 0x0d6c_b1b8_696d_e656, 0xc12f_332d_e954_0330,
                0x3ce4_aa4e_71ad_b701, 0xd102_d717_14fe_5cf5, 0x0000_0000_21ef_c24b,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x91bb_9705_3615_3801, 0x1709_1ad2_43b5_7989, 0xcb98_844d_3338_9acc, 0xf71e_90bd_9925_4686,
                0xfea6_5719_b2f2_3c9a, 0xd6d9_4f98_b3e1_df92, 0x0000_0000_005a_a59a,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x2919_eb45_98f9_d158, 0xf0be_757f_c69e_79ca, 0xc1c6_f7b9_aed8_cb0a, 0x2470_3d0b_befc_2d69,
                0x33e3_b381_59f2_f441, 0x641f_64c4_38e8_5565, 0x0000_0000_032e_1079,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0xa2c0_b981_a267_f87d, 0x55f2_d708_690e_ffb9, 0xd815_3c0c_57bd_89ef, 0x81ed_a72a_3822_1f47,
                0x3c30_90bd_7792_c8f4, 0x436e_28bb_2df2_c343, 0x0000_0000_0a33_5bbe,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x19af_c1a0_cd9a_4e7f, 0xda90_905d_164a_4ac1, 0xf0c2_816a_e6a9_89d8, 0x7a6a_04a5_f1e6_f6f7,
                0x2309_6d6b_d585_1f15, 0xeee0_05ee_c65f_01b9, 0x0000_0000_1fd1_6493,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0xbc39_8d31_f542_eadf, 0x45fc_d306_9483_7ff9, 0x7974_e46f_041a_f5d7, 0xb44a_b047_81e4_8efa,
                0x3303_0834_cdfc_8ba1, 0xfd4d_9db0_1637_b1ed, 0x0000_0000_3c33_8c92,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x172f_589f_0232_cba3, 0xa8bc_8018_9343_6bf2, 0x75e7_534c_a226_28dd, 0xffdf_dd0a_61c6_eafc,
                0x55da_6206_e110_046a, 0x3f50_6cff_4374_f527, 0x0000_0000_2a5e_6acd,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x41a5_14c5_4980_acf6, 0x8fde_2d24_0bde_7f04, 0x63d0_e0f0_3e8a_cb0c, 0x17e8_81a6_8cb9_a4f2,
                0xee9f_8265_3b33_fb2d, 0x58bd_e655_2859_f285, 0x0000_0000_1e8f_c1d2,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x7885_949f_8ce2_e3f5, 0xdd30_19ca_259c_15d4, 0xfb7e_8516_9a8d_5096, 0x8a5c_b3aa_8e16_ead3,
                0xb3f6_a55f_cec6_e7d7, 0xe659_adde_d69b_e407, 0x0000_0000_0f89_2cc6,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x7053_1d8e_cd3a_fadd, 0xfde1_dca5_56ec_a364, 0xd1b9_5254_1624_7a04, 0x489c_091b_4bc5_f034,
                0x7aa7_c85e_fd1d_561e, 0x71cb_b0c4_1897_bdbd, 0x0000_0000_1959_9339,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0xb051_6b8b_4acf_f8e9, 0x3084_051d_0706_791d, 0xd78d_23d1_1729_13ee, 0xceb6_91e3_b1ba_0ce4,
                0xfee0_d58e_6271_dc39, 0x8e7a_455f_5e25_5a04, 0x0000_0000_0937_357d,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x55c4_d08d_3825_4594, 0xabec_cba0_3d28_c239, 0x6d7f_cd0d_0e23_e1b7, 0x2410_a192_20ad_3593,
                0xf853_bc37_8eaf_69d4, 0x3305_8b67_d5cb_7872, 0x0000_0000_0f39_3680,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x7811_7bc5_2e62_b1f4, 0xc67d_b225_b739_4bf5, 0xe54e_31a1_08e3_6951, 0x82c7_ef9e_42c9_d893,
                0x1c45_408b_d822_2671, 0xe766_eeb3_bec8_cb40, 0x0000_0000_02fe_89cb,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x8a2b_89ea_be30_9130, 0x618f_4bf0_ca7b_e730, 0xd5b4_c826_a970_ddb8, 0x684d_5cd9_664f_3a1e,
                0xd147_9517_da38_5cfa, 0xcdda_6ca2_f8fc_b5a7, 0x0000_0000_3e85_0d2b,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0xbd2f_ca36_a7cc_253f, 0x30a2_3a2c_0eba_9a3b, 0xedb0_4e28_af0b_9c51, 0x02e3_8c23_e2ee_bf14,
                0xdcfa_e3ee_f956_82c4, 0xfa05_d20f_fa9f_f605, 0x0000_0000_2766_7971,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x235c_0874_2f8e_2270, 0x52ac_b4cc_cf5e_36c2, 0x582c_012c_ee4c_ad8c, 0x0459_a9c1_8760_2a7b,
                0x4e41_7f16_7974_3d3e, 0x2bdd_7ee8_fa7a_ae8d, 0x0000_0000_0ab6_c57e,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x9fe2_4142_82f5_cf86, 0xc6f8_7ac6_cd82_3149, 0x574e_43ad_7068_ee16, 0x7320_92ee_2932_cb74,
                0x2bc3_3d61_6c1d_3bbd, 0x06e7_dbcf_cf18_7812, 0x0000_0000_20c4_389c,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0xd0b5_76de_a962_1dca, 0xc398_8597_fdac_c16a, 0x0624_4d62_e2e8_bf39, 0x2a8f_e568_7248_ea4d,
                0xa190_3065_ae0a_eb65, 0x6d67_8e93_0fd0_f801, 0x0000_0000_381d_e207,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0xce3b_e890_7288_2081, 0x1b84_dc72_6c34_eeef, 0x885a_cdd3_8387_5e52, 0x15ac_3366_66b1_5430,
                0x99b1_f13a_c632_e42c, 0xfa55_185c_66b4_9e2e, 0x0000_0000_1eb1_1e71,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0xd9c3_f534_8c2b_3dd8, 0x89d1_14b6_c702_388e, 0x20fc_725b_136e_a028, 0xf650_583c_cb1a_b85b,
                0x29b4_5549_70a1_80c6, 0x4dd1_7b50_d0be_af07, 0x0000_0000_11a0_4962,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0xed60_d833_ed9d_d76f, 0xbbe1_88de_fe04_b0bc, 0x5cad_2bb8_5014_9977, 0x4aef_cac1_73aa_2718,
                0x293f_35a0_dfeb_e4f4, 0xd232_244f_479a_56d0, 0x0000_0000_0306_8c52,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x3801_ee72_b306_5af4, 0x9020_b6b4_8c9a_0431, 0x30b3_10bf_dc67_c95b, 0xa26d_6972_10e9_77f7,
                0x0e12_9bf5_c14b_789d, 0x2078_7076_4a56_1bf3, 0x0000_0000_09d2_47a7,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0xd598_7777_090b_3f32, 0x3b30_258c_831b_f432, 0x3107_e66d_f526_3315, 0x9fe9_c6e1_324c_258c,
                0x1ef3_5bce_9a48_01b2, 0x4a9a_75b6_2eb8_be0d, 0x0000_0000_2b41_a742,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x17e7_7913_4a90_f5b8, 0x6188_597f_00bd_915f, 0x02d5_1ae0_5516_d796, 0x9c83_96b6_ccba_7fc0,
                0x0a23_11af_809e_edf0, 0xd0ec_a9c5_efa9_9b99, 0x0000_0000_3f1b_cc39,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x800a_ec8d_1cad_77b1, 0xfdb5_70ab_860d_d2e4, 0x7249_4b01_baaa_ea49, 0xc241_4e12_f929_0dd5,
                0x205a_f874_a183_1185, 0x7a19_2e55_b12f_2cdc, 0x0000_0000_0672_7aef,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0xb6ad_22fe_b37a_53de, 0x2a81_9d9e_0894_d412, 0x7b69_b35a_2543_3884, 0xdc92_af7c_92d4_5a60,
                0x5492_d9c0_0f16_dd08, 0x2794_e136_acd8_c794, 0x0000_0000_00b7_250d,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0xa7d2_6c77_907a_8b0e, 0xfa47_a265_53a6_99ae, 0x2f18_f3a7_83dd_f678, 0xe69a_de7a_a622_9597,
                0xe0a5_6ae4_9daf_47cc, 0xd440_799e_c55d_83d6, 0x0000_0000_0c15_cbe8,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x1d74_f721_21fd_9558, 0x2cc6_8284_a892_9511, 0xa02e_a8bc_511b_ee7a, 0x5a10_8cea_7d39_4653,
                0x9314_6af7_b077_bd24, 0xe0f8_ce95_3cb4_c418, 0x0000_0000_1eac_2e66,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x33f1_2f7c_30a9_0089, 0x65c8_d408_f4ef_8ec6, 0x8c3f_4461_b834_2978, 0x8fb2_f6f5_babe_1c65,
                0xc7e3_1cea_d2ec_7e85, 0x50f0_8e6a_d372_cff3, 0x0000_0000_3d66_5893,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0xb2e8_2505_136b_39ec, 0xd5a9_eefe_898d_c455, 0xfb2b_dba7_ac08_a8c9, 0x6f95_5730_6625_ad34,
                0x2f19_80a0_278c_17e2, 0x1283_65b1_f8a0_90b6, 0x0000_0000_23c0_436d,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0xc26b_8544_c061_e8c4, 0xc8b6_db39_52fb_7470, 0xe5dc_c0ed_d561_2f2a, 0xef8a_9554_bac1_7edb,
                0x81f2_e3bd_11e3_165f, 0x5ac7_5b68_d5f5_aeeb, 0x0000_0000_3a27_da2f,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0xbd20_acf8_f861_3816, 0x0c25_050c_338b_d352, 0x0334_edb3_ebd3_6899, 0x8e19_ca1c_f323_5c9d,
                0x81e4_8f19_1d58_d11c, 0xba52_df1d_223c_76cf, 0x0000_0000_153d_2bc1,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x44da_6198_ee17_37f0, 0xab75_89e4_8f77_fbf2, 0x3c28_c36a_a96d_1bb1, 0x4b35_68a8_36e1_38c4,
                0xcd3a_0e2b_c198_478e, 0x66f4_173c_750f_50e3, 0x0000_0000_1bc1_a3a5,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x0d52_2476_2478_d7ca, 0x1508_56f4_5b44_3fca, 0x535c_86d4_5e83_8d79, 0xcfe9_9665_e821_55fe,
                0xd84f_b877_4241_64bb, 0x4940_9931_44ac_7afb, 0x0000_0000_3f10_9ba6,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0xb373_0601_b6f6_2a4d, 0xa6da_3ade_d587_3b4e, 0x5d3c_01be_3d13_2004, 0xf3e5_b5df_338e_e2cf,
                0x1af5_8345_74e9_d40d, 0x2b49_a661_e25b_a46c, 0x0000_0000_13ae_c16b,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x6e32_e15f_821d_76f9, 0xc860_f45f_cef1_75d3, 0x445a_c77b_5131_9703, 0x3c70_9209_5bc1_7d9e,
                0x9d1f_6382_0d95_269a, 0x7174_6cbb_86ef_8af5, 0x0000_0000_33dd_8dea,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0xf52f_8d13_be1a_1da6, 0x4d81_a388_5caa_f0f8, 0x8316_85df_e89f_d18f, 0xd668_5463_8853_8b9a,
                0x5688_b51a_cebf_98af, 0x543a_f80b_6b6f_b9a1, 0x0000_0000_2dbd_329a,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x56d6_3ec9_1513_3096, 0xc179_56e1_5236_4aa1, 0xf2c9_839c_f87a_1db8, 0xd099_21c0_4788_4756,
                0x6098_5c9a_ee7e_70b3, 0x0ad5_f0e9_048e_6261, 0x0000_0000_1bf3_96e3,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0xe793_2bd4_7512_4474, 0xc8e5_66d5_939b_3c6d, 0xee3b_811d_b796_65af, 0x8c80_1b30_da0f_ad1d,
                0x9659_ffcb_e337_1c39, 0xdf47_752e_94bd_76bf, 0x0000_0000_0d24_817c,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x85ce_9a79_a63c_7d81, 0x7cd1_528f_9ab3_419b, 0xa612_479b_dbcb_ad06, 0x89fe_b139_f077_ee02,
                0x7778_effe_588b_65ae, 0x89cc_f376_220c_d370, 0x0000_0000_1721_79aa,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x29e9_4dad_1b47_80f7, 0x67c9_3cab_a66e_a092, 0xda7c_f2b0_1efb_a226, 0x19c2_effb_3792_e836,
                0x4bdd_cda7_e480_1635, 0xa80a_8503_f75e_e9d9, 0x0000_0000_33e4_3c55,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0xe3bb_07b7_d3bb_8abc, 0x9604_f7e9_384f_7989, 0xd247_7c70_d6f4_50a8, 0xc5e6_6aac_4b99_d29e,
                0x3088_cca3_eb24_b354, 0x37f2_fdb7_ca62_55f3, 0x0000_0000_2a1d_7e9b,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x83cc_92f0_775b_6c2e, 0x9ce0_90f0_bf18_7113, 0x17f2_2ef8_4d32_63bc, 0x7ac4_087b_5aeb_d1e2,
                0xcbc7_7492_b803_d1d4, 0xe700_25ba_042a_1ab3, 0x0000_0000_22eb_9f25,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x8545_179c_3e25_039d, 0x4710_be3b_499a_0c81, 0xac85_d9cf_37e8_0085, 0x53ff_4a28_e3c5_fb55,
                0x3c41_10f4_29a2_5137, 0xe644_8dff_b5fe_fa0d, 0x0000_0000_2303_a64e,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x135c_110b_e09f_e8b4, 0x8958_b7ac_bb0d_f6be, 0xd187_b0d4_506f_b2b2, 0x913e_6512_f96b_7a08,
                0xbe17_4a26_5c98_6d5a, 0xb2ed_ba3a_1b14_dbb5, 0x0000_0000_1cb6_dc4e,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x1be7_bee7_7779_9623, 0xd681_af95_c73f_f558, 0x86f4_2461_3930_3dcb, 0xcbaf_c67a_4762_141a,
                0x9f57_2333_d568_8c97, 0x1349_5398_7f52_56c7, 0x0000_0000_16b1_2a03,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x2e65_765f_5176_523e, 0xbaa9_896e_cc96_c4fe, 0x973a_6087_2921_4724, 0xb8b1_9c26_0343_546f,
                0x6f68_69e5_1f64_e730, 0x894c_a6af_f0e9_00b8, 0x0000_0000_3abd_11a9,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x726b_3c7e_d1b1_f44d, 0x5029_0c65_7f61_55c8, 0xabed_6049_3709_7b06, 0x9bd0_b2c9_07b7_6443,
                0xddb0_958f_95d0_2a0b, 0xad71_a68e_21db_8115, 0x0000_0000_04f2_23a9,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x0fe2_f888_b2f6_c965, 0xb9a5_f888_8c6c_40ea, 0xccdd_e876_1fb4_e5d6, 0x6492_3d8c_932d_785e,
                0xf1e6_98a7_ad56_2ea6, 0x7b55_6e04_030f_22b3, 0x0000_0000_1bfb_f5f8,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0xbb29_faae_bd01_c907, 0x54e7_0926_6fea_1431, 0xd051_0844_426e_72c6, 0x91c7_c50a_8b6c_6ec5,
                0x43e3_eb32_658b_e1c0, 0xcac3_116a_424d_a8a4, 0x0000_0000_2ad8_3fa6,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x15f1_96f5_ed19_27f6, 0x8be1_845f_0a93_9ed0, 0xabec_7d2d_5d52_c4dc, 0x9ecf_99ab_de16_4601,
                0xbc17_1f3d_5aae_3ca4, 0x2e18_0aaf_50fd_2c16, 0x0000_0000_2765_15d7,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x2225_eb39_b288_8d2a, 0x5280_1855_74e8_84e5, 0x2e93_314c_16b6_26aa, 0x7715_0100_635e_2f36,
                0xb64b_738d_623c_68fb, 0x3b51_ee07_2201_2688, 0x0000_0000_23a4_00ec,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x7f48_773c_5453_368d, 0x8484_42ee_b85c_359f, 0x5528_b7e0_4e28_66fe, 0xa230_e975_dc79_863e,
                0xc7ee_df5e_f367_28ec, 0x493d_e8dd_8840_c083, 0x0000_0000_3bca_4a16,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x4c99_d2d1_7994_3167, 0x2a54_0980_17b9_53d9, 0xf5f2_d8a0_e966_4e8b, 0x3601_cc15_eb4a_761e,
                0xcecb_05a0_6ff1_f060, 0x798b_c259_1a86_67e6, 0x0000_0000_2657_fd0c,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x8d2d_46a3_df3d_2fd8, 0xd71e_5e99_0c49_54f5, 0xf7ae_b3da_5a1c_2fa0, 0x8f88_4830_329d_a3eb,
                0xc38b_7324_a98c_c240, 0xa37b_72a7_6173_3eb6, 0x0000_0000_0874_a678,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0xcf2d_ba94_3dc6_2864, 0x4401_248e_6913_a998, 0xa0dc_ee57_ec7a_92cf, 0xa1f9_c7f4_7403_6a11,
                0xf212_84bd_04dd_11b0, 0x2598_1207_3638_5228, 0x0000_0000_39a7_dbad,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x650a_294a_03c5_34e3, 0x7921_aafe_aaa1_4b3b, 0x3290_1acf_bb2c_15aa, 0x773c_e73f_0810_1bba,
                0x7121_ccab_4d8b_c322, 0x354a_06ce_7e99_7366, 0x0000_0000_2b6d_b4f0,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x3eb6_ac83_076e_b59e, 0x5c2a_93c0_3733_d3f1, 0xea3a_a477_770f_6af9, 0xab47_cbb0_ceda_bcac,
                0x3b29_db80_6a11_675d, 0xb62a_c489_5fc7_eb93, 0x0000_0000_3eb6_f166,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x624c_975e_449c_693e, 0xbd85_8458_326b_f237, 0x441d_4e53_ced6_5a07, 0xaec1_2937_8e20_a4e1,
                0x27e0_289c_28d5_b7db, 0x616d_c511_de97_99c4, 0x0000_0000_3cb5_b832,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x98a5_86ac_825d_c623, 0xb90d_5076_bbb7_caee, 0x4d4e_99fe_bfb2_b5b0, 0x8ee7_6461_3362_b165,
                0xa4ae_323f_9684_e173, 0x237b_ca56_b24c_c0d5, 0x0000_0000_0e3f_ca22,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x9689_b96d_5802_8020, 0xfd12_1046_ab46_7dc6, 0x385c_998a_64c3_6b16, 0xeffb_da3a_15b6_270c,
                0x3573_fdc6_0623_e87e, 0x1126_985d_315e_f501, 0x0000_0000_1da3_27a1,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0xe4df_00b3_fa46_af79, 0x18f0_56de_777c_06cf, 0xdc47_84f4_883d_a892, 0xcbba_144c_d1cf_2fd4,
                0x533f_d0a3_203a_2542, 0xb868_4eec_329b_1e74, 0x0000_0000_1e22_4546,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x2f88_de6e_fd33_ec0a, 0xfa6d_272d_2f79_3e76, 0x70d4_a78a_6523_7711, 0xa483_2e8e_2e4c_accb,
                0x44e5_ccf0_afbd_8ea9, 0x8350_b271_2039_bf57, 0x0000_0000_2942_b510,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x3cef_fe20_a0fa_3e89, 0x6af9_ec47_bfb0_13a5, 0xc972_09c0_b0e2_f26d, 0x2477_63de_6afb_0b88,
                0xcdfb_6237_063b_f4a1, 0xef9a_9a3b_77cc_0ee4, 0x0000_0000_1ed0_a836,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x1c9f_be98_0e57_0159, 0x9cf8_66b2_be05_4e3e, 0x893e_ba07_e507_2d66, 0x40f7_789e_8036_10a5,
                0x12b0_4e56_8987_47ba, 0xfcd6_6ebe_678c_754a, 0x0000_0000_1e74_e39f,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x6806_88ad_bd59_086b, 0xfeff_4163_712d_7e00, 0xd5b5_5b88_bce3_47c6, 0xebc7_d9e6_7228_db37,
                0x4414_1604_ddf1_b2af, 0x6646_631b_44df_efa2, 0x0000_0000_3add_e500,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x6df6_108c_e430_0309, 0xf383_20ea_a275_271c, 0xe380_3b26_9a50_1f0e, 0x3c19_85bb_3e11_9248,
                0xaa39_6d55_cd67_5fd7, 0x3a91_73ea_be56_e3d1, 0x0000_0000_15f8_0ac5,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0xa4de_030c_7e58_da77, 0x75c8_91ff_0036_6264, 0xdea6_0788_9a7b_6a76, 0x5d4e_02c3_a0ad_030a,
                0x7a7b_f7d5_e0cb_ac6e, 0x7c71_2e57_b496_13ce, 0x0000_0000_1ced_a403,
            ]),
        },
    ],
    [
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x542c_ec7e_08d4_c852, 0x2012_e6b1_276f_c419, 0x34b3_4cc8_4f2a_8c4b, 0x2ec7_0425_021a_8cd2,
                0x8e3d_0e3a_111b_8d57, 0x108c_4172_7c92_92e1, 0x0000_0000_2dda_cef6,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x3949_45f1_c99e_fe36, 0xf894_db4c_c401_807b, 0xa7fa_2bd3_dadb_744a, 0x1aee_7662_50d1_8b63,
                0xb90f_9749_779e_ed94, 0x5a91_ce05_1a01_7d57, 0x0000_0000_035c_89e7,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x2e87_da56_b243_fb90, 0x295f_9c98_01bd_0076, 0x5871_7653_94d5_bebc, 0xfbf3_be7a_3fe0_762c,
                0xb60a_b374_461c_b7d9, 0xf83b_24f7_15a0_b9fc, 0x0000_0000_2c57_1251,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0xddd0_da02_6e19_f268, 0xe207_9aea_5737_d0b8, 0x73ae_956d_b831_c41f, 0x9e1c_efa8_93f4_946e,
                0xe1be_0fa8_9fe9_c22d, 0xfd80_6f9c_c377_5cfb, 0x0000_0000_3136_5ef5,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0xb75c_70b6_cd0c_2db3, 0x9031_44a5_28b1_993f, 0x0fda_4781_2d24_2c71, 0xef3c_d9de_8488_7778,
                0x030c_5908_7da1_0b01, 0x6ee2_c565_cd7f_02dd, 0x0000_0000_04f4_9779,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0xa8dc_b160_7545_be17, 0x6a8c_824b_d079_4dc7, 0xffd9_1eef_f491_98d5, 0xc6f3_13a6_6fed_edf4,
                0xc85c_63a3_7b05_9e90, 0x8ac0_b3fb_d7f9_0e67, 0x0000_0000_19bd_548b,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0xd35b_25d4_dfb1_3c87, 0x44aa_86fb_587a_a686, 0x2367_d634_2bd1_d266, 0x9e1a_1f76_3853_8594,
                0x29c5_11ca_339a_129e, 0xccd3_c70e_1276_d8cc, 0x0000_0000_3072_3a75,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x42b8_fcca_6fbf_0fd7, 0x2e61_0359_1a8f_b4cb, 0xfffe_d0e6_fdb1_c37c, 0xbad6_da0a_a063_7a7f,
                0x0f3a_6809_c13c_0779, 0x19d9_2986_e9fa_b477, 0x0000_0000_007f_e92b,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x14d5_6eb0_96d2_db11, 0xed5f_006c_2df5_d03d, 0xbb1c_e0e0_9f48_0719, 0xb10f_b479_29bb_a2a1,
                0x44df_1bc4_9376_fab0, 0xe721_7272_002c_e219, 0x0000_0000_1da9_cf24,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0xe297_2bed_f8ee_0a17, 0xd4ce_0e1e_dafa_f931, 0xf9ac_f000_7952_c620, 0x4d2a_2475_cfb0_cbb5,
                0x24ef_1918_5dc6_a645, 0x6eef_2c2b_5b28_b9b5, 0x0000_0000_3a49_a859,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0xff9b_7624_5dac_977c, 0xaaf2_502a_e067_c326, 0xc85e_1dec_077b_1f7f, 0xf99f_02f3_fa13_9a4c,
                0x882d_5cc2_854c_2a8d, 0x7a0c_b6ca_89a1_a969, 0x0000_0000_0ae1_d952,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0xf73f_a1c5_404e_09a6, 0x6dfd_ea81_6d21_e8aa, 0x958b_0d42_5506_bd3a, 0x26ed_8cc2_e538_5aa2,
                0x8100_dc30_9ec9_e32a, 0x7c47_50f2_e1f1_566d, 0x0000_0000_2d96_31bf,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x964b_edd7_ffb4_c758, 0x5f1c_b8f1_dd88_3001, 0x782e_4254_a485_17a7, 0x9eb2_b0c2_a056_606e,
                0xcf68_ef9e_57ad_bbf3, 0x90ae_a932_a0e5_4fef, 0x0000_0000_172a_e5a4,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0xa38d_4df6_fca9_6afd, 0xbc49_ac81_4e44_8436, 0x9caf_d8d7_98c6_7b34, 0xff6a_8d95_5606_0ea9,
                0x0986_ebd6_40fc_fd2a, 0xcead_a4f4_2df0_6c47, 0x0000_0000_3396_52cd,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x0f7b_75c2_c59c_540b, 0x4904_d25d_15a8_ccb6, 0x91f9_9b02_e407_7d7b, 0x35ff_ae0e_79c1_0fe9,
                0x1922_ee36_caf3_9f8a, 0x7b67_628f_3092_9784, 0x0000_0000_3a8a_f566,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x40db_7fef_c992_5ad0, 0x2d24_b7d1_f6d2_8d17, 0xcd80_a814_85ae_b05a, 0xf065_d05e_c386_3b91,
                0x4b40_3b92_64e8_fc21, 0x9bdf_1419_92e8_6d32, 0x0000_0000_285f_01e2,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x5383_f8b5_4620_1fbd, 0x2752_8b05_3969_03a0, 0xd87f_e18f_a44a_5d96, 0x1a3f_f1c9_3fbd_c148,
                0x473c_6216_aac6_a932, 0x1de8_1d61_c291_e46a, 0x0000_0000_169b_c915,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x4034_5aa8_ce0c_7c51, 0x2092_f0be_8c89_af26, 0x168a_29ec_8564_ed0f, 0x87d5_805a_5d22_078f,
                0x3bcc_a806_e8a8_46eb, 0xf88b_165b_f491_560d, 0x0000_0000_3c8c_81b0,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x65ae_14b3_a5c5_b38d, 0x4a3d_ef7e_3e37_2fbd, 0x242a_fcde_b012_cc67, 0xc6a5_b390_e2bb_716a,
                0xc012_5ce5_6945_b873, 0x3541_c416_b36d_cc2d, 0x0000_0000_078e_7ad3,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0xbf42_0cf5_9ced_8c52, 0xc46d_0329_d0e5_f581, 0x4db1_c791_d6c9_ea82, 0xb8cc_a496_3ab2_20aa,
                0xbcec_f773_cc5b_723e, 0xd123_8e1c_17c4_1da0, 0x0000_0000_1117_1b45,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0xceb1_24c4_cf7b_7bbc, 0xfe66_71be_e216_2dcc, 0x7eba_08c5_7c27_fd9b, 0x076f_eda9_c9f7_97c0,
                0x3bc5_162d_f37a_ea16, 0x7d02_c3d4_476e_7116, 0x0000_0000_321c_503e,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x5137_7f51_217c_71ea, 0x63bb_d921_ace2_5500, 0xbc01_ed53_8a59_b090, 0xf23b_515b_4dab_4bd0,
                0xf401_0492_3b64_a046, 0xf249_8888_e3c1_8b4e, 0x0000_0000_2e92_dee2,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0xd2ce_5d83_1e87_9797, 0xf3cd_8aa9_24ba_b3de, 0x6e85_fe77_d287_4e84, 0xd995_5c69_ffb1_e668,
                0xd56e_8311_7bd2_ab93, 0x98be_c8f0_69c5_7968, 0x0000_0000_1efc_dda6,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0xdde6_8930_0e70_d2f2, 0x4e60_cace_99e7_e54f, 0x99b5_2492_61a5_0cd9, 0x1ce5_0c28_fbe9_aced,
                0xfa49_9e4a_2297_0afc, 0x270d_5385_68a5_02bf, 0x0000_0000_3654_9f62,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0xd18d_04ea_9cb6_cac3, 0xbe08_d2b8_5a36_7e30, 0xc315_2ca7_0397_a2b6, 0xa287_2b77_1b81_1353,
                0xddb1_7173_39ed_53df, 0xf8bd_b666_fbda_52e4, 0x0000_0000_1be4_07cf,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x0433_d7ea_87c5_2c6b, 0x4d01_128e_0937_c46a, 0x7a38_768b_7346_9111, 0x74ea_8587_4e9b_d9df,
                0xbda2_a3c7_a21d_e752, 0x8fdc_fd2a_ffb3_740e, 0x0000_0000_31f2_be2b,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0xa1c4_d203_17cf_75aa, 0x9e81_096c_bbed_f2a2, 0xbc81_7042_3c28_0e74, 0x9be3_84da_8cf7_7bc8,
                0xc5e4_bb93_18a2_5ef5, 0xebe1_16ad_72bd_1dc0, 0x0000_0000_370a_c49f,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x29e6_a400_329f_5ef4, 0x00c4_ead5_37e6_1e60, 0xd466_3d5b_8dec_2914, 0xf139_58f3_8f8d_6ee3,
                0xd31b_7301_ebed_5c19, 0x1bef_12f8_070a_129a, 0x0000_0000_3c7b_fe34,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x81cf_4db8_526e_4d87, 0x6079_737c_12bb_98f8, 0x5fb0_fcba_eef0_ded7, 0xe729_d5af_d454_99c7,
                0x9e90_16b9_3ec9_7f3d, 0xc4f7_13ea_fa19_be64, 0x0000_0000_283d_1696,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x4c14_b776_aa65_c7c9, 0x359e_fc6c_f0ae_48fd, 0xb976_cca7_422c_b3c8, 0xd1d9_d03d_bada_6308,
                0x21b3_68c9_9f89_85a3, 0x03bf_ac7a_00a7_3f9a, 0x0000_0000_025b_23c6,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x4843_9fc7_1e4f_7c34, 0x89f1_e640_afe2_7a2d, 0x4de3_c36b_d877_600b, 0xccd1_1962_8a64_1d6e,
                0x398b_543f_9844_7e64, 0x9233_fca6_ebb6_3763, 0x0000_0000_2821_c87f,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x2340_2cde_6e47_effb, 0x89f9_5716_4b98_7dfa, 0x97cc_e143_01b9_f52a, 0xb6e7_7421_1a2f_5229,
                0x76fc_82e1_7808_ddf3, 0x12c5_f0ec_a7ef_a66c, 0x0000_0000_097c_5c2a,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x6064_86c9_1a3f_649a, 0x9efc_030f_c833_e0cf, 0x3914_cb93_78c2_5f41, 0x7abf_ead6_c959_186f,
                0x3973_718f_ff1a_38e3, 0x2872_cd12_4d1e_e7f6, 0x0000_0000_2057_2e48,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x8800_df2c_2e7c_1765, 0xe787_7e2a_aa8a_e417, 0x1f29_3c12_8760_ffa2, 0x2060_2e87_bcf5_dafa,
                0x4a84_eee5_acd3_e4cd, 0x67cf_0a46_4124_0dd3, 0x0000_0000_1d02_4d49,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x865e_4903_441c_6ddd, 0x7467_811e_d5c0_f654, 0x8ca0_3ce5_c4a3_117d, 0xa52d_d053_37ed_e026,
                0xf744_2b25_e9d1_3a61, 0x9c03_24ac_1a3d_fc1f, 0x0000_0000_34be_999a,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0xe85d_6eac_9868_618a, 0xc244_6518_3e43_91db, 0xf915_89ef_68a9_524b, 0x1610_b8f8_d96d_149f,
                0xa095_2009_d56e_1b2a, 0x7daa_eff1_0f18_2d3a, 0x0000_0000_3f06_f91b,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x4791_4736_88f5_183a, 0xa7d3_8957_8866_5322, 0x733f_2224_51b6_fdcf, 0xac00_d69c_df54_2a97,
                0x835c_d610_f2d0_7636, 0x920d_d6fb_657d_a2bc, 0x0000_0000_0e06_41f0,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0xf65d_0c63_8d3e_15b6, 0xf817_db09_2938_1b8f, 0xf4b0_b989_583c_ce74, 0x2394_2769_1ba2_e24d,
                0x30d7_f903_2d88_9436, 0x59f1_870f_a898_6b5f, 0x0000_0000_3634_bed8,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0xd972_41a9_975f_ff08, 0x5e2c_437d_84d5_0463, 0x135c_c3b3_e540_680c, 0x39d9_2f56_f1e3_3c07,
                0xf376_ac47_ae65_9c60, 0x839b_7605_9d83_abd6, 0x0000_0000_016f_2d9d,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x3ed5_db69_03eb_6ccd, 0xea02_6564_cfed_d0f1, 0x3d2b_aa25_1aa7_9306, 0xa3a4_d8f6_72af_bee1,
                0xf0cf_1114_f51f_486e, 0x5c72_f68d_a0c6_1839, 0x0000_0000_2b38_f6b2,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0xdc64_0d55_7090_5715, 0xe1f4_8d7e_230c_8bc6, 0x0274_87fa_61ab_2443, 0xbc4d_10dd_5d46_0c65,
                0xa905_b245_1b7b_1dca, 0x4565_b08a_bcca_3ea1, 0x0000_0000_0996_d9c6,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x2298_6488_6985_a72c, 0xcdeb_5412_bf64_9c03, 0xca23_0917_4a59_7d70, 0x79b3_3b5b_5e89_0095,
                0xb25b_eae0_d725_d272, 0x5af4_5aa3_6d23_568a, 0x0000_0000_0583_93d2,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0xc0b3_e4fd_7e62_4caf, 0xc99b_b628_5c7b_6770, 0x4dc5_e4d9_2530_0421, 0x411f_6efe_3e6a_9879,
                0xb64e_b93f_1d8c_612d, 0x5ab2_fbaf_cba5_d679, 0x0000_0000_397e_4de6,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x1c6a_e410_650b_e467, 0x754e_25fa_eba9_c7bf, 0x9473_011f_546b_b91c, 0xbd58_0247_2510_aa37,
                0x3323_b475_5cac_483f, 0x0073_5c41_7003_4cb3, 0x0000_0000_182e_fada,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x5b29_065f_11be_a721, 0x338f_0904_f111_4ad4, 0xde67_970f_fe20_c6cc, 0x28cf_b3c2_0454_701f,
                0x70a0_ec5d_d6d6_7bc6, 0x07f6_17c9_2a7f_ac0b, 0x0000_0000_125b_5b03,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0xca65_0f68_468e_8783, 0x61e9_b5ed_4866_c620, 0xe00a_55cf_a378_262a, 0x35e3_f9cd_106e_1996,
                0xb2f5_0e9e_725a_74fd, 0xcb29_ec63_92e9_a643, 0x0000_0000_1307_4b38,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x71a6_11ac_75f1_5c09, 0x10cb_d630_5b95_5c55, 0x59ef_7a5b_2e60_2b40, 0x085f_2430_67a9_dfdc,
                0x60e5_62f2_7709_a21b, 0x969c_27f0_1054_c79c, 0x0000_0000_072d_9644,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x383e_c938_1fb7_4128, 0xa39a_aac8_a654_1bba, 0x9745_8e33_6cd0_a6f7, 0xb968_09bb_a9f8_8df4,
                0x93f8_7a93_e975_a9d1, 0xfd34_3d66_723f_a3f6, 0x0000_0000_3b23_09ee,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0xbec6_f637_dc73_bc65, 0xad0f_7abf_305c_1046, 0x50c7_b439_82e8_7358, 0xe48b_7f17_149b_76f3,
                0xe73d_937c_7584_fd03, 0xe93b_40d7_f160_6110, 0x0000_0000_3e71_2140,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x94b7_d657_4718_4bc1, 0x9cbb_a85c_5e5c_1ac2, 0x3a68_9a0f_c363_14c7, 0xb471_a7e5_c5d0_f1ff,
                0xc31b_5fe7_700e_eff3, 0x0f6b_c5d9_fc3a_c18b, 0x0000_0000_3644_2018,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x4df9_f1e4_3c21_9fc7, 0xa7b4_bf26_e18d_cb67, 0x7bd2_51e5_1313_9dbd, 0xc8c7_f084_99b4_c201,
                0x835e_ea41_5ab1_bce0, 0xfda2_935c_b7c8_8c8f, 0x0000_0000_3f93_755a,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0xcad4_fa97_bc27_d851, 0x702b_7f75_19eb_2a91, 0x7d65_95d4_8627_3964, 0x4f7a_a082_3e2e_379c,
                0xf151_a4d6_3e5a_9258, 0x3f71_6dfe_eb29_a3d5, 0x0000_0000_19fe_af49,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x77de_5b93_79c6_e27b, 0xd2a7_fc33_7c29_cbb7, 0xc0df_c3ca_f52a_ae89, 0xe313_65d9_c169_4889,
                0x6392_5208_1b23_61e7, 0x2787_efff_bbb1_7d6b, 0x0000_0000_3448_bd84,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x258c_ef0a_561f_90fb, 0x9731_a336_cce6_cfed, 0xdad5_15b2_cf99_3892, 0x022e_81ae_d670_220a,
                0x2e24_a9dc_f693_43ca, 0x8d4b_1caf_c70d_a182, 0x0000_0000_3d85_2976,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0xb89d_0887_bc08_fedf, 0xc3b2_be8b_7548_98c2, 0x79e4_755a_b9d6_989d, 0x88be_07a2_ee03_a230,
                0xefa4_dba2_7c2f_0631, 0xa588_6720_10d1_714a, 0x0000_0000_0d26_588d,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x08d0_bd61_24d0_8dd3, 0xd8bc_2208_5385_d45e, 0x8ef2_5bd9_00b8_24a1, 0xc5f1_5459_8589_8159,
                0xdd2b_aaaa_71cb_760b, 0x960d_5c9a_d783_560f, 0x0000_0000_13bd_dc87,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x6718_f70f_d9fa_38cf, 0x03d0_6a0b_6bb0_ad13, 0xc074_64d6_53c7_4408, 0x7f84_9aa6_a88e_42ce,
                0x243f_d111_3882_f849, 0x66d1_d7c8_008a_0153, 0x0000_0000_1917_eaa9,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x1c51_76c2_ced5_3535, 0xc2a2_78a5_a585_fb90, 0xca2d_80e8_3eaf_cf16, 0x420d_a47c_59ac_7e27,
                0x6c44_572d_6d15_0fae, 0x642b_85b5_65fa_75de, 0x0000_0000_3be0_ac4a,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x2b4a_9e8e_2d77_c3bc, 0xd85c_61ef_dae1_a42f, 0xd70b_55b4_612b_9567, 0x4109_18f9_b225_59d1,
                0xbb1f_1b46_623c_977b, 0x3b0e_0ba9_fbf9_ce34, 0x0000_0000_1e46_5ad1,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0xb02e_050e_cceb_9198, 0x4cf6_e480_be65_3d09, 0x27eb_7d18_28ce_96ff, 0xb910_a2a0_de55_f43f,
                0xc7ea_bce3_02f5_1973, 0x023a_5666_53c1_7d09, 0x0000_0000_2b20_f2a2,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0xc9ca_3e36_0625_25ac, 0xefb9_001a_8a56_dcfc, 0x6f7f_bd14_7693_b85f, 0xd3e4_d354_a17b_0bf6,
                0x7fca_bea2_226d_93cc, 0x82f2_1f35_182c_05d3, 0x0000_0000_0c27_63e2,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x1144_dac4_d7ea_12ed, 0x36ba_0f47_22f2_273b, 0x5239_52f4_455c_232b, 0x2b04_e177_80c0_5a54,
                0x5353_a301_2598_9664, 0xb904_7474_239b_7650, 0x0000_0000_0991_5625,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x2e2c_dbad_fa72_80e6, 0xa6d7_b44e_68ad_cfac, 0x8e7a_2c50_7a92_7035, 0x2606_fd44_6141_c74e,
                0x8580_4e79_4281_2954, 0xe6ee_c398_b2d3_3651, 0x0000_0000_3e25_24ab,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x8536_d4ac_875c_e675, 0x4cdd_453b_ef2a_40ae, 0x7064_a02a_30c7_5908, 0xe44a_d5d2_b850_f74f,
                0x86cf_ea59_e937_493c, 0x371a_4aa1_5e90_fcaa, 0x0000_0000_068e_02f1,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x89d9_f687_1371_f6f1, 0x0d46_cc45_e163_f80e, 0xf24f_257f_1557_1d5a, 0xf2f3_b961_80ba_3ae7,
                0x70ee_f8cc_4f3b_4d06, 0xeb0c_5b5f_d234_004f, 0x0000_0000_3904_5959,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x30e8_60f2_4b2c_1ee5, 0x5aa5_091f_f6c9_e2d4, 0xdc9c_b06d_4250_cf02, 0x51ae_48dc_3f5a_2380,
                0xabd0_e8b5_3dc5_f19c, 0x3be9_652c_4021_dd36, 0x0000_0000_1894_c119,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0xa784_ac0e_d714_3d40, 0x643e_abc1_0bd6_dfa7, 0xbf1e_be76_62ac_eeaf, 0xf0b5_7335_4396_c27f,
                0x7cf3_4bce_b2b2_78d2, 0xf2a2_f1dd_d9d3_a730, 0x0000_0000_1a4c_897e,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0xb1c9_1380_22bf_7111, 0x86ec_37ce_08d1_c460, 0x4b98_3250_2ec7_3861, 0xe166_cd3d_8702_b55c,
                0x0534_c508_d2b2_3489, 0x39ed_87ef_a925_1d31, 0x0000_0000_339d_2fd4,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0xeae8_50ef_ff22_d03b, 0x12e5_62f0_42a7_4a49, 0x75af_7eb8_c5c4_3053, 0x8448_a225_5fd6_a9b9,
                0xe1c7_9e6c_72e5_ea8b, 0x7905_da9c_6040_86e1, 0x0000_0000_06e6_bbab,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x76f7_cefd_49f4_7277, 0x279b_8d03_f914_a6fa, 0x1c77_4034_7d60_ffc6, 0x8cd3_f287_cf55_6385,
                0xf0aa_8263_3a36_9fc3, 0xcffa_2174_f52b_9575, 0x0000_0000_21db_daed,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x31f0_e9d5_d406_49f3, 0x3b81_b57f_c042_4c85, 0x3e3e_edd8_0aca_1900, 0xb8ca_2511_e7af_0277,
                0x7f67_0a21_1df2_9c98, 0x5721_5483_25f1_da78, 0x0000_0000_03f5_c48b,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x717e_3eb8_424a_52f9, 0x85dd_aa5a_448a_02e7, 0xd533_c268_9164_d3bc, 0xfff0_7b16_b79d_6959,
                0x12f5_e5dd_bc01_6f45, 0x9a27_eb6a_ddbb_6edb, 0x0000_0000_114d_7755,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0xda1f_a570_e914_ac87, 0x26db_8f1a_4925_8121, 0x5bdd_08c9_6a1a_a6c4, 0x4edd_b93a_e39a_d8d3,
                0x26b4_5e16_b252_3b35, 0x3296_d7f8_957d_b399, 0x0000_0000_22eb_79ff,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x92d7_1820_f416_80c5, 0x6713_c410_7b7a_458a, 0x8cd8_5b1f_d862_faf1, 0x93ce_2392_e592_4b8a,
                0x01a1_e0b4_182d_a1d1, 0x16da_3ac1_80d1_47ff, 0x0000_0000_1acc_9596,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0xeb3e_cec4_a9cf_398b, 0xea8f_8d4c_2966_4742, 0x8758_eae2_d547_a29c, 0x7625_eb42_c824_9391,
                0x9cba_fe59_d997_6154, 0x46b2_1e93_28f7_876f, 0x0000_0000_3cdb_7b8b,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0xc5cf_a9c9_c572_1afc, 0x31b6_8e72_5f22_669a, 0x3d02_3ac4_7afe_973d, 0x55f4_18f5_94a1_d4af,
                0xd677_055c_f255_bbb2, 0x3075_1970_e459_6ef0, 0x0000_0000_21a1_56cb,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0xdc4e_df58_acd4_7ac6, 0xb5b9_b5c2_b926_f735, 0x7ed8_4fe3_dbb6_491e, 0x809a_90a0_abfe_5d69,
                0xfccd_1cbf_ea71_f8f7, 0xc77f_4f6b_f364_3cb7, 0x0000_0000_1b28_55e6,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x2c1d_f0a1_c2a1_0f77, 0x6910_1aee_5178_fba3, 0xcd2b_987c_2363_b7fb, 0x86bd_098e_2889_c276,
                0xa591_63a9_45bd_4356, 0xc83e_5678_a2ea_a132, 0x0000_0000_37d5_6f2a,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0xfcca_8ce8_3e80_8edf, 0x06e2_4d64_ad2d_4123, 0x02ef_b892_673c_cd80, 0xe955_1e5b_afbb_f77c,
                0x2762_7c77_9df9_355f, 0x3e6c_a0a5_7128_1539, 0x0000_0000_0797_6a08,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x6efb_1822_e64c_0e33, 0xf7b2_f21f_794d_54a7, 0xe9e7_338c_aeac_7cb4, 0xf953_46e0_9e15_7124,
                0xcb5e_2ef6_5f7b_6fbe, 0x7e22_4501_fe29_119c, 0x0000_0000_111a_6db7,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x0c9f_1594_3c75_22dd, 0x5c76_490e_b78d_6ef4, 0xcf0b_e29c_0313_6c15, 0x1e4f_fe0e_1c35_03e1,
                0xc4e0_12df_238d_8823, 0x13db_4211_f1f7_5feb, 0x0000_0000_3035_0f9d,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x5bc6_974b_8043_4814, 0xee79_8554_7893_6204, 0x50d7_5cd7_ecda_1db7, 0x80eb_32c8_baa3_18e5,
                0x9475_f7bd_3874_2881, 0x1eaa_e012_24a2_c883, 0x0000_0000_2e0f_3e4c,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x9fa1_1899_9c47_810e, 0x3692_36f4_511d_93f9, 0xc3b5_60e2_7528_696c, 0xabc1_df7a_70cd_26fb,
                0xa271_0957_e8a9_7406, 0x3e8b_cae1_2445_85a3, 0x0000_0000_3df8_6b89,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0xae5a_bcb6_3b92_b077, 0xc715_59e7_2d50_c0d7, 0xf90b_8ccb_6a1c_0dd3, 0x1e41_89cc_4a08_47ee,
                0xf328_1f68_f3f0_870c, 0x5d4f_f4e0_1947_ab3f, 0x0000_0000_2a9c_241f,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x341b_4383_99a0_14cf, 0x4099_615f_a4d9_1954, 0x4ca4_12ff_35ee_2f4f, 0xd67b_0be5_8a98_a347,
                0xbaa0_2ec2_9ed8_8da2, 0x4f4e_03fe_69aa_c7b0, 0x0000_0000_36a5_5dee,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0xe6c1_bb3d_b764_63aa, 0x3967_781e_edc2_578a, 0xc59d_338b_8cd6_f6a2, 0x8ea3_8e2c_34bc_d910,
                0x5d32_3ca8_2748_7079, 0x8882_9def_d85c_d58d, 0x0000_0000_16a6_1f24,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x6a62_caed_8823_3c40, 0x0065_3036_935f_6fd1, 0x59d9_7ad9_5077_3140, 0xa1c9_288b_1a17_7fd3,
                0x3dfd_086d_14c2_12c6, 0x526e_cda9_4474_af96, 0x0000_0000_33a0_c3c2,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x8e92_77f9_1d6f_79f7, 0x2879_2595_70df_e446, 0x39f5_a9f6_b8b5_b1ba, 0x6d2b_b459_b9f0_1ed4,
                0x8ce7_23af_d1f3_27cd, 0xfa35_2c34_b3aa_81d3, 0x0000_0000_36fa_7001,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0xaad8_6a46_97fe_2d8e, 0x4516_e39c_872a_5011, 0xd92b_dbb2_a554_de5b, 0xb72e_4f20_8eec_5747,
                0x629c_e637_987f_46cc, 0x7990_1977_8b35_b368, 0x0000_0000_246c_0d2c,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x3601_b7da_5196_f25b, 0x3558_d01f_9576_c32e, 0xcfbe_53b7_1bbf_2c1f, 0x9e76_339e_bcdb_8725,
                0xb4a4_0931_6414_86a4, 0x9c7a_98cc_9763_2516, 0x0000_0000_356f_15b4,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0xae34_a053_2e3d_2408, 0x7e36_7dfb_1019_81bc, 0x7a59_e848_8c09_36f4, 0x084d_90ae_1254_6179,
                0xf896_287a_f408_4162, 0x216e_a1ed_e09d_7d66, 0x0000_0000_28f3_3760,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x940f_1be6_a86a_4375, 0x993c_0524_45c9_ed57, 0xe179_8399_0216_63c8, 0x91b9_22fe_00ff_d961,
                0xfcaf_99ce_c6f4_0419, 0xf3b0_1f0b_3413_fd6d, 0x0000_0000_081b_350b,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x54cb_6fd3_ee44_606e, 0x43d6_103d_3db0_7015, 0x1b0a_c7b5_6574_33ba, 0x9a42_70ce_f055_2713,
                0xacc1_98f5_7aa6_6591, 0xed34_1c15_98f4_802e, 0x0000_0000_37b8_0eb2,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x8cd1_ad82_311b_4e4e, 0x8f99_475e_0f80_7d21, 0x67ad_0775_a1f6_1e0c, 0x821a_7fff_0c03_a388,
                0x39ae_7157_3681_6af3, 0xae28_fe94_d4ef_2d7c, 0x0000_0000_1d14_da18,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x2e70_ac6b_ac22_61ac, 0x490a_2085_f705_558b, 0x8301_7387_2660_999b, 0xa7e4_1377_3d49_1478,
                0x5a87_b6f6_aa72_adf8, 0xd7c3_6023_09a2_5b58, 0x0000_0000_2637_d375,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x9a7b_2932_61f5_9c82, 0x2b6e_05a1_37c5_700d, 0xc055_4181_111c_e12f, 0xba4d_6974_e108_6c5c,
                0x8170_0acc_708d_8f17, 0x472f_ee2b_552c_4e28, 0x0000_0000_09cf_d1c6,
            ]),
        },
    ],
    [
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x017f_c89a_dd55_2398, 0x23be_7ddc_5f58_c922, 0xfdd0_3db2_1004_b57a, 0xb6de_4297_286e_0763,
                0x884a_badd_4456_a5c7, 0xbe65_9954_4c06_4910, 0x0000_0000_286c_f3f0,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0xef35_665b_0e56_1f19, 0x837c_f0a5_87c1_62e9, 0xb79d_a715_4b52_91a9, 0x801d_fefa_7044_85da,
                0x62a8_9b44_c866_5bc7, 0x86dd_8baa_e8af_87b4, 0x0000_0000_1def_c6c6,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0xcf59_8386_4249_33f0, 0x2c4c_cfcd_53de_d0b8, 0xd499_8fcb_476b_1fc5, 0x33e5_e434_0f13_ec07,
                0x0398_ca0e_2c0b_4600, 0x1779_d9ec_701f_d828, 0x0000_0000_27f8_b54b,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x9031_71cb_f629_640e, 0x7858_32ed_e89e_80bd, 0xd12e_2ef9_1f52_d917, 0xfcc9_7028_6952_21a5,
                0x8946_d96a_3d9d_6682, 0x1809_f028_0d3e_f7f8, 0x0000_0000_1b28_981e,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x826f_4cff_f96d_96d9, 0x6c82_cf45_1c2d_4ef2, 0x8b52_4635_b2cd_29a6, 0x8a37_b3ce_377b_d5ba,
                0xefd7_890b_7bf5_d447, 0xa374_b82b_9921_bac8, 0x0000_0000_0567_e067,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x1a06_a12b_742d_25d6, 0x6722_f92c_8366_318f, 0x6240_3b28_cca7_9712, 0xe136_59fb_ce19_a81d,
                0x2820_53bc_fadb_a9a6, 0x3655_f4d9_d76a_6f3f, 0x0000_0000_0fea_77f0,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0xe55f_a647_6385_a387, 0x1146_e46f_1468_0f2e, 0xdda5_f737_01a9_be7d, 0x4982_ca58_26c8_ba50,
                0x64ec_713e_a3ab_7895, 0x85fe_8e84_7411_58f9, 0x0000_0000_1411_7288,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x1ad2_ff13_84d7_8fbf, 0x04c7_9459_31b0_b1a0, 0xc7e6_af31_5c1d_429c, 0x4386_488a_bac5_b865,
                0xcdb9_98c5_4960_a95f, 0xd810_5c75_2901_9600, 0x0000_0000_39d5_7db8,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0xe151_401c_0c04_c1af, 0x0ed1_8d31_ef99_432c, 0x5e92_ec07_daef_016a, 0x4da4_c244_a9c2_f3c3,
                0xbaf0_52ec_e5bd_d569, 0xd11d_688f_e8a2_a05c, 0x0000_0000_1abb_f233,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0xc89d_8fda_4bc8_27f5, 0xe5da_79cc_24a0_3329, 0xa295_256d_91ae_d49e, 0x06ae_0f2e_299f_6063,
                0x0e52_f9a3_d765_8734, 0x776d_d9cb_6243_72e5, 0x0000_0000_309b_ee55,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x8bf0_58fb_921c_bbae, 0xc994_079e_90d1_6b47, 0x064a_85ec_9dbc_c2fb, 0xd78d_f8f2_4c86_9be7,
                0xfab8_da95_3a6b_d80e, 0x4607_764d_07d8_3c01, 0x0000_0000_38c2_e32d,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x41ea_1594_6ff8_f6d1, 0x7d17_359d_001a_1914, 0xa3be_2b8e_70a8_85e4, 0x878e_c828_3847_9415,
                0x655b_b61c_7d76_f43f, 0x35e9_107c_70bb_a9ef, 0x0000_0000_2c8d_7d6e,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x74da_50f4_7b44_8a59, 0xb9ab_dac4_4bba_d549, 0xeb89_7973_70c9_b636, 0x178b_8fa6_3776_c8f5,
                0xba8c_9903_695b_9739, 0x3072_f7d4_02c4_0192, 0x0000_0000_1238_2c65,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x507a_1c51_0c20_0c50, 0x4b84_46e0_d231_cd8c, 0xf161_01bb_b7e9_999d, 0xf811_910b_a73f_ecf0,
                0x180a_691d_253a_095e, 0x2643_9ccf_ae57_3496, 0x0000_0000_2915_b01a,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0xd8c1_ce8b_a662_933c, 0x00d2_9a75_a37f_0e54, 0x97e7_1e8e_33f6_5faf, 0x29e6_5728_0ae3_36d8,
                0xdc7b_ca40_739a_494f, 0x1b2c_8b31_68e0_1b83, 0x0000_0000_15ec_733c,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0xeaf9_0e0b_054d_4ea1, 0x56ef_e826_4455_6680, 0x8c2c_e63e_cd2e_a1e2, 0x7f9d_9fcd_91f0_2d01,
                0x08c7_d7e1_160f_0212, 0x7b7c_f09a_21b9_9778, 0x0000_0000_17aa_f28f,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x8c4b_c987_982f_fa45, 0xdb8d_0638_e942_a483, 0xdc4c_0199_ca36_4f78, 0xe8a5_c2cc_1847_2dc0,
                0x39ac_bdc4_1839_a385, 0x6846_3ae5_8e4a_8592, 0x0000_0000_03a9_0b30,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x64f6_5930_b5ed_c53e, 0x03b8_f6ef_5edf_834b, 0xef93_49ea_7e20_b176, 0xe856_dcae_7627_20f0,
                0xed62_43ef_d657_7678, 0xf715_afbc_20c7_a165, 0x0000_0000_2e77_e716,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x5c6f_34d5_9c30_af10, 0xf3d2_22a1_6769_297a, 0xa05f_9899_b934_e5a3, 0x6511_2d84_f1ac_60ca,
                0x8e49_2ba3_fa60_fd65, 0x44b9_c304_ca66_b546, 0x0000_0000_2bf2_3091,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x242a_a5b2_fbd5_ea72, 0x36db_91c6_4381_1442, 0xf697_d987_d9df_6bcb, 0xc431_443c_0ea6_38a5,
                0x7047_2ee5_d9dd_c9ec, 0xaecc_8559_828e_12c0, 0x0000_0000_06e5_07c8,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0xfa82_1a61_3ebd_e01b, 0xf275_837f_4f81_6203, 0x637f_4784_cfe5_b053, 0x4438_0211_c9ee_4e18,
                0xa86f_2e1d_9ec8_161c, 0xd478_d2f7_4b44_e57a, 0x0000_0000_1cd5_e18e,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0xc768_bfca_b234_bc7c, 0xf9c5_b479_52c2_ee49, 0xb699_918b_6c76_b728, 0x4bdf_522e_8ad8_183d,
                0xd005_702e_d4ae_f709, 0x01db_4327_72bf_1dd3, 0x0000_0000_1d25_68a8,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x04e1_5c55_e7d8_149a, 0x7807_9c4e_9908_cbb1, 0x6901_aba3_adac_d2e2, 0xa1c6_7414_e611_4132,
                0x2f9f_2e8a_2682_89e4, 0x4c3b_a58e_c426_269e, 0x0000_0000_1594_6638,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x6487_2157_2797_a36a, 0x82fa_03c1_8859_c0c1, 0xeb4d_f0f7_fa10_bfd4, 0x9beb_316b_f03e_c5bb,
                0x2359_39bd_3011_633d, 0xcfa5_96c8_07e9_2de2, 0x0000_0000_259e_80e7,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x73cb_1a5a_f1c0_ff9f, 0x1000_0328_0d6b_6256, 0x8037_113f_18fc_b82c, 0xc7c7_b32b_b236_d2ca,
                0x00dc_aae4_115d_30af, 0xa3d1_6dfb_91da_4f5e, 0x0000_0000_0d6b_04a3,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x8f19_4204_f65d_4426, 0x1d64_bc50_2489_58e7, 0x44d9_95ce_4da1_4b4c, 0x9fda_c660_d7de_dd22,
                0x05bb_8cd1_3947_7a0d, 0xd798_97a3_0338_bfe4, 0x0000_0000_09c7_ee1f,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0xc76a_1109_3c60_17e8, 0x9d7b_87b0_3444_1bc4, 0x5ae2_eeea_7ee9_c9b5, 0xb45a_be1e_8b21_2869,
                0x149c_d0aa_ed38_8044, 0xdb6f_e920_06dc_d2fe, 0x0000_0000_29a6_4de3,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x20a7_926e_180e_945c, 0x0ba8_43e2_8f5a_1803, 0x4621_d2a5_16a2_5a3f, 0x2339_51ca_ec1e_2dab,
                0xb01c_185c_129f_1a93, 0x6203_9f6f_00b8_e146, 0x0000_0000_2d07_de9a,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x1d51_46e8_b50e_44f5, 0xd3d1_cc29_e42a_e926, 0x655f_ba85_439e_af9a, 0x46ca_5f45_13fc_2ae9,
                0x4d53_d183_a385_e228, 0xd7e1_ab9f_59b3_6546, 0x0000_0000_0e82_ad56,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x7d85_05fa_3a69_48c1, 0xb080_704d_28d7_fcaa, 0xb528_b606_6acd_82a7, 0x6bba_510d_7572_c398,
                0x4403_5094_ffef_69ff, 0xad13_24c3_8441_6fa6, 0x0000_0000_1e58_f2ef,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x44fc_5c11_9c31_83d4, 0xae27_b6f5_d6d3_4fe0, 0x771c_3cde_f05b_e16b, 0x8bfc_43c2_d372_f78f,
                0x4849_b46d_3695_7389, 0x9585_89a1_1d97_de12, 0x0000_0000_1682_81bb,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x3888_76ea_909e_d01c, 0x5f53_ddfe_ec03_544a, 0xe1e7_e5be_d241_e59a, 0xc811_1ba8_903a_3edb,
                0xea96_cbd2_31c0_dcb3, 0xefc2_6c69_8c7e_6f14, 0x0000_0000_0b0e_0259,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x88c2_ebdd_11ff_c71f, 0x07c8_e547_e726_1de6, 0xd96b_e306_ac98_c4bf, 0xb15e_1960_3731_0171,
                0xb6e3_6607_76fa_450e, 0xa2c0_5866_209e_4a00, 0x0000_0000_37e6_dfd1,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x6dca_78c5_6da5_531b, 0x772c_ef9b_dce4_0d45, 0xcdb0_2325_b2c0_4d14, 0x9c0f_7b96_d798_8fbe,
                0xfbf1_7141_06ca_af97, 0xa1cc_4d0e_367c_a32b, 0x0000_0000_0b7c_63e1,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0xd5a0_2637_6926_7d42, 0x9290_32ad_c981_5be7, 0x41fd_c078_4ae5_bb2f, 0x8b87_a83e_d3af_9ef0,
                0x27d2_558c_2ecb_d723, 0xcd67_cc46_b4a4_c307, 0x0000_0000_233a_203c,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0xa09c_cff0_593b_de0d, 0x8d68_25b9_d98f_9706, 0x4732_5365_3865_68c8, 0xcd39_c540_5cc8_8e3f,
                0x888c_7bdd_3124_c079, 0x55ba_fc0c_2f1d_98c5, 0x0000_0000_23a7_a926,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x79f8_85ad_790c_5fcd, 0x6f07_8a07_bd6e_9b80, 0xdb3a_c47f_62be_f42c, 0x621f_3c13_e054_2a45,
                0xa737_8139_e2c3_26eb, 0xf904_8485_0766_1a86, 0x0000_0000_2add_93d3,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x61e2_3bd5_a21e_55e9, 0xd60a_e04a_3c0b_746b, 0x076b_73ed_ff99_8031, 0x02e6_54a1_abfc_c6a4,
                0x5791_ccc3_cdd0_804a, 0x1e2d_090a_78c8_f666, 0x0000_0000_2a0b_5fd7,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0xdbe8_6081_440f_bc35, 0xe728_040c_289d_0292, 0x6cf7_30fd_0cc8_d6c7, 0xb108_ed29_a5e5_2450,
                0xbbda_8efc_005d_8444, 0xd92a_c9ec_6ece_05e8, 0x0000_0000_2dde_0230,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0xe2b4_0e1c_41bf_3d93, 0x583e_3ad9_7d4a_bc53, 0xf344_178a_9001_0417, 0x8179_ded4_df75_0564,
                0x41ad_3c14_4fbe_9f03, 0xcb61_a335_eb80_7d36, 0x0000_0000_2fdc_d673,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x2665_ee50_716b_6009, 0x3463_5dd0_6232_a2ed, 0x0fed_3d2a_e74e_f999, 0x68a5_3c61_efc8_ca60,
                0xb623_26b6_9c5a_0883, 0x8c16_bf20_213b_b203, 0x0000_0000_06e8_aa46,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x5a6e_93f6_df03_172c, 0x1145_312a_54e8_29e5, 0xc990_dd8d_bfb7_bdfe, 0x9892_322a_3747_1c05,
                0xdb53_a801_4791_41d1, 0x3e0f_6882_9e29_7a97, 0x0000_0000_3009_bb67,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x0612_d888_462d_66a2, 0x5cbb_d79b_3968_35bb, 0x1915_a843_d292_8970, 0x8cdc_e917_cd0f_5443,
                0x03c9_d705_60f0_8ab9, 0x99b2_b7d5_17b9_47b9, 0x0000_0000_0ac1_0169,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x4955_0e45_c140_35b0, 0xaafc_c59c_5fe9_ac98, 0xf385_7553_fc85_60b4, 0x0481_2501_5dcd_8bba,
                0x8580_8600_5f81_d64d, 0x110f_dfcd_b5b2_33fc, 0x0000_0000_29ae_f712,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0xecbc_99c3_49f2_bd4e, 0xfacd_14ce_688b_1717, 0xaf04_4133_5b6a_db3c, 0x2dc7_d6cd_2535_8406,
                0x2c18_9115_7558_6f3f, 0x6623_7e8a_759a_26c6, 0x0000_0000_2e16_a87b,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x7315_6097_d84b_c756, 0x0a2c_8c49_dcac_3685, 0x37c5_1441_ca55_de6b, 0x5357_5d8f_d941_699d,
                0xad70_4363_a357_643f, 0xb581_8f57_787f_8b2d, 0x0000_0000_1d5f_7aa1,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x5b2c_1824_3b24_39d1, 0x970e_4747_6468_ed3f, 0x2e93_173d_eedc_e606, 0x85e5_2b9f_1c06_fc24,
                0x3a59_a765_5f31_936a, 0xebc7_6c11_a290_9863, 0x0000_0000_11c4_5092,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0xe73f_c62e_c299_9dec, 0xaf26_619a_47d5_6f18, 0x4d21_31d8_e124_0bda, 0xc8d4_92fc_ed3b_a437,
                0xd24d_dc0b_5a61_389b, 0xddcf_7bcf_6102_79ca, 0x0000_0000_14ff_b27b,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0xcc5f_30ec_2697_f987, 0x64e5_4bb2_2640_05c3, 0x9fd2_c741_f52e_3c6c, 0x2319_706f_f461_7917,
                0x1b15_8822_ca21_7a29, 0x3a0e_8ddc_d95c_95ce, 0x0000_0000_20d8_72fd,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0xfd7c_6cee_1bed_b920, 0xd99b_f7a7_e9ec_c4a6, 0x3655_a522_4e69_04a8, 0xe896_2c0a_c21a_cc3e,
                0x619c_7ab9_29a2_01b2, 0x867d_0194_cfca_2419, 0x0000_0000_1bc2_7578,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x2480_9166_2a12_ba3b, 0x79a0_eca7_0f64_4720, 0xc6c0_f984_833a_d60a, 0xb242_71a8_a844_c7c3,
                0x97fa_3131_859e_2c4a, 0xec48_3a1a_a9d8_7730, 0x0000_0000_0a2c_316a,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x1767_6c1a_cae4_4e3d, 0x0fea_f02f_b4d2_652d, 0xe4a4_5eb6_2a78_9987, 0x52f2_b933_7ef8_1505,
                0x3b0f_d8cf_d06d_4b36, 0xbd1d_4fcc_99d8_50db, 0x0000_0000_2374_b1b0,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0xf2b8_91e7_46f6_e8ad, 0x40cf_8d6f_eb30_895b, 0x21a9_690e_5a84_c319, 0xcee3_389e_8b0e_1fc0,
                0x1000_5ae9_8a02_e908, 0x18cd_6155_ee5f_253e, 0x0000_0000_2660_2e91,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0xe7e4_56d0_7d32_3d3b, 0xf0ab_2fec_8823_09b6, 0x1696_0aa9_40e4_9e44, 0x66b6_b0bc_8873_0c84,
                0xd657_9d8a_8b17_7a25, 0xce94_27d9_838c_7f4e, 0x0000_0000_12af_2045,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0xe997_f1e7_b257_e2f5, 0xf0f7_0551_5695_e2d7, 0x05ac_5061_3a48_7dbe, 0x3278_31ce_355c_26e5,
                0xb39a_9c34_cd8e_9aa2, 0x3840_9166_139b_4291, 0x0000_0000_08fd_4fba,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x28e3_e4f4_d4b4_4769, 0x435e_aabd_7860_4e15, 0xe793_a7d2_a189_124c, 0x9311_6664_97cc_98c1,
                0xb7c2_390c_3552_d456, 0x74ff_de06_1691_59a2, 0x0000_0000_048a_76c5,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x35d6_ae88_52a2_7821, 0xcc9d_1280_4eb9_4cc7, 0x26df_7ad1_c531_ed75, 0xbeea_1238_b6da_ed5b,
                0x05fb_9e1c_e4ab_94f5, 0x363a_099f_ec7d_915f, 0x0000_0000_1621_43fb,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0xf3c4_605e_9c02_adb1, 0x402b_bcef_05de_78d8, 0x5a07_6eb3_1cd6_43a1, 0xa1f1_f352_70de_f815,
                0x2b03_3fde_75d2_e2a6, 0x77cd_2a11_c300_5ede, 0x0000_0000_13fc_d918,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0xc3b2_b2c2_b66f_6604, 0x4e79_0f69_8d0e_8947, 0xa2e1_12e5_e222_c71c, 0x2109_e071_a36f_efed,
                0xc4f7_311c_e616_bfa3, 0x4e5a_4130_340f_88e6, 0x0000_0000_31c0_e937,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x8e8f_998a_f5f4_57d0, 0x3b64_3e3d_00ac_e65e, 0x8106_d54c_47b8_c13e, 0x9e1c_927a_ad73_a051,
                0x1887_12e0_b3c0_d42c, 0x7980_bd6c_377e_9432, 0x0000_0000_17a7_dc0f,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x7357_3838_d478_19d3, 0xf67a_b22b_18f3_3002, 0xc400_fc7f_7766_983e, 0xb84c_ca17_507f_8632,
                0x9f79_a8b3_b130_21d5, 0x52d3_57b7_7a89_6e4c, 0x0000_0000_26d6_a326,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x5de7_23b0_0bfa_02c3, 0xbf15_e5f6_9938_db14, 0x6636_71b8_3395_04e0, 0xe43a_ff2b_96ab_f727,
                0xb2e6_82f0_cef9_f78e, 0xb7ef_f3c0_6e4a_f964, 0x0000_0000_0fec_6918,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0xc16c_f938_8e4c_163f, 0xba60_77df_8fb8_5bb4, 0xd285_fe67_604f_776d, 0xdc2e_1719_6f2d_6f0f,
                0xad84_5fbc_a3ce_d3ff, 0x2752_36df_f0e5_1092, 0x0000_0000_309b_50bf,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0xa45e_336d_3f66_9b53, 0xf0b6_89e0_cdeb_94fe, 0xa3fb_3076_cc14_cc12, 0x188d_52a3_3f0f_37d1,
                0x1989_f0a9_1504_f6db, 0xd9e3_ee9d_0735_3fff, 0x0000_0000_3f58_0ebb,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0xd6b6_45f3_e747_1330, 0x86a7_b818_fb5e_0bd2, 0xc243_121a_9b13_da5d, 0x309f_a53f_c4b4_bf61,
                0xbafc_6562_74ac_c0b2, 0x4a4d_b009_9d98_7d85, 0x0000_0000_24ed_ce45,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0xbab9_a4da_1a54_c866, 0x2816_9805_b858_9256, 0x5114_bbeb_6a60_5367, 0xd23b_13e3_0aa2_c5ed,
                0x35c3_bc31_d244_b1cf, 0x8497_a23c_2eae_a2f9, 0x0000_0000_0f18_d2af,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x5b3d_afd7_2a41_61ee, 0xf177_6645_0c2a_322d, 0x767c_4da7_e60e_284c, 0x7ed4_712d_c883_59e7,
                0x2437_1633_e782_63f0, 0x59f4_ed1c_f279_d4dc, 0x0000_0000_02bf_5b0e,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x22c8_b956_7a55_1818, 0x128c_a7ee_cd52_6b9c, 0x574f_920f_382f_5586, 0x4028_ef15_2a25_b3e0,
                0xa7c3_28c3_93d4_cee7, 0x3a6b_8f2d_67fb_6aa3, 0x0000_0000_2724_dd7a,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0xb0ce_861d_1c49_ab57, 0xcd40_9674_cc07_7aa1, 0x3d61_4e52_d6f6_09ca, 0x76c6_765f_18be_43f8,
                0x7545_a128_34c9_6ddc, 0x8e6f_d2a5_8c3e_1b67, 0x0000_0000_2705_e78b,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x9d1e_48be_5826_5096, 0x1ed8_9721_456f_a6ff, 0x8cf8_dca7_5cd2_4540, 0xdada_86f5_ea92_8e4e,
                0x069d_3a0c_65e8_558f, 0x6e0a_d0ec_7b3d_26cc, 0x0000_0000_2a07_cceb,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x533e_22fe_2af2_604d, 0x5852_b919_016c_f7ae, 0x2268_780e_1b6f_5f3f, 0x0b24_c44d_b3e2_dbb1,
                0x005a_bcf4_4afb_8f56, 0xc5a7_35b9_6725_712a, 0x0000_0000_16aa_9b0c,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x9654_0d51_9ff2_b250, 0xf9e8_a22f_f600_ba78, 0x207b_8592_966f_66c6, 0x902c_aea2_cc84_41a3,
                0x2628_e96e_3757_7bd2, 0x9899_0239_2a46_6ae6, 0x0000_0000_1cca_dfa6,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x93b9_e4e1_1b36_913d, 0xdc2a_a251_285d_b383, 0xed49_411e_56ee_7c67, 0x09a3_c110_fd27_42fa,
                0x4170_b2b0_3ca0_006d, 0x9684_9879_c399_7211, 0x0000_0000_229b_9411,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0xf55c_3630_5623_bace, 0x6b20_a001_1b73_c3d4, 0x5476_798d_509f_7028, 0xa2f7_ea70_62cb_77bd,
                0x59ee_1937_9fbb_8eb5, 0x4ec8_40f6_0054_54f6, 0x0000_0000_1f59_6a28,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x61b3_6c57_5455_3848, 0x25ad_76a2_46b3_afce, 0x0e67_fc7b_ee9c_a493, 0xc73b_10ce_add4_17bb,
                0xca77_cfe9_1ed8_51c9, 0xfd1d_477a_50e5_8c68, 0x0000_0000_0d81_eafa,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x469e_0678_a6e9_c0d4, 0x89e1_1183_05fe_81e2, 0x97b4_ad61_359f_518d, 0x9e01_e3ee_1204_04ef,
                0x04ad_2a0c_3e4a_68d7, 0x6ea8_528a_004f_3504, 0x0000_0000_1561_1b04,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0xfb45_f157_4d07_e6fc, 0x5f6c_a81b_a1d6_8887, 0x0f0b_6455_5d26_4d46, 0x64d5_7858_a20f_a625,
                0x340c_e1f4_c79a_e589, 0xadf7_8556_234e_782d, 0x0000_0000_2e28_c836,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x4b92_b3d6_b18f_5110, 0x9954_af20_bd22_0dd9, 0xffa1_2222_a130_a8ca, 0x30c5_6a68_e24d_91d8,
                0x8794_7904_d8c3_4620, 0x3176_79e5_eaca_1737, 0x0000_0000_203a_6cae,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x5bfb_9ef4_2a3e_e690, 0x6fdc_cec1_19e7_a823, 0x75f4_faa2_4a72_2455, 0x365b_e519_8884_4f54,
                0xd0a1_2138_04f6_d43b, 0x32a2_cc96_2ee9_f46a, 0x0000_0000_07ff_76ff,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x8bdd_d843_17e6_c2fa, 0x2519_adbf_5ea9_ab5e, 0x98a8_d122_ae3b_c671, 0xbcbe_9d46_4632_6c1c,
                0x1499_65a1_3ff2_3697, 0xe558_0cdc_1249_c99f, 0x0000_0000_208e_c83c,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0xaf33_273e_0cc5_e46f, 0x33c0_37c0_517c_8367, 0xc69e_b5c8_3523_d3ed, 0xa977_7ccc_e229_35fe,
                0x9ce3_9bbf_bd01_315c, 0x7680_a7d3_5a34_482e, 0x0000_0000_0595_7b42,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x39f7_2204_b1f3_ebb5, 0x686d_0dd4_3d82_d171, 0x0369_8677_f1a4_3a29, 0xebf6_7675_bd0e_0c5e,
                0xdd0c_166b_56a2_ef62, 0xcd44_8b36_eb25_bc06, 0x0000_0000_29a7_cf31,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x5c84_0ca8_b41f_ea93, 0x48ae_b64f_4c21_6d9c, 0xe27c_1239_30e0_bd41, 0x6679_56f0_da95_8958,
                0xac1b_3043_6ee6_853d, 0xef06_6cef_9739_b510, 0x0000_0000_1742_98a6,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0xde94_075f_592b_d2cd, 0x890c_3b6b_cfa5_6114, 0x1407_1225_be1d_0c53, 0xbe96_4f98_702f_188c,
                0xa910_9488_561f_46e7, 0x5218_59fb_8608_08cd, 0x0000_0000_014a_7e7f,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x0266_1556_595c_db92, 0x76c8_0fba_830d_3c99, 0x101f_2bb0_a122_1350, 0x405f_9eda_4e30_1dfa,
                0x3467_cd92_a75f_278f, 0x1d8c_b394_92bb_00cf, 0x0000_0000_393e_b746,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0xbc2c_0512_e710_2793, 0x706c_a070_bd90_6fef, 0xcb14_f460_8bd9_b176, 0x6ade_33e0_d86b_21af,
                0xb820_1985_c267_73cb, 0xb34a_cc23_c92c_4958, 0x0000_0000_007e_4627,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0xc554_d365_6c75_86dc, 0xf376_42c2_3164_98ed, 0x204c_bef0_0d16_2ae6, 0xf22a_0dcc_f996_c0a2,
                0x7d9c_a675_20be_4cd8, 0x5551_8bc7_fe22_e25b, 0x0000_0000_37f9_ab87,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x6748_a158_32e7_4950, 0x9af3_975e_943f_521e, 0x68fc_c997_cc53_ee72, 0x8586_94d6_ce62_eaad,
                0x65a1_4904_ad7a_c7d6, 0x3b7b_ef02_9fd3_0913, 0x0000_0000_3b78_85d3,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0xbfca_ea91_514c_2ef8, 0x3160_050b_1491_4422, 0xb8a4_a42c_cebc_4ec2, 0x818e_0002_3207_9412,
                0xc415_4ec8_0607_2e51, 0xeaf3_c8c2_ae10_d289, 0x0000_0000_0b9b_d8a7,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x9168_35ac_b277_33a9, 0xf9c1_18f9_5ae7_058e, 0xfbf5_4eb0_3407_f30d, 0x41ec_93bf_3909_0d44,
                0x4e86_78a3_3e01_ae53, 0x9381_7300_f24a_9024, 0x0000_0000_2368_58f7,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0xe90f_674b_d606_6c4a, 0x524f_a842_690f_42e4, 0x6b21_5214_4577_104d, 0x7680_a841_3ce8_2c82,
                0xfb96_0603_510a_6fa5, 0xc5a8_f17e_b4ee_ba94, 0x0000_0000_366e_b065,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0xef06_cc63_126c_c608, 0x8ad5_2934_e4fa_bf33, 0x56b4_d78b_df58_be77, 0x125d_9b72_3764_1a24,
                0x3fb0_f334_44fe_35f3, 0xccc3_5735_b789_b79c, 0x0000_0000_2562_9418,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x91f6_9752_b032_1479, 0xc4ed_b83e_81a6_df8b, 0x5251_28b1_6b44_b7de, 0xf32f_2f8b_5f42_0b20,
                0x5dc3_c7dd_475c_b3cc, 0x3d0a_6060_b56c_3063, 0x0000_0000_11f8_d323,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x055b_d294_2837_ffa0, 0x304c_b20f_5873_4538, 0x53b3_7fdf_985f_10c6, 0x8697_d82c_9d8b_eb4e,
                0x169a_cc3b_e41d_e4b4, 0x8f59_00d4_98e4_e6ae, 0x0000_0000_3c64_fb8f,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x5ca9_548c_2a31_d83f, 0xa152_f0f7_82e2_c32f, 0x8900_e786_0d63_bac1, 0xf1ad_f278_017c_ad66,
                0x2e44_eaa5_60f9_6686, 0xc528_9a1d_fefa_e25e, 0x0000_0000_081a_6859,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0xa60e_9d7f_ebe1_9748, 0xd5da_df61_5602_9f1f, 0x4e1c_461b_9530_b757, 0x7f0d_29bb_4520_e3b9,
                0x6307_fb68_3245_e71b, 0xea2e_bb10_38ce_585f, 0x0000_0000_059b_2821,
            ]),
        },
    ],
    [
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x3c87_231e_7cd8_aba6, 0xd449_2505_f17c_7139, 0x1eb4_e8a0_685d_b14e, 0xb855_b735_da58_101f,
                0xbec2_b457_48b0_a02c, 0x25ad_9275_e195_6263, 0x0000_0000_3e1d_f604,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x62d2_3276_f071_2e7d, 0xe85a_b772_792d_93ff, 0x698a_fe08_4c16_43ef, 0xd696_9dff_01be_9f5b,
                0xb6ef_42a3_1ccc_318b, 0x3c3b_0656_1f34_7cee, 0x0000_0000_3271_287a,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x2b6f_3254_8a47_4bb1, 0xb372_abec_5cef_797a, 0x16d9_2cff_d08e_0938, 0x5a3a_99c6_78d6_3227,
                0xfda6_9002_3e05_494c, 0xbde3_9af8_2948_c326, 0x0000_0000_1939_c92b,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x7b6b_cc10_75e5_8bc4, 0xf289_4cdd_32bc_983f, 0xbd1d_b8a3_736d_bf74, 0x9232_3da0_70a5_cd68,
                0xa2b7_b797_f37a_1dac, 0xb484_3454_f0fb_47e2, 0x0000_0000_3689_a68d,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0xeff4_335c_4750_0ca5, 0x3648_8b2f_1434_d04d, 0xf9c9_6605_bebe_dbb1, 0xe36b_34b2_18ef_df4f,
                0xa919_2191_ec45_b96d, 0xb863_2267_b932_ac32, 0x0000_0000_30dc_616c,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x1191_3422_7d2f_bc07, 0x3642_ea0a_a8d7_80a2, 0x35c4_13d8_24c8_bcac, 0xcad4_4dac_0868_d2c8,
                0x6f9c_0911_9c37_0aaa, 0x8186_04e9_e82e_55cc, 0x0000_0000_027f_0d9c,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x5565_935b_424b_72d4, 0x34f4_14db_cae1_01ad, 0xbe4c_267f_8abd_50d6, 0x2432_09f5_8fec_0015,
                0x5330_e04f_7231_f20d, 0x27c1_371d_d880_3673, 0x0000_0000_394d_a47f,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x2ea3_7321_add1_d6a8, 0xb945_4c34_9477_8ba8, 0x6a55_4fff_cd42_2228, 0xc878_f548_6cc6_4356,
                0x87c7_2535_c84b_f0dc, 0x9c94_3bc7_a712_4d94, 0x0000_0000_18c5_a126,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x6b52_4e66_8bbe_0c70, 0x2b4e_b386_b778_928b, 0x7d59_296d_0438_4300, 0x2d96_45fb_c5e1_7a01,
                0x60c8_4004_17ed_637b, 0xa1e7_d7d6_2d43_b6e7, 0x0000_0000_09ef_2aeb,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x640a_7cc4_25e2_d573, 0xf910_e9b7_88d7_4ee3, 0x99a2_e90e_329f_1214, 0xafca_c508_e2d4_160e,
                0x2d19_e320_3a40_6dc6, 0x189e_5c01_d4e4_291d, 0x0000_0000_1ef8_5ee1,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x323a_ad72_b279_c139, 0x3530_71fa_7b9e_d0aa, 0x0e75_2ae7_d720_2c60, 0xeb9b_c209_6462_bd8b,
                0xd64e_1dba_8d4d_5c1a, 0xd0d5_5ab5_eb3b_02ec, 0x0000_0000_3691_af8f,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x0102_2bc3_0bcd_245c, 0xa58d_b5df_1d5d_d37a, 0xd697_0739_7c95_2f50, 0x8e33_b8bd_022e_515e,
                0xe1db_b765_baee_fbac, 0x971f_c355_41de_0789, 0x0000_0000_2c3e_e6fe,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x3b1d_bbcc_3b53_71d1, 0x1c78_3253_38a2_43dd, 0x6ece_77f6_7139_33f1, 0x193e_8682_fbab_620a,
                0x4c35_0442_3c54_8b2b, 0xb008_4ad2_8f7e_9bb3, 0x0000_0000_3108_f04b,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0xc33d_273e_f6ce_5809, 0xa4de_92ad_f9b2_8adb, 0xe70e_e98c_5911_8f9f, 0xa312_98ba_b142_2f66,
                0x2182_ae04_16ca_7b91, 0x800f_20b0_4df3_badd, 0x0000_0000_3a22_524c,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x3289_97df_99f7_a3b3, 0x9c91_be96_8d98_0e23, 0x3fe9_ad90_d109_a686, 0x3d7b_a91e_2b9b_324b,
                0x174f_2028_287b_4ca0, 0x746b_0b5b_d093_0633, 0x0000_0000_36dc_def7,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x76d9_5432_c6fc_0e28, 0xcbe4_e5a3_4e9c_6576, 0x3dae_92b9_185a_3502, 0x09c4_c93a_3dd2_490b,
                0xf11a_0d7b_3646_2744, 0xb75f_b863_af1a_5e8a, 0x0000_0000_0657_8b25,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0xb43a_597f_4914_435c, 0xf13e_c978_b0c8_f522, 0x032b_d474_3e04_5b28, 0x03a1_f33c_6a9b_ff4e,
                0x89f0_b9d5_68c7_43fe, 0x0961_7e0a_5045_abc1, 0x0000_0000_2485_19ba,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x4297_3e27_58ef_ecb0, 0x1c83_d12a_87cd_b7ab, 0x796a_6c22_26b5_61d3, 0x4ee5_22c2_a34c_6bee,
                0x56fc_c2d8_edc1_a318, 0x353b_c76e_aec7_a1b5, 0x0000_0000_2f7c_660a,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x35ce_943e_432c_b463, 0x4961_b4e3_17c3_3f03, 0x2cc1_d1f3_9235_c3ef, 0x3089_aaf7_9019_66e8,
                0xb807_dc75_838a_4d8a, 0x2016_6d6a_d99e_fcc0, 0x0000_0000_2f0b_9463,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x8897_d85c_c3c6_28ba, 0x863d_dc5b_dd63_1862, 0x766f_6700_946c_1f17, 0x2963_85eb_1670_c4fa,
                0x9890_7431_ed87_6c34, 0x0f2e_5e77_bc1c_6274, 0x0000_0000_095b_d0f8,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x7ff3_9ed7_8fb8_940a, 0x59e7_6adf_4fc1_fca0, 0xc7c1_7b4b_512d_a39c, 0xac81_6d59_5a03_2b0f,
                0xb4d4_4aef_9370_009c, 0x221c_ea84_d14a_49e7, 0x0000_0000_19c2_ba27,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0xeb56_861a_aad5_924d, 0xd7a3_d07f_c3c1_d8e1, 0xecaa_0016_fa63_aac3, 0xf0c3_5e62_f16f_06c9,
                0x70e6_af14_d448_f47c, 0xa228_1a8e_9718_4b85, 0x0000_0000_2f6b_7c01,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x59cd_af2b_129b_8f93, 0x1e74_6014_041a_3163, 0x583e_4915_feb5_53f3, 0x933b_abed_a7a5_3a50,
                0xa30b_2caa_1976_134a, 0xeb81_c656_8faa_2f14, 0x0000_0000_102c_22fe,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x73c0_376f_b5bf_0a9c, 0xbc52_a50a_81a2_5f3b, 0x2a21_b6b6_8f6e_82ea, 0x0a6c_7f98_4886_e0ef,
                0xf9ad_dec3_d699_c238, 0xb9ec_1af6_5ec1_53c3, 0x0000_0000_2f2b_4492,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0xd8dd_c703_8001_cd50, 0xe844_7c51_6901_9f87, 0x9774_94d9_d9fb_08ee, 0xa0e1_e0ac_f48d_ea98,
                0x2997_8955_de1a_977c, 0xffd2_503c_b7c7_a8a7, 0x0000_0000_06b9_1791,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x89ec_659d_74fa_1736, 0x4842_8ed0_b4c5_cc76, 0x70d3_a3ac_05a3_70e2, 0x9456_0cdc_21c4_10dc,
                0x9882_af48_a467_e34f, 0xe06a_de1c_d8fa_7a23, 0x0000_0000_05f2_cacd,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0xc5e6_829b_9839_2d5a, 0xfa25_61f0_0390_d131, 0x52cd_c860_7f17_b93e, 0x8b86_3019_aafc_715f,
                0x13e8_c849_c5a7_e90f, 0x4dca_2bdf_31cc_c588, 0x0000_0000_1018_458c,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0xeba2_d747_64e8_4078, 0x512c_43a3_7d64_c57e, 0xd93a_d067_3c46_999a, 0x643c_34fb_863f_744c,
                0x037f_74e2_7434_7431, 0x0e13_7551_e392_724a, 0x0000_0000_3877_813c,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x3956_4a07_9f34_f3da, 0x6479_f41a_943f_3c0e, 0xe674_e7fd_9f12_1841, 0x45d9_ea76_2a5d_b52a,
                0x6e1f_4f35_2106_4177, 0x2f89_1679_7f13_f9f5, 0x0000_0000_0653_1201,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x281d_84eb_9ce4_d118, 0x9cc9_b8ad_8362_2e00, 0x5ebd_0b16_e731_3f8e, 0xcee9_22bf_b591_5895,
                0x7223_1a34_0a30_a502, 0x589c_6f0f_73ba_12ea, 0x0000_0000_1e13_1439,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x019b_dbf3_7716_6062, 0x8a8e_8d33_e8c3_b7ba, 0xdbdd_e447_fc4f_2563, 0xb849_cd31_63ce_dcb9,
                0x094a_c881_b9b5_646f, 0x29f8_1f3f_77de_e3f1, 0x0000_0000_1fc3_6fbe,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x52e4_eca2_4fc1_7406, 0xeda2_b193_11dd_a933, 0xcb73_54ad_ad06_c246, 0x94be_34e0_f83b_4d80,
                0xd16a_1c48_11fd_14ff, 0x55c3_ad13_d6c1_5d40, 0x0000_0000_3e0e_7ca3,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x1af1_e4e2_9e5c_247a, 0x83f1_8d78_2568_a215, 0xb47c_1b80_cd71_3613, 0xe4d2_c496_26d3_2ba9,
                0x3e79_48a4_5744_8256, 0xa270_7c29_4257_bedf, 0x0000_0000_1cbc_6370,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0xdb54_de11_c7f0_da5e, 0x334c_b54d_a233_7a6b, 0xe47c_ee82_75ea_dfbb, 0x3b0e_30c5_9d11_ede5,
                0x1a32_66a1_889a_f9a7, 0xa7e6_2c2e_5e6d_b5f4, 0x0000_0000_29fa_b70e,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x328f_91ce_7dba_3157, 0x1557_6faa_ca1f_3e6a, 0x6879_e3a4_2dad_b5c1, 0x4c4c_c32a_4b64_f6d2,
                0xf6ce_63e4_7b00_92a2, 0xded1_b1d3_b239_e786, 0x0000_0000_2c4d_9232,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0xfeed_dedf_056a_7ca6, 0x90db_b347_41d9_07cf, 0xdc57_d6bc_f459_9685, 0xa2ba_4a1f_9096_535f,
                0xf23c_00fc_a2f8_d48d, 0xcff9_e027_429c_0119, 0x0000_0000_0db4_2511,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x5216_d128_a6d9_d758, 0x4279_88f2_83d5_d9fb, 0xbf44_b364_c8e8_8a35, 0x8541_021e_621e_0c50,
                0x13b0_af13_126e_b558, 0x3d43_1a8a_cbde_5573, 0x0000_0000_0cdb_f678,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x4c1f_8f39_a625_a6b9, 0x98a8_a260_b2a2_1646, 0x5c02_e63a_d947_d217, 0xe0cf_cc13_ff61_5387,
                0xfbc5_e80d_3433_0634, 0x2726_c4a1_edb2_df70, 0x0000_0000_3a8a_d7e6,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x1739_71b3_2d9c_c110, 0xf07e_d602_ba04_fdb7, 0xb267_25fd_15d6_e066, 0xb0b6_4f05_09ea_e17d,
                0x20c5_3ae5_58bb_11b1, 0xe898_134a_4b6c_9bd3, 0x0000_0000_279e_804f,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0xa049_671d_d1c1_4a78, 0xe8b2_134f_47d0_83db, 0xc565_233f_ad5f_023a, 0x90fb_e7d8_1d86_456c,
                0x16dd_f919_9860_3a73, 0xc92e_3eba_e3b9_528e, 0x0000_0000_3456_efb2,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x5dba_74ba_4203_1d51, 0xa285_3899_1593_44ca, 0xb8ce_3584_a7e5_eff1, 0x45dd_7b16_5eb3_bc04,
                0x6af3_d4bb_767f_738a, 0xe08c_7158_d6d8_edc5, 0x0000_0000_33a0_a27a,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x36c3_3696_76f4_b411, 0xcaad_5e20_df06_8098, 0x208e_121b_a9f4_54b9, 0x24c7_d44f_6d33_0ee0,
                0xd58a_63c7_9ec5_c7ce, 0xe9aa_5771_c259_b53a, 0x0000_0000_0c81_02c6,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x8ef8_11b2_e4f6_452a, 0x192e_7cc7_ee75_01b1, 0x2801_844e_64f5_e07b, 0x7e3d_4e56_2667_2e80,
                0xebe5_7b18_a14b_f9d1, 0x2c96_2088_2c03_60f8, 0x0000_0000_0b11_c897,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x967d_522c_9987_3c2c, 0xde49_c2a5_1610_14ca, 0x6438_d63d_5b81_a3a2, 0xd96b_51a3_4090_07a6,
                0x1d37_331a_7d9c_c9c0, 0x56d5_ee32_0285_2926, 0x0000_0000_2533_2a64,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x0384_b9ef_1c93_7115, 0xa065_d6a7_7b4b_d0df, 0xf55b_fa3f_524d_29d1, 0xc1c5_a57d_6008_9a83,
                0xdbcf_24d9_196c_eacf, 0xe03e_085c_e1e5_79fa, 0x0000_0000_1303_b4e0,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x63e6_a980_561e_d040, 0xb9ba_9212_949c_5efe, 0x0534_7e99_2768_738e, 0x2240_2429_2a0a_58f7,
                0x9ad8_903a_8f8e_d232, 0xcfed_0bcd_38c3_2163, 0x0000_0000_31f4_4cb3,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x8093_8855_db4d_763b, 0x79a8_4080_5bcd_3c7b, 0x13f9_fe06_7f5d_e4ff, 0xb55e_5bb8_47a8_0f00,
                0x17a0_313f_0b9e_9df0, 0x45b9_814a_7c52_5cd8, 0x0000_0000_1643_2c7e,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0xa40d_f303_ea43_7cf8, 0x3de0_646e_05c9_9dc3, 0x5a18_284d_c1fa_e7b0, 0x9d40_8653_63a5_12b2,
                0x62de_dbcd_5f82_49d9, 0xd3da_d16e_6126_01da, 0x0000_0000_0a6e_5915,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0xe746_f041_c935_c03a, 0x3a33_1ae6_f57a_cfe0, 0xbad6_01ce_fd7c_faab, 0x7c81_80d2_22b4_a3cb,
                0xd861_2b9d_f145_713c, 0x36bb_efc4_8aa9_a47d, 0x0000_0000_398a_412d,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x204a_7878_290e_ed9f, 0x6507_cdb0_c814_410f, 0xb33c_f2b4_fa13_a039, 0xb867_af61_afec_4a8e,
                0xbc8b_07a6_e11b_fdb7, 0xa09e_7d60_690a_33d1, 0x0000_0000_0db0_97bb,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x3ea9_e5d6_735b_ffc3, 0xf44e_a22a_ceee_0c87, 0x78eb_a9ac_3535_f5ef, 0x2568_5b9a_7709_1a70,
                0x701a_3b54_da73_6d16, 0x18d2_f292_8bb0_3d9f, 0x0000_0000_30db_2432,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0xd56e_37b7_54a3_e942, 0x787c_b319_123a_c0d3, 0x00b6_6308_1a76_6c1c, 0xf0d6_1565_2353_ed72,
                0x2af7_a640_8b78_da2b, 0x228b_c839_b47b_f588, 0x0000_0000_28b7_fcd8,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0xe35a_1d3d_dcd5_9fec, 0xbf6e_c186_40b3_8737, 0x6273_3646_8078_4a85, 0x97e9_bec4_96f3_2e44,
                0x3a52_b258_f33e_8382, 0xe0d5_e929_b339_788e, 0x0000_0000_3e3c_c7f7,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x7e0b_595c_5e44_f545, 0x2b90_8ce6_dc62_313e, 0x83b1_1cd5_3e95_e76c, 0xd702_7686_3ead_f935,
                0x0c5e_cc4e_527e_edfa, 0x0476_1a2b_b57f_df09, 0x0000_0000_1628_860a,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0xc0ab_3e02_68ed_5b44, 0x99d6_0787_8b0f_60b1, 0x809a_bed8_593b_c385, 0x072e_25f1_b236_0969,
                0x627d_4b74_19cf_74da, 0x5bf6_70d1_89c6_4f1a, 0x0000_0000_1838_af9a,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x9a5a_1991_86ad_158d, 0x8982_c826_dfeb_a98c, 0xcd7a_8123_a0f5_61ff, 0xbca7_36d7_27fb_22d6,
                0xbf96_aa45_81cb_fb87, 0x715b_205f_28da_3720, 0x0000_0000_1bfd_55cf,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x1bbd_7c6d_11da_4c2d, 0x6aea_d5b7_bf23_9b62, 0x2338_086c_ae23_a8f6, 0x9824_771d_22fb_0587,
                0x2bf4_4a46_0eaf_f0a7, 0x880c_6eec_2665_5144, 0x0000_0000_3ae8_08ea,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x9da9_051e_9444_2626, 0x402a_cf36_624c_700c, 0x376b_92f5_2326_b181, 0x7a5d_9f3a_1586_57b9,
                0x6eb4_2d7a_d8cc_12ca, 0x2124_3022_1ec9_1b15, 0x0000_0000_2db7_51fe,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x2266_4558_4cbd_9ea8, 0xe9fe_8352_ad75_fb26, 0x8c93_5235_cbba_27b0, 0x4419_794d_51b0_3735,
                0xe3a7_c271_3b7d_87af, 0xbc6c_a2e4_41da_0815, 0x0000_0000_3bc4_53ec,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0xb52d_1c42_8d66_f5d9, 0x2a1e_4dce_1da3_ff6e, 0x0b60_0b0d_e5d5_0d8a, 0x7d51_c20c_b18f_5431,
                0x0e40_0b8b_a857_e145, 0x115d_8835_7681_d8cb, 0x0000_0000_3ea1_3517,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x80c3_1bf2_f314_5eac, 0xb361_977e_9777_1dbc, 0xb39f_005e_4f48_1f40, 0x51d2_6fdb_c88d_f73a,
                0x9039_e827_433e_0b61, 0x0ce4_39fc_0c8e_4a17, 0x0000_0000_34e5_b2f1,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x8c34_e184_793c_53eb, 0x2d27_be6e_70b8_4e21, 0xbb09_ddc3_3d03_f962, 0xf7f5_0f54_ba24_a2a6,
                0x8400_7b5e_4c5d_7cb5, 0xd171_e69d_4b00_6da8, 0x0000_0000_354a_5893,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0xd2b3_1d9a_1007_77c9, 0x854f_938c_40bf_9677, 0xcfeb_0fed_58e3_5d8f, 0xbafe_79cc_40a1_1f4d,
                0xb0cb_059b_2152_d7c5, 0x971f_3ab1_14a6_92b5, 0x0000_0000_2fe5_aa0f,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0xab59_68e6_c263_d030, 0x0578_630a_0036_63d9, 0x9537_79b5_2e1a_7929, 0xa18e_ab1c_8ea4_b42a,
                0x6377_454f_aa39_3557, 0x5f1d_fa92_4367_ae6d, 0x0000_0000_24f1_86b1,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0xbd9f_ad74_3d02_ff82, 0xb3b2_0565_9d54_9ef6, 0x8bbd_2a27_4afb_51a5, 0x6b2a_68f8_1519_99d3,
                0x1e4c_49d3_1aac_d010, 0x0e64_8c17_3020_e652, 0x0000_0000_1533_338b,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0xa82f_79ce_2da4_04a9, 0x4c74_8479_5a48_a896, 0xc21d_9ba1_a205_d9be, 0x1431_64c9_033d_9641,
                0x04f1_9067_d821_5fa9, 0x788b_e43c_526c_719a, 0x0000_0000_3b30_8771,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0xc93f_bc1a_afc5_3b9d, 0xb1b9_9723_34eb_3e68, 0xbf74_95e2_28e4_dc2a, 0x9704_8417_cff0_efa4,
                0x49e2_1586_a244_962c, 0x6769_6b39_c203_2010, 0x0000_0000_36fb_bd39,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x9325_acd9_7fad_0475, 0x1fa2_4f40_4e81_7e8d, 0xaba7_36d2_ab14_5afd, 0x96d5_d089_e50c_0882,
                0xee48_908d_0996_eabb, 0xa18a_4aa8_3c28_1729, 0x0000_0000_2eaf_7e30,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0xc785_e9fa_b5d7_fcd6, 0x0a7b_c833_5f9a_9efd, 0x4934_737f_827d_a255, 0x984a_b935_b0ec_8995,
                0xb13a_d9d8_cd41_b9cf, 0x0444_ebc9_599b_d12b, 0x0000_0000_062e_d422,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x111b_2d75_ab0c_01a8, 0xbb5b_4ebb_9668_867f, 0x29dc_61d7_3c56_3760, 0x7f11_b578_5975_3234,
                0xc0eb_26bb_48ca_5496, 0x1b23_cd6f_7c7f_bdbb, 0x0000_0000_0188_6087,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0xc229_c849_0a8f_b3fd, 0xced0_b97c_a855_ae4b, 0xa12d_cd2f_9862_66a6, 0x1dbc_36e7_a6f6_3138,
                0xc3c9_41d4_39c7_b632, 0x92bc_0fd7_28da_4c36, 0x0000_0000_1292_04f7,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x9956_469a_3c25_edc4, 0x0806_f12e_83e3_8138, 0x65a5_90bf_a425_ed22, 0xfcc4_1b89_738f_cf05,
                0x8a63_e0c4_4bfd_e579, 0x7833_6984_e931_5c59, 0x0000_0000_26e7_069c,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x0032_a944_d569_099d, 0x71cd_6e95_717e_1448, 0x20ba_6274_888b_b23f, 0x887d_4654_86eb_fff6,
                0x3634_0a28_c943_ea2d, 0x44d9_bc62_4fe8_7035, 0x0000_0000_19f3_572a,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0xefea_9c7d_f672_47ae, 0xdfd7_e72e_4632_b0cf, 0x1474_301e_3fb4_9eff, 0x45e9_600e_b056_62fb,
                0x2a92_b7db_8b86_2d1c, 0xc6af_94fc_fe3a_b77b, 0x0000_0000_1cfe_7262,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x2fea_65ec_babd_fd2e, 0xbf53_4ee2_954b_c4e3, 0xabb7_2492_23ea_1739, 0x2679_e944_6e17_b0ca,
                0x4def_6c33_46b5_2130, 0x1d2d_a8ae_4b56_aa02, 0x0000_0000_342e_c464,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x0714_5c0e_b168_b7e3, 0x3d51_f250_9b81_fc7d, 0x986d_cf3c_2cf5_7d15, 0xca2a_354c_d1eb_c65e,
                0x4b5e_7553_4d35_643b, 0x95d0_cfe7_d7e4_c15a, 0x0000_0000_0491_67b4,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x50b0_95ef_8c35_15b2, 0xd25f_bb74_68d7_053c, 0x939c_0301_444c_0838, 0x3988_5e7f_2675_1394,
                0x76d0_9e55_47b4_81fc, 0xe494_de0e_fbac_6960, 0x0000_0000_1b0d_6410,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x53c7_62a0_5e63_e032, 0x214b_b1b8_3bff_e83e, 0x733c_c672_d019_d79e, 0x35aa_5c10_4e9a_b00e,
                0xf68d_27c5_1675_94c7, 0x1c16_7f6b_aceb_fca3, 0x0000_0000_3491_e11d,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x8cb8_74cc_8b78_1383, 0x7daa_23b0_d2dd_5f1d, 0xdaea_eeb4_c16e_2c1e, 0x5f21_ab98_4425_f97b,
                0xf327_a3fc_61a3_0a70, 0xdba5_abd0_5b98_e7d9, 0x0000_0000_2835_2187,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0xc9e7_dbb7_edb9_1b59, 0xf578_d4a2_30d1_eb84, 0xaa77_f8b9_a904_8b4d, 0x89dc_b744_322e_bb9e,
                0xc90a_f7c7_b9be_5404, 0xc4ff_0014_c8c6_8eec, 0x0000_0000_26e5_f54c,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x3a8f_bc73_06f9_eb7f, 0x2b72_b2ec_1405_47ac, 0xcdfe_566b_c3f4_5e84, 0xa7f2_0d4a_7438_18f0,
                0xb600_3752_9c99_7a38, 0x5c54_d5bd_270b_2e1d, 0x0000_0000_0cdd_feb5,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0xa176_1056_3581_74f7, 0xcb23_27bf_62f8_26dd, 0x52dc_c743_b363_0faa, 0xca15_f5d4_00e3_e122,
                0xc7af_a713_4f04_2f8a, 0x5d2f_10b3_0c4d_855c, 0x0000_0000_1e9d_6b8c,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0xc576_d530_4a53_ca58, 0xe081_3e33_9410_09a9, 0xc6d9_646f_6fd2_f8ad, 0x78ba_d055_f413_f18f,
                0xd34e_5163_b77a_e971, 0x0386_909b_0533_97f5, 0x0000_0000_0051_2e51,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x3b64_7799_0b16_33b9, 0xab33_0698_a89b_28fc, 0x2eaf_0860_6083_a2f0, 0x35b4_ed99_dff9_7995,
                0x946c_c280_fe68_46d4, 0xc3a6_bf21_6b53_e14e, 0x0000_0000_20f4_ebea,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x331c_a2e2_23e3_4073, 0xa5fd_8771_e23e_1c94, 0x00d5_6af4_e2de_441e, 0x2ad5_1a33_7b66_87b4,
                0x6b39_df92_baf9_2602, 0x4423_e8b5_8e2e_3db2, 0x0000_0000_2626_26d9,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x3ce4_4c80_77ed_2205, 0x2029_85d6_27b8_f56d, 0x241e_d87b_4ace_1c49, 0x0bac_4bf5_681d_319b,
                0x90f0_2a3c_e184_0665, 0xf67e_fa6b_a341_a14a, 0x0000_0000_1511_1100,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0xe226_5ec9_6616_d9ec, 0x2941_c0bb_c3ff_0bbc, 0x04f2_d880_4d1c_bfad, 0xe049_684d_42c1_7bab,
                0x436f_d429_1469_c94c, 0xa8ce_4f0b_1b8f_b3dc, 0x0000_0000_2e6b_d340,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x4a7d_5bd6_034c_4699, 0xa68b_bf42_3d5e_09db, 0x576f_d3cc_7b9e_6b91, 0x42d5_bb79_097a_1bac,
                0x9b02_5e63_fcc8_3221, 0xab0d_c9c7_af9f_c656, 0x0000_0000_2ddc_b32b,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0xf98e_ebf3_b1a3_c965, 0x26df_4dee_dfb6_e004, 0x12f7_a87f_f51a_ddbf, 0xd8a5_0b5b_ac99_bc9d,
                0xd6a7_bdf0_779d_4e5a, 0x77b7_c573_f0d2_72fe, 0x0000_0000_2efc_e913,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x315c_0235_f4f5_a05a, 0x8523_229d_2460_06c7, 0x98bf_1242_3ef4_6460, 0x3df1_ee21_c5fc_1886,
                0x07ca_9ede_9211_94d4, 0x088e_4775_5db6_b7e0, 0x0000_0000_283a_b269,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x4e97_0b41_2f36_f496, 0x7cc7_bf0b_f5f2_b9a9, 0xa944_fd3d_e713_7da2, 0x187a_3aae_d350_c22a,
                0x6982_863a_8437_0c13, 0xc0fd_686f_bfc0_2cbc, 0x0000_0000_3525_c48a,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0xc746_b652_39cc_b9d2, 0x0299_ae16_671a_9c3b, 0xd5af_92c5_baef_ab04, 0x8f36_2dcc_8de7_7922,
                0x92e0_74ee_c5da_1b52, 0x4079_0a02_35e4_1616, 0x0000_0000_0bab_77e2,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0x5c47_76d4_43c9_4d73, 0x956c_dfdd_2062_01dd, 0x76f3_2693_e802_1078, 0x8a1a_f931_d5ee_bd85,
                0x78e3_2117_216c_6efc, 0x5c8c_56d8_eebc_1d35, 0x0000_0000_0d57_dfaa,
            ]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([
                0x0026_4e09_2f75_11e2, 0xa741_90b5_b27d_608e, 0xb467_3e90_db5f_e2e1, 0x51a1_0ce1_18f0_dad1,
                0x1094_2969_4311_f6aa, 0xf00c_5ecb_2255_1a17, 0x0000_0000_26e0_108b,
            ]),
            y_minus_x: FieldElement::from_limbs([
                0x2260_3695_391f_bb82, 0x4c4b_41e3_06cd_f274, 0xdd66_ec3c_1506_bfd7, 0x4e9b_65c2_2055_2751,
                0xce5d_c160_973c_ae08, 0xb9bd_1cc2_35a0_5e3e, 0x0000_0000_300b_39b0,
            ]),
            two_k_xy: FieldElement::from_limbs([
                0xff80_3cf5_17bc_a954, 0xcbeb_66df_92ca_1cd8, 0x1f56_3753_43a4_6d36, 0xab09_9915_14c1_c136,
                0x19be_ac84_7112_01b9, 0xce0e_861f_4a9c_a192, 0x0000_0000_27e8_4ecb,
            ]),
        },
    ],
];

// Entry i is [(2*i + 1)]G.
#[rustfmt::skip]
pub(super) static BASEPOINT_ODD: [AffineNiels; 64] = [
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0x3918_3b27_a63f_a358, 0xdc5f_4537_3ba1_5947, 0x374d_92d5_e2ea_4994, 0x698a_a76d_2589_f2af,
            0x5e02_9f03_aae4_d8c5, 0x26f2_58ae_2ae2_59cf, 0x0000_0000_1525_7d46,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0xa110_8f53_f9d4_1e72, 0x0aec_c6ab_9c72_10f2, 0x54d3_1d52_8d2e_31a7, 0xdc46_ccef_f1bb_5fa1,
            0x165a_7842_268f_8451, 0xf053_78c6_3234_ec02, 0x0000_0000_30ab_f716,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0xb937_a22f_ec53_1c62, 0xaf28_142e_b28a_f1b7, 0xe377_0870_aeef_8def, 0x4cde_397f_100c_1c68,
            0x2ae1_8a4f_5c67_393e, 0xb6f8_3d0a_6839_7c81, 0x0000_0000_2ce8_e088,
        ]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0x3994_eb3e_6b2e_d9c3, 0xe9d1_504f_d889_43e7, 0x8f9d_a4f4_14b9_79ff, 0x6f34_fc55_9546_ce14,
            0x1e64_cd85_9e1b_bfef, 0x82ee_8077_c0c7_15e9, 0x0000_0000_1fad_ab64,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0x65d6_f058_f692_3b50, 0xddb1_03de_fe06_f4ff, 0xe9f1_abb4_59e3_c44f, 0x6146_aae5_9555_f0cb,
            0x1028_ed4d_3986_1480, 0x0940_62c9_b739_6583, 0x0000_0000_04ea_bedd,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0xdd59_5ae9_753f_868d, 0x4242_ab80_bfbe_960b, 0x080c_2cd6_e9f6_f0bd, 0x0bef_a29b_1117_4c30,
            0x179c_ddcd_675f_1d18, 0x9490_279d_6f27_48d2, 0x0000_0000_02bb_37bf,
        ]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0xc236_f8b2_b18a_3181, 0x3fa7_23af_1d8c_46f0, 0x541d_2811_60b2_e40f, 0x334b_b15d_c672_7885,
            0x8381_2e93_b2af_15d2, 0x33db_4ead_90ab_7e14, 0x0000_0000_31ec_287d,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0x3573_20a2_6348_6fa0, 0x5013_c91b_d33e_d7f9, 0x2d94_f3c3_1911_98ed, 0xa086_7338_8aa1_d88e,
            0x934b_ed6d_a874_2adc, 0xd22b_1f47_a485_8fec, 0x0000_0000_0a3f_2687,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0x091a_fc43_72da_7682, 0x3ce6_9006_9729_66a5, 0x671f_b00a_2f2c_a7eb, 0x5897_c142_1fba_95f4,
            0x5d54_16e8_1879_37ea, 0x5105_0066_d473_eafd, 0x0000_0000_1d9e_38f8,
        ]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0x102e_1110_f2aa_d70b, 0xa238_0108_361d_fcdb, 0xc4b0_cc74_211c_a424, 0x82c1_ac7a_8319_8c7f,
            0x354e_1956_058c_925f, 0xbf9e_69e5_c8c1_08d1, 0x0000_0000_194d_22e5,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0xa70c_5ac4_aaee_276a, 0xf05a_20c4_b0fc_56ee, 0xc818_a3f5_5750_bb2f, 0x15a4_6610_3756_7c95,
            0x0d98_d3b1_0771_6681, 0x1fa5_36ce_5639_ba3d, 0x0000_0000_1ea4_29da,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0x68e9_910a_4f9b_b1c8, 0xe960_1c12_864d_7fd6, 0x8283_8cb9_b1c5_4eb2, 0xfd3d_30e1_255c_8865,
            0xd636_2c52_ab58_09e5, 0x8a20_6658_4ffe_9a6a, 0x0000_0000_1669_ad0d,
        ]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0x45f1_71f8_969e_31ba, 0x10e9_c31d_8cb3_9814, 0xd521_cbda_45d3_f6b5, 0xdbfe_397d_affd_5785,
            0xf839_3835_070d_e34a, 0x3840_ca74_aa41_894c, 0x0000_0000_35b6_dbb7,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0xbd27_26d4_5916_63f6, 0x0cfb_494d_c192_a1c5, 0x4a7c_a152_3143_f822, 0x5c2f_6ed9_bdb2_6451,
            0x40c2_00d6_9fa8_0f1b, 0x4ae8_26a7_4676_1d05, 0x0000_0000_131a_1f2e,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0xc26e_a271_cd1b_71a4, 0xf03c_c887_5374_7d1f, 0xe9c5_48d8_7aca_6ca2, 0xf0b4_1635_b86b_45e0,
            0x6815_a405_caa6_3135, 0xdb79_4b3e_277b_5324, 0x0000_0000_29c9_98fb,
        ]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0x5c8f_ded5_822f_35e3, 0x7cfa_9213_45ce_5df8, 0x5ce3_b911_f98b_16bb, 0x9266_9073_6fcf_cfeb,
            0x49ad_3acb_71a7_85ee, 0x6148_ccec_73ff_6051, 0x0000_0000_32d7_0a81,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0xd5a9_5c55_c34a_a8ea, 0xbf6d_6500_83bc_dd16, 0x3912_6b61_dc5c_7e5f, 0xb328_b94d_a25f_0d45,
            0x5d46_3009_3b08_4b07, 0xf026_3bb2_8aaa_1fdf, 0x0000_0000_192f_fc9a,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0x1a72_b553_1011_b8ca, 0x3fa5_3452_ad8a_0617, 0x0726_eee3_adc3_5fb3, 0x5243_f04d_c1e9_e14a,
            0xf7fb_a388_e454_a7c4, 0x5ed0_4eb0_145d_cd36, 0x0000_0000_2460_4cad,
        ]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0xc666_b1a2_bcb9_fbe5, 0xf2cb_a921_73aa_e9c1, 0xa299_0718_36d0_f241, 0x179a_ed17_1e49_c1f7,
            0x8a67_caef_1ff6_60cd, 0xb0c2_8030_ac6f_b76a, 0x0000_0000_04e3_8c0b,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0x0ea4_6679_890a_99ac, 0xb520_4914_799f_dadc, 0x23b8_9683_a35c_9454, 0x3143_3ec9_21f8_ce77,
            0x1425_61ec_89a6_d115, 0x0874_eae7_6aa2_a982, 0x0000_0000_0fef_4284,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0x950e_3fc3_8bc1_c640, 0x2eac_a7b3_4f54_5c18, 0x5bb1_8aca_2cca_7d50, 0xec90_bc77_ee4f_2d9c,
            0x00c0_ed8a_4a09_898e, 0x8ac9_f8f9_69e4_2e51, 0x0000_0000_081b_ce25,
        ]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0xa92a_aee3_405a_f013, 0xd0f1_d740_ad47_906d, 0x0d90_7720_cb1c_6283, 0x2cc0_ce28_b971_c21d,
            0x14c1_b919_58bf_a704, 0x1d7a_e66c_bbee_9100, 0x0000_0000_0397_fe81,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0x3f5a_46a9_129e_68de, 0x7a1e_50a1_52e2_91af, 0x71ad_8433_0b78_d684, 0xe8f8_ca24_4b8d_0fad,
            0x0755_810d_ec21_7f61, 0xc9ef_92b3_8b2a_ad29, 0x0000_0000_1008_f2a3,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0xe449_314c_046a_15b4, 0x66cf_304c_d5da_eeff, 0xbd2e_8c69_b9db_8fc1, 0xd5d7_f450_14dd_807a,
            0x144a_de4d_e59c_75b7, 0xd56d_0c54_b3e8_4695, 0x0000_0000_2965_eb10,
        ]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0x493a_acf8_5c1c_f810, 0x340b_cd77_f871_c95d, 0x6ec9_ad0d_1a09_952d, 0x58fe_7eed_a72c_e698,
            0x9d23_34d2_8e85_b2ea, 0x1eb8_e344_2ec8_e6f3, 0x0000_0000_12ef_6bae,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0x75d1_e504_9cbf_e0c3, 0x128d_657c_cf64_7ea5, 0xd840_972f_1e8f_b472, 0x3caa_106c_79bb_b4e5,
            0x173e_8703_e7fc_3a99, 0xd4df_ae14_ae0f_b364, 0x0000_0000_2013_385e,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0xa231_c6b0_7c2b_7bdc, 0x8ebf_15bc_ab75_3842, 0xaa05_19cf_7832_46cc, 0x042b_af87_1688_243c,
            0x398e_ee9c_84da_2160, 0x38e5_dcc7_9a95_e2e6, 0x0000_0000_36e8_91b1,
        ]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0x9206_6e85_8b62_08a1, 0xb63a_b72b_8dd1_f663, 0x36f8_8b3f_3c0c_752e, 0x0c0b_d1c6_c34e_1427,
            0x03c1_c33c_938f_05f0, 0x184e_402b_dd34_29e3, 0x0000_0000_383f_9b85,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0xe964_50d2_032d_cc5e, 0x8e88_7cc0_e684_e6cd, 0xdb0b_a7a6_1bf2_955c, 0x456a_6953_6aee_1af5,
            0x06d5_c2e6_46db_bef3, 0xaf38_dff7_2e29_d59f, 0x0000_0000_187e_15e9,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0x10b0_1822_5f36_8662, 0x6890_4f1d_7e84_8106, 0x3d0b_5b8d_e706_702f, 0x819b_5afd_c98f_87af,
            0xa001_56ff_23e2_1a81, 0xdfbe_e948_c5ea_867e, 0x0000_0000_3c73_a2e7,
        ]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0x1162_b09f_ef91_ebb9, 0xd95f_56f7_0240_69dc, 0xf361_220a_b784_e63a, 0xd7f0_6d9f_4f2b_fd1e,
            0xeebf_7eb2_80d0_150e, 0x0654_27bb_1a62_1ed6, 0x0000_0000_10b3_ecd8,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0x8b97_455b_969e_81dc, 0x0bc8_b360_15f5_04d5, 0x4b7f_779c_f344_6473, 0x1a08_235d_8d61_c6d5,
            0x7ec8_b670_5851_fcbb, 0x2172_0b4a_8fd8_acf2, 0x0000_0000_0c04_04d9,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0x14e3_f11d_abcb_88b5, 0x0851_164b_d8e6_0a50, 0xd561_5e9e_ee93_59e6, 0xcc70_a9fd_a84a_9119,
            0x30cc_4358_8ab0_a5a5, 0xabcb_1cda_3dc8_5bc3, 0x0000_0000_265b_401c,
        ]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0x01df_522d_f94e_4067, 0x0ef5_57c7_5481_ec54, 0xe940_0116_071e_5532, 0x8243_0cb6_5288_52d1,
            0xeb2a_6efa_3e7f_7d37, 0x1e76_69cb_cc40_5411, 0x0000_0000_342c_ab89,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0x536f_bd28_0945_3bbd, 0xc582_17f2_6204_dfe5, 0xd208_4bd8_d04d_17a9, 0xce68_2cfc_1c02_1e88,
            0x369e_3910_6415_171e, 0xbe1d_3e01_f1f6_c144, 0x0000_0000_18c4_9b8e,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0xd776_4979_df92_5860, 0x541b_546a_c4d3_c020, 0x7382_28cf_4c20_2995, 0x5d01_4c41_ab5b_5d69,
            0x758d_eccc_8466_fac6, 0x20b6_f033_8457_e451, 0x0000_0000_2181_ce84,
        ]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0xfbf8_d05b_71e2_2505, 0x2fdf_0873_0c85_ea95, 0xa459_4260_3f22_195e, 0x9cc7_47cb_f543_0dc9,
            0x9966_9c2a_c7b3_437d, 0xe010_317c_65ec_5a99, 0x0000_0000_0f10_9b25,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0xfc2e_6166_f759_49bd, 0x2a7b_c6bc_9b4d_be15, 0x9afa_b171_33bf_f82e, 0x04b9_1c50_e083_07a7,
            0x6b8b_b3be_36c6_064c, 0x449c_0774_a867_5886, 0x0000_0000_2ed9_a4a3,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0xc97f_78c2_a3ca_8e83, 0x2a85_0979_0e3c_eb04, 0x135d_4441_1962_dc12, 0x8a2e_471a_ede6_1f82,
            0x3528_d775_66ca_1519, 0xd6b8_69d1_acd1_6ad9, 0x0000_0000_3c35_3604,
        ]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0x888e_c411_8466_b241, 0x99df_320c_e596_ae31, 0x12a2_0f7a_77d7_ec30, 0xb40f_64fb_0590_30da,
            0xe763_601a_7354_636b, 0x12d6_5bf2_1fed_ab09, 0x0000_0000_19ee_2b89,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0x68c5_0157_4064_47c0, 0xfcfe_dd3e_8663_758e, 0x2c15_b3d0_ed13_8536, 0xd736_a061_26a3_abf7,
            0x80e3_c9b9_a6d0_b3bb, 0x44cc_ffe7_8979_652b, 0x0000_0000_2248_fddc,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0xf8e5_65ba_e759_1b4e, 0xbdad_f9fc_7305_fc98, 0xb803_dce8_60fc_8e98, 0x2eb4_9538_8a16_5329,
            0x77d6_7674_bddf_89df, 0xe337_3613_e5c7_4d05, 0x0000_0000_042f_8388,
        ]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0xb917_fe6c_e871_9935, 0x5272_3a42_234b_db8d, 0x3687_d197_7e0a_ae09, 0x6452_d484_c636_68de,
            0x3420_727b_7eb7_8609, 0x1b42_16dc_e998_8cd4, 0x0000_0000_3eee_a9bc,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0xaaef_a53c_b5b2_c76b, 0x4388_7370_6882_7d50, 0x7475_dc78_0571_0343, 0x4311_ad68_6abd_2297,
            0x7ed9_96a9_11e9_7f21, 0xaf21_12de_cd5a_2e35, 0x0000_0000_20e0_3334,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0xb5cf_56cc_25f8_3ed9, 0x6646_8fb8_ed77_485e, 0x253d_b134_6eac_eca4, 0xf96c_f95a_f31f_6a90,
            0xeea2_b0d0_f878_2d10, 0x7594_922d_4363_54d3, 0x0000_0000_2be9_c24c,
        ]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0xb2c0_cb67_78f5_bd63, 0xd9bb_02f9_3aca_4126, 0xe114_6fb7_614d_84c8, 0x0232_caf2_755d_6d64,
            0x0655_a6b0_e30d_8f66, 0x6d3e_9ea3_b711_dd2e, 0x0000_0000_296d_114e,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0x3299_5956_5b7a_8b7c, 0xaf80_ee9a_1dea_f3ac, 0xa0e0_7641_2b6c_6564, 0x6d97_f83b_2e3c_0dd2,
            0xd6c8_85a8_012f_1e55, 0xcd5e_e275_bd2d_ea98, 0x0000_0000_00d8_75a9,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0xe7f7_05b8_0882_a32b, 0x112e_6871_98fa_4733, 0xef5f_95e7_1fd7_a3ca, 0x8771_2bd3_f85e_7ab6,
            0x186f_c191_291f_69c2, 0x701b_f769_553b_2a37, 0x0000_0000_2eb2_f646,
        ]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0x9257_7b41_69af_7f0a, 0x153a_d11b_b601_23eb, 0xb7d4_7863_b833_4861, 0x071e_14e8_35e3_9abe,
            0xd35f_3d02_3ff8_9606, 0x0719_3508_71de_6399, 0x0000_0000_3169_4a93,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0xaae2_3136_fc90_048f, 0x0f8e_9024_e115_8aa2, 0x884a_66f4_bfdd_fe00, 0xb950_f44e_40f7_05d2,
            0x0f7c_d650_6fd5_b9eb, 0xd59c_bbf5_b768_1807, 0x0000_0000_1bc9_729d,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0x8b71_629f_1474_6e17, 0xe4b8_932e_6b50_5180, 0xfed9_1cce_1b78_e4c5, 0xba9b_0d8f_4437_f333,
            0x8287_3022_a32f_77ae, 0xd020_2ae1_8672_8260, 0x0000_0000_285d_9f49,
        ]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0xbe6a_0aa1_d0fc_5300, 0xdaa6_6fbe_cd96_7ada, 0x94ae_49a7_9212_d713, 0x978b_c704_b7e2_1195,
            0x3f8d_02df_5f62_1aba, 0x4a77_2be4_f353_a765, 0x0000_0000_0e99_f9c8,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0xeeb4_6d8e_562b_1c18, 0x8328_033f_fc59_80e3, 0x466e_b14c_485e_f99c, 0xcb76_bb23_b1fb_e8a6,
            0x9136_0eb7_d20d_48bf, 0x8102_1aba_1ff0_5603, 0x0000_0000_26ac_d934,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0xdc2b_0fac_0b00_9a05, 0x9c04_8b59_3427_849c, 0x7654_3824_80b1_e937, 0x9a07_0eaa_8ff3_3a74,
            0xf323_7590_24c9_7a45, 0x33e8_e21b_15d6_03c0, 0x0000_0000_10c3_5641,
        ]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0x1b57_dd0d_f82e_28b1, 0x5f4d_2f60_c602_61c5, 0x3804_bb4e_3864_5c6b, 0x35bd_2894_ca03_ca0d,
            0xee58_2e22_b3d0_3ecd, 0x1f32_3f55_1112_a825, 0x0000_0000_0a64_e1d2,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0xaf0a_a800_a263_9793, 0x6fb6_937d_6adf_dd1f, 0xb5c3_f850_d839_0dc3, 0xe868_c3c8_4e15_76da,
            0x055f_e2ba_9552_889e, 0x94cf_4020_61ef_6bdb, 0x0000_0000_32aa_f9f1,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0x6735_9aae_70ae_1e4c, 0x4683_73ec_59e5_4c61, 0x5b74_526b_fe6c_194d, 0xea90_a266_60c3_f2b9,
            0xb129_13e8_cfb9_6a57, 0xf900_bee9_b624_f6e7, 0x0000_0000_355e_f87d,
        ]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0x9ebf_cbd6_f265_fdee, 0x3fc8_527b_2033_f27d, 0x8107_8229_aa7f_d7ab, 0x18d1_3c89_59f8_ec37,
            0x9a6d_20b8_3e7c_24f5, 0xae6e_dfc5_a824_1482, 0x0000_0000_2a96_3db5,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0x8693_7ecd_d0a1_8272, 0x4a1f_fe1a_7f32_afea, 0x32ab_fcb2_10d5_6786, 0x153f_b77b_9ffc_6f21,
            0x05d1_ff39_b51a_5984, 0xf781_5b9a_498b_664b, 0x0000_0000_2ece_b056,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0x0444_a316_c576_c950, 0xf49b_2731_f63d_04f6, 0x2887_2b92_c2b7_8515, 0xd63e_8c49_e660_e2f9,
            0x5881_c2a4_4e1c_24dc, 0x152b_f1ce_bdc8_c38b, 0x0000_0000_0a8b_db9a,
        ]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0x9fa0_69ce_6753_a189, 0xd205_4b18_f72a_3a86, 0x47e0_ea9d_07d9_eff7, 0x6747_2619_ee52_bf02,
            0xdf70_224d_b2fd_0ba5, 0x7003_7e06_8466_19a8, 0x0000_0000_2334_663d,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0xb06d_7135_35cd_8cd6, 0x50a9_ef29_42ac_e1fe, 0x6ef9_923b_8acc_2d94, 0xdab2_7a12_da3c_dcba,
            0x2a40_96f1_a3b4_c4b5, 0x02b6_f1c7_1769_125e, 0x0000_0000_16c7_27d8,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0xfd1f_1a16_960c_e141, 0x76aa_8ec2_7cc0_3a4b, 0xbfe1_38fd_f2e8_0930, 0x8042_b32e_56f6_241e,
            0x9d9f_3dc5_fb48_1291, 0xf4cf_4d5d_e546_f1df, 0x0000_0000_2a09_e94b,
        ]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0xd61d_bdfd_d31b_bcf1, 0xc33c_af16_7ebf_16e0, 0x9592_77d5_4c00_dbad, 0x00c5_e077_dafa_758c,
            0xf86f_85b0_3d8d_1656, 0x2df9_2e72_9855_f63a, 0x0000_0000_3896_c292,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0xcb79_9be2_b4ff_e688, 0x05db_f58d_4086_6aa0, 0x33af_41cd_49ca_2ad3, 0x564b_af86_20f4_2d55,
            0x9984_f136_b268_c815, 0x4613_fecc_c863_fa86, 0x0000_0000_0c39_80e0,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0x890b_9296_8172_a4d7, 0x4814_42aa_10eb_e695, 0xf04c_6181_b8d6_8ca5, 0xef95_df8a_046f_3f6d,
            0xe062_fc0a_a472_fddf, 0x7143_b3c5_bd46_ee20, 0x0000_0000_17f7_6740,
        ]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0xb3f3_6d8c_6f93_dfef, 0xf068_7334_554e_856d, 0xed07_80cc_69af_93ad, 0x8014_80c9_2249_5093,
            0xe7d9_83b3_6241_3994, 0x56c2_279b_6517_2403, 0x0000_0000_1500_a4dd,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0xda42_5be5_ff80_93ee, 0x99dc_e087_5ba0_654a, 0xcb87_1787_2d08_84b4, 0xa40c_65aa_fa84_6780,
            0x9345_ef91_7a64_130b, 0x3cba_43d6_b394_b5ed, 0x0000_0000_25f7_66fa,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0xb67a_3cbc_d9a9_1e24, 0x0509_3cda_1cb4_b6aa, 0x1b5c_61ef_ee67_02ed, 0x54bd_31d8_3064_a9fd,
            0x77c2_81e2_15b7_75ca, 0xefba_3f37_6548_b93c, 0x0000_0000_22fb_6c64,
        ]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0xd364_701a_30dc_61ea, 0x96e2_db8f_d9fc_be92, 0x127b_ef7f_2ff2_dca5, 0x17c6_39d0_2b9a_0faa,
            0x5997_3912_79b9_ee1b, 0x5553_28d4_6c6b_ac8b, 0x0000_0000_0f9e_a9c1,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0xe058_db8d_20d0_313c, 0xce0b_ff2f_a8a8_16c1, 0x456d_54b9_417e_4d5f, 0x004e_8906_c3bb_7b78,
            0x92d0_a9ad_afca_92f8, 0x705a_3dfb_c38c_03d6, 0x0000_0000_269a_8d09,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0xba55_37a5_bbe4_44d6, 0x4d96_348a_1ab9_13d1, 0x4622_cfce_6c9b_3edc, 0x5d80_e1ba_03b0_26f4,
            0x8971_27fb_c607_b7ce, 0xb724_227f_39ad_facd, 0x0000_0000_1bab_6d84,
        ]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0x1151_29df_bc69_55ad, 0x08d6_4fac_1cd0_3d82, 0x303b_683d_3221_4f1e, 0x3d52_24b9_12e7_7515,
            0xfa6c_8c53_b093_517b, 0x2297_14ca_e902_5dcb, 0x0000_0000_1182_1557,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0x3219_b36c_fe48_efc5, 0x97ef_2294_5bc7_8fff, 0xa7e5_2ebb_8d71_4902, 0x18fc_8c2f_3afa_8a6e,
            0x3184_9eea_d0cd_0c90, 0x1146_9723_7f1c_af0d, 0x0000_0000_0a6c_8d47,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0xe786_db55_5df7_86a1, 0x3705_8adc_ea77_d33c, 0xefa2_6aed_107c_f777, 0xa51c_71f7_85b5_d9cf,
            0xec41_f4c2_fa92_eab2, 0x503d_3672_cf93_8b08, 0x0000_0000_1803_9d96,
        ]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0xd371_c09b_9d43_fdea, 0xad31_e773_91a0_b635, 0xedb2_0a50_678b_c458, 0x3582_49a0_e21d_1dac,
            0x93a2_0b0e_8dca_89d8, 0xc048_02f7_1979_0088, 0x0000_0000_3e94_83b4,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0xb986_01e1_ef39_dd40, 0x7904_2e0e_6c93_db6e, 0xfcc0_fc98_7983_96de, 0xa04e_9825_98d4_a10b,
            0xea31_1d4f_be64_3c5f, 0x9c0b_d519_5643_d805, 0x0000_0000_3a29_ddef,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0xa9af_436a_1753_e4f7, 0x56e5_ede3_0789_06a0, 0x6703_2fde_02c5_2339, 0x43be_7731_a159_8a12,
            0x9fb5_97c7_358d_23c0, 0xb3ce_0a9b_8844_16e2, 0x0000_0000_141d_0e1c,
        ]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0x241e_8472_b6fd_1091, 0x607b_7bd6_320f_4c18, 0xc36f_31ed_32ee_f15e, 0x1b0c_fe48_51db_0529,
            0x38e6_9dac_77bf_abbe, 0x8690_c29b_23c2_fe81, 0x0000_0000_3100_a3aa,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0x28b5_1bfd_7528_9834, 0xfd40_b4f4_eebd_fe06, 0x03dd_c1d9_bd9f_1137, 0xb25f_a014_f397_f2b4,
            0x9e78_c57f_fc7a_3b67, 0xe60a_e311_1220_c9a9, 0x0000_0000_18a2_b72d,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0xdf00_f017_ff4c_4b08, 0x0fb3_a406_b7a9_f11e, 0x481c_88b1_5316_5a28, 0x07da_f572_9d9c_63c0,
            0xe307_8a57_e1b4_d663, 0x49e4_af0c_7163_89c0, 0x0000_0000_36bc_4e84,
        ]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0xa251_60e4_7350_5879, 0x13eb_7a1d_6fb8_7fa6, 0x48e8_d51a_7ac8_8173, 0x3e55_f0fa_54d7_12d5,
            0x1d55_35f0_0512_8f2d, 0x49d9_6ac9_c813_a946, 0x0000_0000_32f9_6e58,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0xb8b2_c3fc_55ce_910e, 0x316e_e721_4522_d1d9, 0x82b8_0a40_ac69_129f, 0x245b_0df4_894f_a6fb,
            0xf18e_3c56_c5e9_1a43, 0xa3e5_939f_a05e_54e5, 0x0000_0000_292d_3ca7,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0x840d_fc68_bd11_52c2, 0x0379_04e9_bd33_c38b, 0xfd37_6419_fbeb_0201, 0xc141_4bcb_2311_3dcc,
            0x6bac_9309_4f9a_952f, 0xc815_7105_b5a4_b2e8, 0x0000_0000_1f33_4f59,
        ]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0x9d7e_b8e0_13d3_68e9, 0x19f6_d567_e782_4166, 0x9cf1_a062_22b3_cd72, 0xafac_cb64_8384_d456,
            0xb488_1d5a_579a_1cad, 0x09cf_efca_ee6b_6735, 0x0000_0000_3a21_4548,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0xc5e2_f4a9_f6d9_d824, 0xaa38_e0b5_4855_014a, 0x52a8_7a85_ae5c_8084, 0x6885_9525_2107_7688,
            0x0b8f_d9ba_c99c_d0bb, 0x5bcd_a8fc_9594_c4c2, 0x0000_0000_2f74_92b3,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0x4212_6b6d_adfb_5dc1, 0x0bf2_0021_34ac_d145, 0x2b38_87ef_170e_8f98, 0xedc1_e5b4_8f7f_7436,
            0x8aa0_539c_366d_99a4, 0x1ce1_84c6_ad6b_979e, 0x0000_0000_3b8b_ac4a,
        ]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0xb7b6_b3ad_ad98_9fe3, 0x5892_f045_4980_2025, 0xacc1_f9bc_658c_ecb0, 0x7dda_76a0_0a5d_93d0,
            0x081c_191a_2e7c_0b88, 0x3e38_f379_c406_aded, 0x0000_0000_164c_db0e,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0xeaa8_1505_349a_9bc7, 0x011d_3755_9615_e39d, 0x25db_509b_0b28_f85b, 0x361f_c9d0_56c6_e9e9,
            0xeb1c_fd0e_02b6_1726, 0xa236_7637_c29b_aff7, 0x0000_0000_2c8e_72e0,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0x9737_256a_f387_e837, 0x21cb_bda0_ec9e_08b8, 0xe009_07d9_55b7_f9bd, 0xd1a2_539f_6d81_f77a,
            0x3b8f_0fef_4733_d5d6, 0x119b_8aef_a624_a6a3, 0x0000_0000_1e25_b5a2,
        ]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0x2a86_6fc2_063b_a4bd, 0xdc02_e145_73de_2155, 0x4da0_3cdd_586f_f93e, 0x493d_3150_74e5_f77d,
            0xe7af_e252_eeaf_c0b9, 0x5e04_4360_98c2_5355, 0x0000_0000_2dc4_270d,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0x23d7_427d_e71c_5b3f, 0xad93_5646_102d_fe3f, 0x625d_75d6_db48_5289, 0xbe57_a4a1_4146_54f7,
            0xf36d_87bc_9810_d8a8, 0x2b06_6a50_1716_924a, 0x0000_0000_1a3e_c9f1,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0xb644_8d4f_21e6_f60b, 0xdac8_d00b_9833_4c57, 0x2f6a_b224_e80b_d4f2, 0x8c8f_59f1_9501_e3af,
            0xd646_c851_3726_3d2b, 0xf081_fcd5_6956_ada8, 0x0000_0000_21ee_a71b,
        ]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0xebcb_7660_7307_abb1, 0x7585_51c5_6652_ba7d, 0x25af_b8e7_6242_1f51, 0x4add_08a1_74d3_24e9,
            0x4f3f_61ac_2485_ed37, 0x9146_40e5_b146_e24d, 0x0000_0000_3fa1_e396,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0x3bde_3815_fb00_a54f, 0x5e1a_c07f_7ecc_394c, 0x39d3_eb1d_e93e_ff00, 0x968c_8c74_6305_7731,
            0xbd4b_07c0_7fd8_2d33, 0x96b4_a00b_6d8a_982c, 0x0000_0000_0e43_aa59,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0x80e7_5fd7_c2f3_eae0, 0xa11a_47b7_6144_367a, 0x23a4_636d_18dc_69b7, 0x80f6_3208_9b5b_8777,
            0x61fd_ea63_124b_b977, 0xc2a1_6fb8_7905_3289, 0x0000_0000_1470_8df3,
        ]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0x06db_82fb_6302_badb, 0xcf35_022f_3af2_8f8c, 0xe94c_d178_0b02_a685, 0x6056_c738_19bc_78d4,
            0x66ea_df7f_a0e4_3f4c, 0xb90f_7480_c5d8_6246, 0x0000_0000_108d_b33f,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0xc524_b558_1e40_44c7, 0x5581_1d0a_5fd0_e402, 0xb484_4f0b_0fe4_04c5, 0x8c84_97d7_96e1_2b30,
            0xb111_9428_d681_d749, 0xf3e2_7c3f_332e_742f, 0x0000_0000_2a55_e1fc,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0x837b_5fd0_6058_29e7, 0xb211_91f7_7b3d_8efb, 0xdc8c_e2db_996f_3989, 0xa025_7047_ffa5_5d8a,
            0x390b_5076_c657_5b53, 0x98c9_73b5_94ad_9d81, 0x0000_0000_0dc8_8e3a,
        ]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0xd08a_bd66_aa2d_aceb, 0x9bb5_be4f_c651_d7ac, 0x3e28_b3fc_1d44_8d5d, 0xa03b_b821_16e8_e605,
            0x3b4c_07a9_d383_02e4, 0x9d01_12c9_61c7_2264, 0x0000_0000_0992_336e,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0x71ff_eca0_8f42_d289, 0xa453_53ea_1302_d951, 0x6bd2_1a87_478d_8493, 0xbcfd_77b5_1e01_a616,
            0x0ed4_d99e_4869_18ae, 0x1969_9da1_6f4c_07bc, 0x0000_0000_14da_8435,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0xb0c0_c003_01e7_832f, 0xbde0_f28c_3f44_5127, 0x8a54_7d1c_7d6d_c0c0, 0xb92a_a664_fd30_38a8,
            0x2b17_08e6_5c86_5a3c, 0xb9f5_f49a_d32f_ea91, 0x0000_0000_0f06_57e6,
        ]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0x9b3e_5014_d42e_3d06, 0x70ad_57ba_31ce_8a45, 0xc5a8_9689_1b81_08aa, 0x7d0e_631c_1614_540a,
            0x1e2c_3cb9_9b50_84f8, 0x0341_76ef_4b70_7de9, 0x0000_0000_0ccd_0966,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0x75cc_da61_7015_bb94, 0xc80e_ec19_12ea_b907, 0x1972_e37a_31c7_9be0, 0x7fd6_5f08_d138_3d66,
            0x0c9d_8f05_f15a_1e24, 0x3125_e0fc_0507_bd5d, 0x0000_0000_353e_db86,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0xd32d_5dbd_ad33_6112, 0x2e31_de9d_8800_6099, 0xcb26_1989_fb43_ce21, 0x8276_5be6_d401_e9cd,
            0x099f_519e_e4e1_bca0, 0x38c2_7f1f_e684_905a, 0x0000_0000_3108_2c24,
        ]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0x401b_0c96_2a1b_a4d6, 0x78f3_0b7f_f5e7_8d7b, 0x036c_0733_2466_2133, 0x6892_c819_8c39_8904,
            0x269f_731e_8570_23a2, 0xa785_53dc_7efb_332f, 0x0000_0000_0e05_23a0,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0xc971_9c47_1ed0_1ec1, 0x84dd_7ee0_e7f3_312c, 0x2140_1fef_208b_d8e2, 0xa33c_9f19_35c5_6e92,
            0xfde6_5c02_46d5_a2c9, 0x8a1b_1efc_98ed_69c9, 0x0000_0000_3b57_18f9,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0x6299_5a61_c388_9cca, 0xdfbc_2f03_3627_7649, 0x054e_aee9_bfae_43df, 0xbc27_79da_5cad_416b,
            0x0163_20da_74d1_de16, 0xfc03_72bc_0ace_72e2, 0x0000_0000_0e60_5a6c,
        ]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0x9040_814e_29e9_588b, 0xb11a_af90_c050_1ec7, 0x20f9_3496_a98c_efc4, 0x4b5c_816d_0941_c44e,
            0x7023_ff5f_a098_7ee2, 0x530d_170d_6937_b3f6, 0x0000_0000_1397_e266,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0xde8b_be5a_8a4a_ec35, 0x9d8a_1c5b_1add_ac85, 0xe0f6_4228_8f08_0af8, 0xfeba_ea55_3993_dbd3,
            0x7e85_6230_077c_a27a, 0xe5a0_f70c_8226_fca1, 0x0000_0000_1050_ad6a,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0xf97d_a6d7_80bb_d2e5, 0xdf5a_1b26_4c45_5a37, 0x66f5_1eb3_0b31_babb, 0x0fe5_197b_802f_e444,
            0x2ddc_68ab_7c85_6293, 0x3780_39f4_5a22_a2bd, 0x0000_0000_3ad8_79dc,
        ]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0x9efd_117c_4ab0_34f5, 0x8804_50e6_3ec7_bedc, 0x65e4_bcc6_28c8_1570, 0xc726_0378_188f_8158,
            0xebfb_79c7_6d51_d70d, 0xc7e3_defe_51bd_8116, 0x0000_0000_2e42_800f,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0xee29_d110_737c_88f8, 0xbdc1_8754_05dd_1f3f, 0xe519_b5c5_f47b_5805, 0x85a2_47f6_eca6_ed30,
            0x8d34_8c2d_fc31_803e, 0x18bb_58bb_f0d0_36f8, 0x0000_0000_13ab_76cc,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0xa773_555f_efd2_a0d3, 0x826a_263c_8859_59d7, 0x2ef3_f1a8_eac3_0944, 0x784b_227f_8f44_027d,
            0xe9b0_350b_cf4f_71bd, 0xa5eb_3349_458b_90fb, 0x0000_0000_16c3_47d1,
        ]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0x75eb_6a44_58a5_7eb8, 0xa293_f9fc_e54a_e1de, 0xbeb5_d5f9_e291_5554, 0x859b_459a_75e4_c8fe,
            0x5b4a_99e1_156b_7a86, 0x2f8d_fa87_39cf_c66c, 0x0000_0000_22d8_c8fa,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0x79cc_c9d4_736f_81c3, 0x0f2b_1c77_9fbc_2cef, 0x51f2_ce52_c60f_423e, 0x0b36_fb63_acb3_0203,
            0x77cb_0c03_b52d_bb5d, 0x659b_b883_56b1_8db9, 0x0000_0000_08ad_f63d,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0xb400_0068_5955_4e26, 0x2e3a_9a30_7a09_8b02, 0xb8eb_4718_0464_3e84, 0xb399_0da0_933c_3199,
            0xc39c_a450_db8a_0f21, 0xf2a9_9f9f_b0e0_e174, 0x0000_0000_03d6_84f1,
        ]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0x1aec_7b2a_653d_4385, 0xed38_6fdd_3409_7c35, 0x3832_2504_16d3_5449, 0x77b4_59ba_cbdb_76f3,
            0x17d4_d010_469c_2b1f, 0x86d4_0170_bb25_8127, 0x0000_0000_3cf3_f5a2,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0x6efe_dbc3_1660_b0ef, 0xb9c1_b9fe_07c5_c15c, 0xbf71_270d_058e_ee5e, 0x25f5_9b36_a9fc_d68d,
            0xda2a_9d0a_87be_49da, 0x1873_3d66_6631_d4eb, 0x0000_0000_3c77_70df,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0x3ddf_b934_9259_5683, 0x2024_4705_2e39_62eb, 0xfe6d_c8b6_eb6d_9396, 0xf7f6_f01a_d8c5_5942,
            0x3b43_84a4_f4d5_c2a0, 0x7250_78b9_123a_2b49, 0x0000_0000_3adc_07d1,
        ]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0xdd1a_f1e6_709a_7e79, 0x2881_c5f4_a1e1_93c5, 0x93c9_a637_2caa_85c7, 0x9322_d568_9b7e_86a2,
            0xb3ac_4178_29fa_5f1e, 0x92e9_1224_21fe_28e6, 0x0000_0000_18fb_7d16,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0x95e2_4e5a_4d8b_98b6, 0x7e16_84e2_4416_8fd8, 0x3a24_59ac_39d2_14e5, 0x766d_d2df_c80b_3e70,
            0xc692_02cf_bd36_c751, 0xcaad_807a_6b87_bd9e, 0x0000_0000_268a_a0ab,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0x0e24_0c14_200f_8a1d, 0xe9ed_a575_5f2e_370b, 0x1755_2384_996b_03ef, 0xeee1_f2ed_e38b_b4e3,
            0x5dfe_c146_8391_f021, 0x7469_61fa_d811_89f1, 0x0000_0000_0a4a_00b4,
        ]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0xad46_e8a4_5c28_285c, 0x439e_47ba_74e2_59b2, 0x0043_3311_dd67_8238, 0x2375_7658_0360_a2ff,
            0xc4ae_57cd_9711_17cc, 0xc4a9_711b_312a_eb24, 0x0000_0000_1a43_6110,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0x859b_f69f_befa_a513, 0xfe9b_d217_dd97_3710, 0x9d22_40fc_f7ab_5c83, 0x67a5_3d3e_5270_25d2,
            0x80ca_7578_4137_e200, 0xe05f_2d74_1635_30a2, 0x0000_0000_3710_b2f5,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0x8acd_08cd_a805_e1ff, 0x448f_31a0_66ff_89b3, 0x62f1_63c3_87f1_225d, 0x1b9c_c579_2c81_64a3,
            0x0c24_6791_a2ae_3f09, 0xe35c_b919_2c41_8ea7, 0x0000_0000_0330_5263,
        ]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0x9904_8825_6a44_f7de, 0xa751_3394_d484_d981, 0x6f6b_9610_5041_a92b, 0xf6fb_a0c0_ab27_eefd,
            0xaf2e_ec71_8907_e610, 0x691e_7a20_6e81_7216, 0x0000_0000_2a3f_9817,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0x3b15_86bb_c937_c7b5, 0x5b22_3fb5_091b_23d1, 0xc44b_01e3_a4a3_5370, 0x5915_bc35_312e_cafa,
            0xcddd_0578_c7c3_12f8, 0x44cd_264d_29c1_c409, 0x0000_0000_3624_d82c,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0xc9e4_fec3_793a_7c20, 0xb906_1beb_64ba_89d4, 0xc697_c0e6_dbd9_d380, 0x403a_1c05_69fd_84d8,
            0x5361_a22d_d942_ac9a, 0x2f97_0988_1b2e_b1e1, 0x0000_0000_327a_127a,
        ]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0xdb90_06d9_7581_d111, 0x0e0b_a5a5_fa24_860a, 0x1b00_2b82_b47e_8467, 0x8399_ed18_c653_9ffb,
            0x4c72_2504_05d4_593e, 0xeb3a_8053_c183_9716, 0x0000_0000_2ca2_6076,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0xf388_e076_7c4d_b365, 0xf24c_2b06_c687_340c, 0x2c6b_7972_ec57_23db, 0x174d_fc7b_f88c_0cd8,
            0x11a3_0c35_de9e_806b, 0xb5be_bc84_d89e_e0f7, 0x0000_0000_3eca_105f,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0xcbb1_b6a9_c9e5_a242, 0xea6b_cb48_e2b4_c160, 0x6d62_ae8b_ce2e_9357, 0x928f_5144_c0ec_933c,
            0xe161_54c9_dc8b_fcd8, 0x6fea_fa95_de4a_4e04, 0x0000_0000_3ba2_e9ff,
        ]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0x0c4a_7350_281d_a668, 0x7ce2_310a_fa0c_0685, 0x1f95_d66d_3bf9_be7b, 0xbb1d_42fb_3524_d0b7,
            0x4ebf_c9f9_9d39_b58f, 0xc4f3_0d0e_954f_bce7, 0x0000_0000_0ed1_33cb,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0xe757_0516_1e44_2d81, 0xb5a7_2d75_bdd2_40f1, 0x2054_737b_1a93_bedd, 0x0505_46e8_5681_24c1,
            0x7374_a153_b212_4b13, 0xc760_ddea_8b61_4d74, 0x0000_0000_1110_c44b,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0xa33e_461e_b000_997e, 0x0ddc_e395_b67d_7183, 0x787f_4366_e4a5_a395, 0xf21f_b1b2_ed87_eec0,
            0x3b1e_82cf_302f_68f4, 0x75dd_c778_fdf5_5f11, 0x0000_0000_15a7_19fe,
        ]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0x6329_0b17_eed0_dc62, 0x358a_3e63_63df_1e68, 0x75db_6023_019e_701b, 0x66fb_7084_34ae_2938,
            0xe41f_dd2a_9a31_ff85, 0xe543_a550_2b2f_b53d, 0x0000_0000_0a6a_2b54,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0x626b_9f63_b552_ac0f, 0xe6bc_1334_ffa6_8e14, 0xc757_a36b_00ee_bb87, 0x264b_23d9_7969_cc8c,
            0x7a9e_ab14_6532_4298, 0x0343_7859_b5c0_33ca, 0x0000_0000_1018_1f26,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0x7fb5_8fe6_e0b8_660b, 0xc764_342b_e08d_89e9, 0xa095_993d_8048_33f2, 0xe431_6ddf_863d_c9df,
            0x9302_3463_482a_fbb1, 0xbfd4_cdf9_d970_912b, 0x0000_0000_1343_0693,
        ]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0xfd24_7c12_72ca_f5bb, 0xd7ec_ea44_b588_8051, 0x5d36_0354_68df_a9e9, 0x5241_a9d2_242c_c448,
            0x1569_9b28_481a_6b2e, 0xe761_d00a_8338_fa4f, 0x0000_0000_3ca5_cbfa,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0x5a8e_4ed9_836a_1fff, 0x8adb_e5a9_6b4c_ca7c, 0xcf8f_eb76_4e40_5d4b, 0xd32f_841e_9e55_b784,
            0x678e_33fb_01e3_0de3, 0x66ed_ce72_cb0b_9bbf, 0x0000_0000_0f4a_b829,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0xbf41_ba7b_ee76_5b60, 0xfdd7_8a38_76b1_bebb, 0x2ea9_3a19_7897_605f, 0xb46d_206f_f150_bdc9,
            0xecf8_cf5f_82e4_0000, 0x7379_fcc0_ab22_3e24, 0x0000_0000_0f9e_0d1f,
        ]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0x5754_3297_96ed_c1ce, 0xc027_cdf5_2a54_fcff, 0xb7cc_11cf_92ad_d613, 0x06fe_39b5_37b5_f8d2,
            0xf641_a10a_e039_265c, 0x7d3f_1612_ef82_7bae, 0x0000_0000_1c1b_e4da,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0xa29f_08f2_615a_30ed, 0x3dd0_ffe0_9ca6_78f6, 0x976b_4037_ee5d_087e, 0xab9c_b2e1_c961_1b62,
            0x3e87_00dd_d4ce_8f90, 0x2163_8e2f_b2bf_8550, 0x0000_0000_0b29_61bb,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0xd0d7_e17e_9dda_6b48, 0x9d26_3778_aa7d_ac36, 0xd91b_e8b7_6b12_6dcc, 0x815c_1c3b_8c95_4cf7,
            0x10ab_723e_458b_8589, 0x45cd_f295_e956_b90b, 0x0000_0000_1b4b_4f1c,
        ]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0x951b_16bf_06c0_afb9, 0x1beb_b7b7_6573_599f, 0xad57_c5e6_06eb_309b, 0xfcb2_36cf_9893_ec75,
            0xca91_0a9c_fcb6_f197, 0xd8c0_beba_b22b_d0c4, 0x0000_0000_1aec_0cec,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0x11d1_9e22_f432_5380, 0xc039_21ed_efb4_81dd, 0xffcb_a3e4_596d_d56b, 0x0d78_0808_58c0_b339,
            0x6651_e1d5_bc27_71ba, 0x4c52_b9be_bf0a_77a7, 0x0000_0000_0377_7901,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0x870d_18ba_0f52_ab6f, 0x51f0_468f_f3f1_db6b, 0xd133_fc6e_a3d4_aa25, 0xbbdd_63a4_f1fd_8c5a,
            0x00c7_9708_2834_ef5c, 0xc09a_73f3_e76b_0a7d, 0x0000_0000_1a82_c18d,
        ]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0x7d29_9c14_6c2d_ca38, 0x3a14_368c_8875_b4b9, 0xfd35_b815_28c4_287f, 0x7a66_2926_ff0b_7ea7,
            0xebe2_71db_3e80_79b9, 0x3804_68b0_7a20_8fd0, 0x0000_0000_3b69_d3de,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0x0cf2_e1bb_1c85_54aa, 0xa393_3b7c_4c4b_6f2c, 0x06b3_9e9e_30f4_1619, 0xcb55_73e2_538c_46e2,
            0x5d14_1e40_aeb0_5169, 0x2295_923f_0a2a_1c7d, 0x0000_0000_0335_8074,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0xd7d4_4a76_5b47_3c4f, 0x12e0_b2ff_ea85_fca6, 0xc957_d1a3_125d_c237, 0x7b5d_2680_514f_9d22,
            0x80c1_fc8d_1705_45ca, 0x561e_5aa4_86de_23f0, 0x0000_0000_236a_1022,
        ]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0x5bf3_7e0d_f1c8_4768, 0xb5dc_ef80_0175_93e0, 0x7b9a_3255_bd15_f06a, 0xc2b8_8af3_f6b8_2483,
            0xea21_7fa9_9ddb_c269, 0x0bc8_c6c0_be0c_6d02, 0x0000_0000_04c8_97e2,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0xb898_a985_647c_8a9c, 0x830b_615e_a672_4945, 0xe07f_cd89_7fc7_d081, 0xaa2d_b3bb_60ca_e9db,
            0xc6f4_d9af_66a4_81d2, 0xf278_970c_e622_5b05, 0x0000_0000_3a99_794f,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0xad8e_d335_62c7_e36a, 0xccee_7ff5_d291_ed40, 0xd59d_b6b6_0616_6445, 0x5c37_fd6b_8145_aa3b,
            0x4929_6ac8_cc54_37f2, 0x6f57_de05_8c2f_a404, 0x0000_0000_16b9_1003,
        ]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0x9065_f345_8477_eb30, 0xb49d_d00b_5469_9ae6, 0x7c35_1d2a_d57e_c993, 0x229d_06e2_f278_8d18,
            0x6670_2e1d_c5f2_0f7a, 0xbcd2_31b9_fc7c_678c, 0x0000_0000_091a_37e9,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0x724b_7cbc_de97_1e6c, 0xbbec_968a_04e4_f026, 0x1adc_c375_cc3e_a79f, 0x6b25_81aa_7b31_1e98,
            0xc3ab_bc18_6d1c_4b3a, 0x67b0_8143_dac3_25fc, 0x0000_0000_2395_45ca,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0xb315_cfc3_fc1d_ddab, 0x1403_cfa2_dcba_7720, 0xa8df_5fb1_7499_0f1b, 0x59f4_d102_7de0_562a,
            0x2e81_01d6_101c_92b9, 0xe849_6823_acf2_574e, 0x0000_0000_317b_c34f,
        ]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0x8930_8b10_0cc9_7f37, 0x0848_fb0e_71a9_9e33, 0x7a2e_a6b3_d1b9_27d0, 0x2695_7871_39ca_d077,
            0x628b_5fc7_0ba0_4384, 0x8514_97e3_6ec2_d5b9, 0x0000_0000_174b_5bfb,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0xdd1c_9bc1_08a2_8eb6, 0x2662_6a4e_6605_58e0, 0xc9e7_e80d_d495_41ed, 0x4a9f_fc0e_7906_270d,
            0xfe28_efb2_9f4a_9a17, 0xb1e9_9a10_a235_d73c, 0x0000_0000_2ef6_d71e,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0xd0fa_9f37_2f11_c946, 0x8bfb_2ceb_61d3_6c6a, 0x4146_de60_82ee_ca4c, 0xb63c_b848_45e2_470b,
            0x9978_7cea_7ef6_dd3c, 0x2590_4a87_fa0a_9525, 0x0000_0000_1259_673d,
        ]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0xaad1_9710_765b_d212, 0x7fce_f566_9f26_bac2, 0x38e9_e32f_2792_1d04, 0x9174_ebcb_c979_c99b,
            0xac0a_196a_1842_08a3, 0x3c31_6669_a833_c025, 0x0000_0000_21d1_1df9,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0x41f5_8898_bfaa_1fe8, 0xb55b_b623_7bea_5779, 0x1646_5f22_34c3_5cea, 0x7369_7e6f_dfe6_a399,
            0x3fa2_b518_1b8a_44ac, 0x394d_d4cf_b0d3_9274, 0x0000_0000_3cfa_66e5,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0xd18b_1d80_6be6_0b40, 0x38e8_cf35_26ab_3d94, 0xd7e9_5e4d_cac8_6098, 0x6f6a_68cd_3d4d_cf7f,
            0x07a6_23dd_d76b_7895, 0x492f_8a2b_701e_b316, 0x0000_0000_0dc9_fe90,
        ]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0xcf53_c891_592c_c0c8, 0xcc93_84dc_0d8d_1456, 0x5a47_6ddc_0d69_3504, 0x0875_d8e4_c7dc_faff,
            0xe3ec_2258_3e70_0d19, 0x5eb6_2baf_1091_7e94, 0x0000_0000_370b_41b5,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0xe294_5fc4_8fa7_9ab3, 0x0836_e066_d2da_c954, 0x89a8_c4f4_6a8f_6b97, 0xae1f_1004_bc3e_a2b0,
            0x5850_18f8_d108_1ce5, 0xf048_65e7_d969_f983, 0x0000_0000_320e_11ee,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0x952d_910e_d0cc_ed11, 0x5920_80d9_122b_47e0, 0x986e_21ee_9e78_b729, 0xdc5e_5554_9116_ee55,
            0xc1b0_8fec_3bed_6629, 0x7089_91da_43b5_00ec, 0x0000_0000_0f6b_0117,
        ]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0x9d33_913b_5906_c30c, 0x7c28_de34_7ae8_ead3, 0x0b56_0ae5_c4e1_83c7, 0x56f7_2d60_1494_b1d0,
            0x3bcd_f262_efe5_15b6, 0xb2c4_341a_a196_fa03, 0x0000_0000_3c00_3bb3,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0x4a66_053f_457b_d59c, 0x0296_9ad3_d42c_260f, 0x3f77_b12d_e16a_15b3, 0x3284_155e_a490_3603,
            0x80b4_f5f2_646b_c715, 0x629f_6bbf_f9ca_f1ad, 0x0000_0000_1211_e80d,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0x71ab_789b_8de4_a74a, 0x9f72_9fa9_7498_9fe1, 0x62e4_50e4_95ed_5238, 0xfc86_745b_2309_600d,
            0xde5a_f926_a01c_0976, 0xd34a_965d_66e7_1340, 0x0000_0000_1771_e4f9,
        ]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0xe1b0_9195_6972_3da4, 0x1f91_57d8_d809_5b6f, 0x908e_c5bb_d53b_0aa2, 0x311a_ea7e_1653_7eb5,
            0x418a_9c83_6e18_6c73, 0x4d3d_d37d_8ac6_644d, 0x0000_0000_39c4_d04b,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0xe5e8_e0f8_d2a3_6c15, 0xa6b7_2665_d1bd_fe85, 0xf7e4_c6a5_82b9_e83f, 0x4ca9_7b04_9bb2_889c,
            0x6864_da94_68e7_8f4f, 0xf79d_3b41_0d8d_ea2c, 0x0000_0000_177b_9513,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0x2219_a911_6f64_6fd5, 0x07ad_6bee_49e7_98db, 0x45f4_0d63_ef94_f6fc, 0xc716_d776_60de_2ec3,
            0x3297_14c9_2b98_a214, 0xbeb3_5d31_47d0_5581, 0x0000_0000_28bc_b09c,
        ]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0x7c0a_c645_b54c_dca7, 0xf50a_2beb_51fa_740d, 0xab72_1599_a5a9_dafc, 0x72c5_383e_17de_473d,
            0xad19_899c_89d9_0b37, 0x4f98_0bb2_b9ac_d460, 0x0000_0000_0902_25cf,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0x6a76_ab60_39e8_4de5, 0x7e54_c4b8_3e10_3f75, 0xdccb_1e0f_ca1f_970f, 0x97ca_e1a9_c139_b178,
            0x3775_c41c_7045_4c68, 0xa2a3_f0e2_9483_25a7, 0x0000_0000_2d6b_825b,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0x04f2_0209_dc61_3d52, 0x1317_aa7c_268b_ee29, 0xd419_0cfd_3250_4378, 0xc8c7_9881_d5b5_f8b3,
            0x994f_5ee4_9155_2e20, 0xcb0a_e0b1_59ab_5304, 0x0000_0000_303e_9d0f,
        ]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0xd664_b25a_ab26_82ac, 0xdf2d_fe64_3775_208e, 0xe51e_80ff_59f5_24ec, 0x0961_cc15_736a_e8bc,
            0x10fb_e69f_3d75_f0cd, 0x8097_a9f3_2670_6259, 0x0000_0000_2fe0_ccf5,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0xbbf8_bb67_17f2_eddc, 0x28af_b061_d5e0_2990, 0xad27_3133_52a5_42bc, 0xf10a_39c4_40d5_6d60,
            0x5a5b_07a1_5fce_0ef0, 0x814e_cb38_de9f_0173, 0x0000_0000_1c33_9fb0,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0x757a_19c9_0192_43e3, 0x6551_a86b_4fa0_2773, 0x799c_144e_35d5_7815, 0xdc7d_ea20_3f8d_c6b6,
            0xd4be_4f2a_6974_c77e, 0x3eff_0f09_2ba4_b7c0, 0x0000_0000_18bb_d251,
        ]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0x6854_4ed3_5640_ea72, 0x9781_b1a9_724c_f3ed, 0x1729_575c_a9c8_988f, 0x683d_a89a_aeca_2569,
            0xc79f_dd52_8ac8_2abe, 0x6f73_9196_ab82_8f6d, 0x0000_0000_35ab_b551,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0xf5a9_f5dc_3fec_9f4f, 0x5050_01fe_b6ee_4ad7, 0x80e2_d126_0cbc_6ebf, 0x6a54_e9c7_602d_56fe,
            0x802f_071d_443a_efce, 0x26be_c9a6_72bc_6c95, 0x0000_0000_0c1d_ed88,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0xd912_6432_444a_0586, 0x2908_3b97_7f52_688b, 0xeec8_1855_2dd4_50e8, 0xf4fb_619b_434e_670c,
            0x4016_7881_89e8_7f50, 0x72db_1f38_5634_bd81, 0x0000_0000_3e56_6c47,
        ]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0x206f_0627_00a1_b831, 0x7de7_c936_b926_8d3e, 0xb707_0b8d_68eb_033c, 0x0c9c_5916_a1c6_da4e,
            0x08a1_8030_9b2c_0d5c, 0x3d60_0c5d_5eb1_142f, 0x0000_0000_09ae_fbac,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0x21d7_30cd_8e03_d287, 0xd9c4_93c5_d140_8c49, 0xe3a3_dd33_e830_85b6, 0xa09b_c062_fc95_32ec,
            0xf3cc_fe70_5c00_98ee, 0xacc0_b49c_5531_09c6, 0x0000_0000_2034_457c,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0xd709_02b6_b8cb_0c82, 0x74f1_9a5f_81a9_cc86, 0xc4b7_b690_0789_4d39, 0xd7b3_912f_eedd_0d0e,
            0xf847_7236_e7d7_8c7d, 0x5d93_9e17_f3e5_48a9, 0x0000_0000_04c4_2d4b,
        ]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0x9400_6f4e_2ec0_c6a3, 0x07db_015b_ec58_9575, 0x0adf_db43_87d4_6594, 0x720c_2341_cd8f_4c48,
            0x801e_811b_c43b_900e, 0xf4a3_20f1_c465_91f7, 0x0000_0000_2d14_50bf,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0xfe06_0350_902d_10c3, 0x2c4a_ea0a_0445_2e6d, 0x5cff_66d9_16ad_ad07, 0xdef4_bb3f_1e4c_307b,
            0x049e_b24b_69fa_f97a, 0x912d_50a6_7395_488a, 0x0000_0000_2ed3_a65e,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0x74d9_6073_51d5_61b8, 0x66f6_de84_caee_e7f3, 0xc964_1ded_9bea_cedd, 0xd821_f6f6_1a52_92be,
            0x9684_db75_fc3d_1200, 0xb471_0493_d4c9_47c7, 0x0000_0000_0b8d_9a72,
        ]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0xf5f4_e03c_01a2_090c, 0x7cd2_d760_eed5_1351, 0x2601_31f2_395f_8866, 0xb921_cdf6_7952_de99,
            0x09ce_ad0c_0ba3_d70d, 0x1f37_5d11_7dbd_bab4, 0x0000_0000_0054_eeea,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0x0806_5a11_5d73_8479, 0xd77c_442f_b8f9_a76b, 0xa6af_8cbb_7b7f_1e2a, 0x77ee_af4b_a18a_39cd,
            0x0ae2_e9f6_4cdf_6e8f, 0xc610_60fe_b649_0441, 0x0000_0000_23bc_98c6,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0x578f_2da1_5c12_83db, 0x8720_884e_a381_7404, 0x9102_cd0d_bb4b_31e0, 0xa06d_4b33_f3c6_c999,
            0x0df7_8d57_479e_8ebb, 0xd724_2a7f_855b_d2ee, 0x0000_0000_23cc_c635,
        ]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([
            0x1467_c0e2_e550_a5f2, 0x733f_f253_b96c_d0b9, 0xea02_439c_980e_05f3, 0x76ea_e4eb_a6d9_3aba,
            0x092f_aadc_ceb4_4e8d, 0xbb4b_83f8_73c8_b526, 0x0000_0000_261e_9fdf,
        ]),
        y_minus_x: FieldElement::from_limbs([
            0xe343_afd4_58d9_5a1a, 0xacb2_8725_693a_c6d7, 0xc88b_bfa2_b859_45b7, 0x6f5e_ffaa_e422_a0e2,
            0xce66_5aa5_69cf_bf1b, 0xfae2_dad5_fc4d_58f0, 0x0000_0000_3d93_8c93,
        ]),
        two_k_xy: FieldElement::from_limbs([
            0xd6b1_49a1_dbba_3f67, 0xbb02_e78f_02ad_997b, 0xeb8c_6797_3835_9116, 0x8be8_0186_e85c_1dfc,
            0x0c6f_6905_7b55_1b9b, 0x3ca7_2354_bb8a_ef25, 0x0000_0000_3a24_e325,
        ]),
    },
];

// Width-5 nonadjacent form of the subgroup order. The leading digit is
// +1 at bit 412. Each pair gives the number of doublings to the next
// nonzero digit and the signed digit to add.
pub(super) const ORDER_CHAIN: [(u8, i8); 35] = [
    (210, -11),
    (5, -7),
    (5, 1),
    (6, 11),
    (5, 1),
    (5, -3),
    (5, -11),
    (5, -11),
    (6, 9),
    (5, -5),
    (7, -15),
    (5, -7),
    (6, 5),
    (6, -9),
    (6, 15),
    (6, -9),
    (7, 15),
    (5, -5),
    (6, 13),
    (6, 13),
    (6, 5),
    (7, -1),
    (9, 3),
    (7, 3),
    (5, -7),
    (5, 15),
    (5, 11),
    (6, -1),
    (5, 7),
    (5, 1),
    (5, -11),
    (13, 9),
    (5, -9),
    (7, -5),
    (5, 13),
];
