import Solidus416IfmaCore.FieldCodecProofs
import Solidus416IfmaCore.MontgomeryProofs
import Solidus416IfmaCore.EdwardsCombProofs
import Solidus416IfmaCore.EdwardsScalarProofs

/-! Lane-wise refinements of the extracted IFMA field and group operations. -/

namespace Solidus416IfmaCore.SoundnessContract

export FieldProofs (fe4_pack_limbs fe8_pack_limbs fe4_pack fe8_pack fe4_unpack fe8_unpack
  fe4_carry_reduce fe8_carry_reduce fe4_add fe8_add fe4_double fe8_double fe4_sub fe8_sub
  fe4_neg fe8_neg fe4_mul_small fe8_mul_small fe8_select fe8_select_fields fe8_conditional_swap
  fe8_swap_fields fe8_zero)

export FieldCodecProofs (decode_limbs canonical_limbs encode_limbs fe4_from_bytes fe8_from_bytes
  fe4_to_bytes fe8_to_bytes add_limbs sub_limbs mul_small_limbs select_limbs fe4_pack_limbs_field
  fe4_unpack_field fe8_pack_limbs_field fe8_unpack_field fe4_pack_field fe8_pack_field fe8_splat
  encode_limbs_value to_bytes)

export FieldArithmetic (final_carry_zero karatsuba_column_bounds)

export FieldProductProofs (fe4_mul fe4_square fe8_mul fe8_square)
export FieldInversionProofs (fe4_invert fe8_invert invert_limbs mul_limbs)

export MontgomeryProofs (clamp clamp_value batch_clamp basepoint_value
  ladder_step ladder x416 x416_base x416_batch8 x416_base_batch8
  x416_base_dispatch x416_base_batch8_dispatch x416_base_four_times_order to_montgomery_u_bytes
  to_montgomery_u_bytes_batch8)

export EdwardsProofs (edwards_double edwards_add edwards_add_niels edwards8_add_niels edwards_add_complete edwards_double_complete
  edwards8_pack edwards8_unpack edwards8_double edwards8_add edwards8_double_complete edwards8_add_complete)

export EdwardsBatchProofs (pack_model unpack_model)
export EdwardsCombProofs (basepoint_comb edwards_mul_base edwards8_mul_base edwards_mul_base_batch8)
export EdwardsScalarProofs (edwards_mul_scalar edwards8_mul_scalar edwards_mul_scalar_batch8)

end Solidus416IfmaCore.SoundnessContract
