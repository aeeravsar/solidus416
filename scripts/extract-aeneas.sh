#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C

cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
check_only=0
if [[ "${1:-}" == "--check" ]]; then
  check_only=1
elif [[ $# -gt 0 ]]; then
  echo "Usage: $0 [--check]" >&2
  exit 2
fi
if [[ -n "${AENEAS_BIN:-}" ]]; then
  export PATH="$AENEAS_BIN:$PATH"
fi
if ! command -v charon >/dev/null 2>&1 || ! command -v aeneas >/dev/null 2>&1; then
  echo "ERROR: charon and aeneas must be on PATH (or set AENEAS_BIN)" >&2
  exit 1
fi

tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

extract_crate() {
  local crate=$1
  local lean_pkg=$2
  shift 2
  local roots=("$@")

  local args=()
  local rust_crate=${crate//-/_}
  if [[ "$crate" == solidus416-ifma ]]; then
    args+=(--opaque=solidus416_ifma::portable::simd)
  fi
  for root in "${roots[@]}"; do
    if [[ "$root" == "{impl "* ]]; then
      args+=("--start-from=$root")
    else
      args+=("--start-from=${rust_crate}::$root")
    fi
  done

  local llbc="$tmp/${rust_crate}_core.llbc"
  local out_dir="$tmp/lean/$lean_pkg"
  local dest_dir="verification/proofs/$lean_pkg"
  mkdir -p "$out_dir" "$dest_dir"

  echo "==> Extracting $crate cryptographic MIR with Charon"
  charon cargo --preset=aeneas --sysroot default "${args[@]}" \
    --opaque=subtle --opaque=zeroize \
    --include='core::option::_::copied' \
    --dest-file "$llbc" -- -p "$crate" --lib

  echo "==> Translating $crate MIR to Lean 4 with Aeneas"
  aeneas -backend lean -split-files -warnings-as-errors -no-progress-bar \
    -dest "$out_dir" "$llbc"

  for part in Types Funs; do
    local models="$dest_dir/${part}External.lean"
    local template="$out_dir/${part}External_Template.lean"
    if [[ -f "$template" && -f "$models" ]]; then
      local missing
      missing=$(comm -23 <(awk '/^axiom / {print $2}' "$template" | sort -u) \
        <(awk '/^(def|structure) / {print $2} /^noncomputable def / {print $3}' "$models" | sort -u))
      if [[ -n "$missing" ]]; then
        printf 'ERROR: unmodeled external declarations in %s/%s\n%s\n' "$lean_pkg" "$part" "$missing" >&2
        exit 1
      fi
    elif [[ -f "$template" ]]; then
      if [[ "$check_only" -eq 1 ]]; then
        echo "ERROR: missing external models in $models" >&2
        exit 1
      fi
      cp "$template" "$dest_dir/${part}External_Template.lean"
    fi
  done

  for part in Types Funs; do
    sed 's/[[:blank:]]*$//' "$out_dir/$part.lean" > "$out_dir/$part.norm.lean"
    if [[ "$check_only" -eq 1 ]]; then
      if ! diff -u "$dest_dir/$part.lean" "$out_dir/$part.norm.lean"; then
        echo "ERROR: committed $dest_dir/$part.lean is out of sync with Rust MIR" >&2
        exit 1
      fi
    else
      cp "$out_dir/$part.norm.lean" "$dest_dir/$part.lean"
    fi
  done

  if [[ "$check_only" -eq 1 ]]; then
    echo "==> Verified $dest_dir/{Types,Funs}.lean match fresh Rust MIR extraction"
  else
    echo "==> Updated $dest_dir/{Types,Funs}.lean"
  fi
}

solidus416_roots=(
  field::FieldElement::from_u64
  field::FieldElement::from_bytes_mod_p
  field::FieldElement::from_bytes_canonical
  field::FieldElement::subtract_modulus
  field::FieldElement::canonical
  field::FieldElement::to_bytes
  field::FieldElement::add
  field::FieldElement::sub
  field::FieldElement::neg
  field::FieldElement::double
  field::FieldElement::mul
  field::FieldElement::mul_four
  field::FieldElement::square
  field::FieldElement::square_four
  field::FieldElement::mul_small
  field::FieldElement::carry_reduce
  field::FieldElement::pow_p_minus_3_div_4
  field::FieldElement::square_n
  field::FieldElement::invert
  field::FieldElement::batch_invert
  field::FieldElement::sqrt_ratio_m1
  field::FieldElement::is_negative
  field::FieldElement::ct_abs
  field::FieldElement::is_zero
  '{impl subtle::ConstantTimeEq for solidus416::field::FieldElement}::ct_eq'
  '{impl subtle::ConditionallySelectable for solidus416::field::FieldElement}::conditional_select'

  scalar::Scalar::from_u64
  scalar::Scalar::MINUS_ONE
  scalar::Scalar::to_bytes
  scalar::Scalar::from_canonical_bytes
  scalar::Scalar::from_bytes_mod_order
  scalar::Scalar::from_bytes_mod_order_wide
  scalar::Scalar::add
  scalar::Scalar::sub
  scalar::Scalar::neg
  scalar::Scalar::mul
  scalar::Scalar::double
  scalar::Scalar::square
  scalar::Scalar::invert
  scalar::Scalar::batch_invert
  scalar::Scalar::is_zero
  scalar::Scalar::bit
  scalar::reduce_wide
  '{impl subtle::ConstantTimeEq for solidus416::scalar::Scalar}::ct_eq'
  '{impl subtle::ConditionallySelectable for solidus416::scalar::Scalar}::conditional_select'

  montgomery::ladder_step
  montgomery::X416_BASEPOINT_BYTES
  montgomery::x416
  montgomery::x416_base
  montgomery::diffie_hellman
  montgomery::ell2_decode
  montgomery::ell2_encode
  montgomery::ell2_encode_stealth
  montgomery::MontgomeryPoint::mul_clamped
  montgomery::MontgomeryPoint::mul_unclamped
  '{impl subtle::ConstantTimeEq for solidus416::montgomery::MontgomeryPoint}::ct_eq'
  '{impl subtle::ConditionallySelectable for solidus416::montgomery::MontgomeryPoint}::conditional_select'
  '{impl subtle::ConstantTimeEq for solidus416::montgomery::SharedSecret}::ct_eq'
  '{impl subtle::ConditionallySelectable for solidus416::montgomery::SharedSecret}::conditional_select'

  edwards::EdwardsPoint::from_affine
  edwards::EdwardsPoint::to_affine
  edwards::EdwardsPoint::to_montgomery_affine
  edwards::EdwardsPoint::add
  edwards::EdwardsPoint::sub
  edwards::EdwardsPoint::double
  '{impl core::ops::arith::Neg for solidus416::edwards::EdwardsPoint}::neg'
  '{impl core::ops::arith::Sub for solidus416::edwards::EdwardsPoint}::sub'
  edwards::EdwardsPoint::to_extended
  edwards::EdwardsPoint::from_extended
  edwards::EdwardsPoint::mul_scalar
  edwards::EdwardsPoint::mul_base
  edwards::EdwardsPoint::vartime_double_scalar_mul_basepoint
  edwards::EdwardsPoint::vartime_multiscalar_mul
  edwards::EdwardsPoint::mul_by_cofactor
  edwards::EdwardsPoint::is_torsion_free
  '{impl subtle::ConstantTimeEq for solidus416::edwards::EdwardsPoint}::ct_eq'
  '{impl subtle::ConditionallySelectable for solidus416::edwards::EdwardsPoint}::conditional_select'

  solidus::SolidusPoint::GENERATOR
  solidus::SolidusPoint::compress
  solidus::SolidusPoint::to_montgomery
  solidus::SolidusPoint::map
  solidus::SolidusPoint::from_uniform_bytes
  solidus::SolidusPoint::hash_to_group
  solidus::SolidusPoint::add
  solidus::SolidusPoint::sub
  solidus::SolidusPoint::double
  solidus::SolidusPoint::neg
  solidus::SolidusPoint::mul_scalar
  solidus::SolidusPoint::mul_base
  solidus::SolidusPoint::vartime_double_scalar_mul_basepoint
  solidus::SolidusPoint::vartime_multiscalar_mul
  '{impl subtle::ConstantTimeEq for solidus416::solidus::SolidusPoint}::ct_eq'
  '{impl subtle::ConditionallySelectable for solidus416::solidus::SolidusPoint}::conditional_select'
  '{impl zeroize::Zeroize for solidus416::solidus::SolidusPoint}::zeroize'
  solidus::CompressedSolidus::decompress
  '{impl subtle::ConstantTimeEq for solidus416::solidus::CompressedSolidus}::ct_eq'
  '{impl subtle::ConditionallySelectable for solidus416::solidus::CompressedSolidus}::conditional_select'

  shake256::keccak_f1600
  shake256::expand_message_xof
  shake256::Shake256::new
  '{impl core::default::Default for solidus416::shake256::Shake256}::default'
  shake256::Shake256::update
  shake256::Shake256::finalize_into

  sig::SigningKey::from_bytes
  sig::SigningKey::verifying_key
  sig::SigningKey::sign
  sig::SigningKey::sign_with_context
  sig::SigningKey::sign_hedged
  sig::SigningKey::sign_hedged_with_context
  sig::VerifyingKey::from_bytes
  sig::VerifyingKey::from_point
  sig::VerifyingKey::to_bytes
  sig::VerifyingKey::as_bytes
  sig::VerifyingKey::as_point
  sig::VerifyingKey::verify
  sig::VerifyingKey::verify_with_context
  edwards::PippengerAccumulator::new
  edwards::PippengerAccumulator::add_chunk
  edwards::PippengerAccumulator::finish
  sig::Signature::from_bytes
  sig::Signature::from_components
  sig::Signature::to_bytes
  sig::Signature::as_bytes
  sig::batch_entry_terms
  sig::half_agg_transcript
  sig::half_agg_transcript_entry
  sig::half_agg_weight
  sig::signature_commitment
  sig::signature_response
  sig::half_agg_entry_terms
)

liquidus416_roots=(
  field::FieldElement::from_u64
  field::FieldElement::SQRT_M1
  field::FieldElement::to_bytes
  field::FieldElement::from_bytes_canonical
  field::FieldElement::from_bytes_mod_p
  field::FieldElement::from_bytes_mod_p_wide
  field::FieldElement::add
  field::FieldElement::sub
  field::FieldElement::mul
  field::FieldElement::square
  field::FieldElement::mul_small
  field::FieldElement::neg
  field::FieldElement::double
  field::FieldElement::invert
  field::FieldElement::batch_invert
  field::FieldElement::is_zero
  field::FieldElement::is_negative
  field::FieldElement::ct_abs
  field::FieldElement::pow_p_minus_5_div_8
  field::FieldElement::sqrt_ratio_i
  '{impl subtle::ConstantTimeEq for liquidus416::field::FieldElement}::ct_eq'
  '{impl subtle::ConditionallySelectable for liquidus416::field::FieldElement}::conditional_select'

  scalar::Scalar::from_u64
  scalar::Scalar::MINUS_ONE
  scalar::Scalar::to_bytes
  scalar::Scalar::from_canonical_bytes
  scalar::Scalar::from_bytes_mod_order
  scalar::Scalar::from_bytes_mod_order_wide
  scalar::Scalar::add
  scalar::Scalar::sub
  scalar::Scalar::mul
  scalar::Scalar::double
  scalar::Scalar::square
  scalar::Scalar::neg
  scalar::Scalar::invert
  scalar::Scalar::batch_invert
  scalar::Scalar::is_zero
  scalar::Scalar::bit
  '{impl subtle::ConstantTimeEq for liquidus416::scalar::Scalar}::ct_eq'
  '{impl subtle::ConditionallySelectable for liquidus416::scalar::Scalar}::conditional_select'

  edwards::AffinePoint::IDENTITY
  edwards::AffinePoint::to_extended
  edwards::AffinePoint::compress
  edwards::ExtendedPoint::add
  edwards::ExtendedPoint::add_affine
  edwards::ExtendedPoint::double
  edwards::ExtendedPoint::neg
  edwards::ExtendedPoint::sub
  edwards::ExtendedPoint::mul_by_cofactor
  edwards::ExtendedPoint::is_torsion_free
  edwards::ExtendedPoint::mul_scalar
  edwards::ExtendedPoint::mul_base
  edwards::ExtendedPoint::vartime_double_scalar_mul_basepoint
  edwards::ExtendedPoint::vartime_multiscalar_mul
  edwards::ExtendedPoint::to_affine
  edwards::ExtendedPoint::compress
  edwards::ExtendedPoint::map_to_curve_elligator2
  edwards::CompressedPoint::decompress
  edwards::SubgroupPoint::from_bytes
  edwards::SubgroupPoint::to_bytes
  edwards::SubgroupPoint::compress
  edwards::SubgroupPoint::to_extended
  edwards::SubgroupPoint::to_affine
  edwards::SubgroupPoint::from_uniform_bytes
  edwards::SubgroupPoint::hash_to_curve
  edwards::SubgroupPoint::add
  edwards::SubgroupPoint::double
  edwards::SubgroupPoint::neg
  edwards::SubgroupPoint::sub
  edwards::SubgroupPoint::mul_base
  edwards::SubgroupPoint::mul_scalar
  edwards::SubgroupPoint::vartime_double_scalar_mul_basepoint
  edwards::SubgroupPoint::vartime_multiscalar_mul
  '{impl subtle::ConstantTimeEq for liquidus416::edwards::ExtendedPoint}::ct_eq'
  '{impl subtle::ConditionallySelectable for liquidus416::edwards::AffinePoint}::conditional_select'
  '{impl subtle::ConditionallySelectable for liquidus416::edwards::ExtendedPoint}::conditional_select'
  '{impl subtle::ConstantTimeEq for liquidus416::edwards::SubgroupPoint}::ct_eq'
  '{impl subtle::ConditionallySelectable for liquidus416::edwards::SubgroupPoint}::conditional_select'
  '{impl subtle::ConstantTimeEq for liquidus416::edwards::CompressedPoint}::ct_eq'
  '{impl subtle::ConditionallySelectable for liquidus416::edwards::CompressedPoint}::conditional_select'

  shake256::keccak_f1600
  shake256::expand_message_xof
  shake256::Shake256::new
  '{impl core::default::Default for liquidus416::shake256::Shake256}::default'
  shake256::Shake256::update
  shake256::Shake256::finalize_into
)

solidus416_ifma_roots=(
  field::Fe8::select
  field::Fe8::conditional_swap
  field::Fe4::invert
  field::Fe8::invert
  field::invert_limbs
  field::add_limbs
  field::sub_limbs
  field::mul_small_limbs
  field::select_limbs
  field::decode_limbs
  field::canonical_limbs
  field::encode_limbs
  montgomery::ladder_step
  montgomery::ladder
  montgomery::x416
  montgomery::x416_base
  montgomery::x416_batch8
  montgomery::x416_base_batch8
  edwards::EdwardsPoint::double
  edwards::EdwardsPoint::add
  edwards::EdwardsPoint::mul_scalar_bytes
  edwards::EdwardsPoint::mul_base_bytes
  edwards::EdwardsPoint::vartime_double_scalar_mul_basepoint_bytes
  edwards::EdwardsPoint::vartime_multiscalar_mul_bytes
  edwards::PippengerAccumulator::new
  edwards::PippengerAccumulator::add_chunk_bytes
  edwards::PippengerAccumulator::finish
  edwards::EdwardsPoint8::pack
  edwards::EdwardsPoint8::unpack
  edwards::EdwardsPoint8::double
  edwards::EdwardsPoint8::add
  edwards::EdwardsPoint8::mul_scalar_batch8_bytes
  edwards::EdwardsPoint8::mul_base_batch8_bytes
  edwards::mul_scalar_batch8_bytes
  edwards::mul_base_batch8_bytes
)
for type in Fe4 Fe8; do
  for method in pack pack_limbs unpack from_bytes_mod_p to_bytes add sub double neg \
    mul square mul_small carry_reduce_u64; do
    solidus416_ifma_roots+=("field::$type::$method")
  done
done

for i in "${!solidus416_ifma_roots[@]}"; do
  solidus416_ifma_roots[i]="portable::${solidus416_ifma_roots[i]}"
done

extract_crate solidus416 Solidus416Core "${solidus416_roots[@]}"
extract_crate liquidus416 Liquidus416Core "${liquidus416_roots[@]}"
extract_crate solidus416-ifma Solidus416IfmaCore "${solidus416_ifma_roots[@]}"
