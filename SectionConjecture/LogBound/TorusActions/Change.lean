import SectionConjecture.LogBound.TorusActions.Roots
import SectionConjecture.LogBound.TorusActions.Twist

/-!
# Change of markings on the path fibre of a torus

Use the specified roots in the convention of `eq:bothmark` and Addendum `prop:L202`.
-/

namespace SectionConjecture.LogBound.TorusActions

noncomputable section

open Marking PathCoordinates
open scoped Matrix

variable {K : Type} [Field K] {h n : ℕ} [NeZero n] {ζ : Kˣ}

variable {η : Kˣ} (hζ : IsPrimitiveRoot ζ n) (hη : IsPrimitiveRoot η n)
  (χ : (ZMod n)ˣ) (hχ : η = ζ ^ χ.val.val)

include hχ in
/-- The common generator change scales every cycle by χ. -/
theorem linear_change :
    linear (roots h hζ) (roots h hη) = Matrix.diagonal (fun _ => χ.val) := by
  apply Matrix.mulVec_injective
  funext z
  apply (roots h hζ).inj
  rw [linear_map]
  funext i
  change Additive.ofMul (η ^ (z i).val) =
    Additive.ofMul (ζ ^ ((Matrix.diagonal (fun _ => χ.val) *ᵥ z) i).val)
  rw [Matrix.mulVec_diagonal, hχ]
  have hh := (AddChar.zmodChar n hζ.pow_eq_one).map_nsmul_eq_pow (z i).val χ.val
  rw [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm] at hh
  exact congrArg Additive.ofMul hh.symm

variable {y : Points h K} {r r' : Points h K} (hr : n • r = y) (hr' : n • r' = y)
  (v : Records h n) (hv : ∀ i, (r' i).toMul = (r i).toMul * ζ ^ (v i).val)

include hv in
/-- Changing all marked roots in the original basis adds the
negative exponent to the path variables. -/
theorem shift_change : (marking hζ r hr).shift (marking hη r' hr') = -v := by
  apply (roots h hζ).inj
  have he := (marking hζ r hr).shift_eq (marking hη r' hr')
  change r' + (roots h hζ).map _ = r at he
  have hd : r' = r + (roots h hζ).map v :=
    funext fun i => congrArg Additive.ofMul (hv i)
  rw [map_neg]
  exact add_left_cancel (a := r') (he.trans (by rw [hd, add_neg_cancel_right]))

include hχ hv in
/-- The formula from the torus path fibre with all roots expressed
in the old generator. This is equality of substitution polynomials. -/
theorem coords :
    (marking hζ r hr).coords (marking hη r' hr') = toric χ.val v := by
  unfold Mark.coords
  change ShortTranslations.affine (linear (roots h hζ) (roots h hη)) _ = _
  rw [linear_change hζ hη χ hχ, shift_change hζ hη hr hr' v hv]
  funext i
  simp [ShortTranslations.affine, toric, sub_eq_add_neg]

end
end SectionConjecture.LogBound.TorusActions
