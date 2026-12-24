import SectionConjecture.LogBound.TorusActions.Endpoint

/-!
# Cancelling middle torus frames

Read both relative changes with the same original generator, as in
Addendum `prop:L202`.
-/

namespace SectionConjecture.LogBound.TorusActions

noncomputable section

open PathCoordinates Marking

variable {K : Type} [Field K] {h n : ℕ} {Q : Type} {y : Q → Kˣ}

namespace Endpoint

variable (a b c : Endpoint n y) [NeZero n]

/-- Distinct digits yield distinct powers of the generator. -/
theorem faithful {x z : ZMod n} (h : a.ζ ^ x.val = a.ζ ^ z.val) : x = z :=
  ZMod.val_injective n (a.primitive.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h)

/-- Applying the next exponent in the new generator. -/
theorem successive (z : ZMod n) : b.ζ ^ z.val = a.ζ ^ ((a.ratio b).val * z).val := by
  have hh := (AddChar.zmodChar n a.primitive.pow_eq_one).map_nsmul_eq_pow z.val (a.ratio b).val
  rw [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm] at hh
  rw [a.generator b]
  exact hh.symm

/-- The same relative Tate unit for every intermediate frame. -/
theorem through : a.ratio c = a.ratio b * b.ratio c := by
  refine Units.ext (a.faithful ?_)
  rw [← a.generator c, Units.val_mul, ← a.successive b, ← b.generator c]

/-- The intermediate root drops out with the prescribed change of scale. -/
theorem compose : a.offsets c = a.offsets b + (a.ratio b).val • b.offsets c := by
  funext i
  apply a.faithful
  apply mul_left_cancel (a := a.r i)
  rw [← a.root c, b.root c, a.root b, a.successive b, mul_assoc, mul_right_inj]
  exact ((AddChar.zmodChar n a.primitive.pow_eq_one).map_add_eq_mul
    (a.offsets b i) ((a.ratio b).val * b.offsets c i)).symm

end Endpoint

end
end SectionConjecture.LogBound.TorusActions
