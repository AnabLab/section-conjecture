import SectionConjecture.LogBound.TorusActions.Projection

/-!
# The reverse comparison of the chosen scalar roots

For #2720, trmark 7–31. Read the relative generator and offsets in
the opposite direction to the arithmetic transport of the roots.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusActions.Endpoint

open OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm
open PathCoordinates

variable {K : Type} [Field K] {n : ℕ} [NeZero n] {Q : Type} {y : Q → Kˣ}
    (a b : Endpoint n y)

private theorem ratio_refl : a.ratio a = 1 := by
  apply mul_left_cancel (a := a.ratio a)
  rw [← through, mul_one]

/-- Reverse the marking of the generator. -/
theorem reverse_ratio : a.ratio b = (b.ratio a)⁻¹ := by
  apply mul_right_cancel (b := b.ratio a)
  rw [← through, ratio_refl, inv_mul_cancel]

private theorem offsets_refl : a.offsets a = 0 := by
  have h := a.compose a a
  rw [ratio_refl, Units.val_one, one_smul] at h
  exact (add_left_cancel ((add_zero _).trans h)).symm

/-- Reverse the offsets with the change of generator included. -/
theorem reverse_offsets (i : Q) :
    a.offsets b i = -(a.ratio b).val * b.offsets a i := by
  have h := congrFun (a.compose b a) i
  rw [offsets_refl, Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
  rw [neg_mul]
  exact eq_neg_of_add_eq_zero_left h.symm

/-- The affine data on the path fibre are the diagonal generator ratio
and the negative selected root offsets. -/
theorem onPath_coords (s : Shape) {h : ℕ} (e : s.Y ≃ Fin h)
    {z : s.Q → Kˣ} (r t : Endpoint n z) :
    (onPath s e r).coords (onPath s e t) =
      ShortTranslations.affine (Matrix.diagonal fun _ => (r.ratio t).val)
        (-(differences s e (r.offsets t))) := by
  have hl := linear_change (h := h) r.primitive t.primitive (r.ratio t) (r.generator t)
  have hs := shift_change r.primitive t.primitive (selected_power s e r) (selected_power s e t)
    (differences s e (r.offsets t)) (fun i => r.root t (s.sel (e.symm i)))
  exact congrArg₂ ShortTranslations.affine hl hs

end SectionConjecture.LogBound.TorusActions.Endpoint
