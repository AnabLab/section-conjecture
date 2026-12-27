import OAI.AlgebraicGeometry.ZilberPink.Coefficients.ModerateGrowth
import OAI.NumberTheory.Transcendence.Groups.Structure.NilExp
import OAI.NumberTheory.Transcendence.Shared.Grid.Matrix

/-!
# Growth of the nilpotent exponential at the boundary

The monodromy logarithm is fixed in the transported marking. Nilpotence
truncates the matrix exponential at a uniform degree, so a polynomial
bound on its scalar parameter controls both twisting and untwisting.
-/

set_option autoImplicit false
noncomputable section

open Matrix OAI.NumberTheory.Transcendence Groups
open OAI.AlgebraicGeometry.ZilberPink Coefficients

namespace SectionConjecture.LogBound.PlaneAnchor.Face

variable {X n : Type*} [Fintype n] [DecidableEq n] {g : Growth X}
    {N : Matrix n n ℂ} {z : X → ℂ}

/-- The GL-valued exponential on the nilpotent cone agrees with the analytic exponential. -/
lemma nilExp_val_exp (hN : IsNilpotent N) :
    (nilExp N).val = NormedSpace.exp N :=
  (nilExp_val_sum hN).trans
    (Grid.exp_of_pow_zero ℚ (isNilpotent_iff_pow_card.mp hN)).symm

/-- Entrywise growth follows from the fixed finite Taylor expansion. -/
lemma mat_exp (hN : IsNilpotent N) (hz : g.Bound z) :
    g.Mat (fun x => NormedSpace.exp (z x • N)) := by
  obtain ⟨d, hd⟩ := hN
  have h (x : X) : (z x • N) ^ d = 0 := by rw [smul_pow, hd, smul_zero]
  intro i j
  simp only [Grid.exp_of_pow_zero ℂ (h _), smul_pow, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]
  apply Growth.sum
  intro k _
  exact (Growth.const _).mul ((Growth.bound_iff_soft.mpr (hz.soft.pow k)).mul (Growth.const _))

lemma mat_exp_neg (hN : IsNilpotent N) (hz : g.Bound z) :
    g.Mat (fun x => NormedSpace.exp (-(z x • N))) :=
  (mat_exp hN.neg hz).congr fun x => by rw [smul_neg]

/-- The inverse is the same polynomial evaluated with opposite sign. -/
lemma pair_nilExp (hN : IsNilpotent N) (hz : g.Bound z) :
    g.Pair (fun x => nilExp (z x • N)) := by
  refine ⟨(mat_exp hN hz).congr fun x => ?_, (mat_exp_neg hN hz).congr fun x => ?_⟩
  · exact (nilExp_val_exp (hN.smul (z x))).symm
  · rw [← nilExp_neg, nilExp_val_exp (hN.smul (z x)).neg]

lemma pair_nilExp_neg (hN : IsNilpotent N) (hz : g.Bound z) :
    g.Pair (fun x => nilExp (-(z x • N))) :=
  (pair_nilExp hN.neg hz).congr fun x => by rw [smul_neg]

/-- Remove the monodromy factor on the left of a bounded period matrix. -/
lemma pair_untwist (hN : IsNilpotent N) (hz : g.Bound z) {P : X → GL n ℂ}
    (hp : g.Pair (fun x => nilExp (z x • N) * P x)) : g.Pair P :=
  ((pair_nilExp_neg hN hz).mul hp).congr fun x => by rw [nilExp_neg, inv_mul_cancel_left]

end SectionConjecture.LogBound.PlaneAnchor.Face
