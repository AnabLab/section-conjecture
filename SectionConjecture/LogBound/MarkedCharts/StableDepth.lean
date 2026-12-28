import SectionConjecture.LogBound.MarkedCharts.IsogenyDepth
import Mathlib.RingTheory.Localization.Integer

/-!
# Fixed precision loss between two stable dyadic lattices

For trmark 345–346. The two integral actions are given independently.
Clear the comparison and its inverse once, before choosing the two
transports or the wire level. Neither denominator has to be odd.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.LevelTorsors

open Matrix

local notation "ι₂" => algebraMap ℤ_[2] ℚ_[2]
variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
private theorem clear_entries (P : Matrix I I ℚ_[2]) :
    ∃ (d : ℤ_[2]) (C : Matrix I I ℤ_[2]), d ≠ 0 ∧ C.map ι₂ = ι₂ d • P := by
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors ℤ_[2]) (fun p : I × I => P p.1 p.2)
  choose f hf using fun i j =>
    (show ∃ a : ℤ_[2], ι₂ a = (d : ℤ_[2]) • P i j from hd (i, j))
  refine ⟨d, Matrix.of f, nonZeroDivisors.ne_zero d.property, ?_⟩
  ext i j
  exact (hf i j).trans (Algebra.smul_def _ _)

/-- An integral matrix in each of two lattices represents the same
transport via P. Agreement on the first lattice at a fixed extra
depth determines the second at every requested depth. -/
theorem stable_depth (P : GL I ℚ_[2]) :
    ∃ c : ℕ, ∀ (l : ℕ) (A B X Y : GL I ℤ_[2]),
      GeneralLinearGroup.map ι₂ A * P = P * GeneralLinearGroup.map ι₂ X →
      GeneralLinearGroup.map ι₂ B * P = P * GeneralLinearGroup.map ι₂ Y →
      GeneralLinearGroup.map (PadicInt.toZModPow (l + c)) A =
        GeneralLinearGroup.map (PadicInt.toZModPow (l + c)) B →
      GeneralLinearGroup.map (PadicInt.toZModPow l) X =
        GeneralLinearGroup.map (PadicInt.toZModPow l) Y := by
  obtain ⟨d, C, hd, ec⟩ := clear_entries P.val
  obtain ⟨e, D, he, ed⟩ := clear_entries P⁻¹.val
  have split : D * C = (e * d) • (1 : Matrix I I ℤ_[2]) := by
    apply Matrix.map_injective (IsFractionRing.injective ℤ_[2] ℚ_[2])
    dsimp only
    rw [Matrix.map_mul, ed, ec, Matrix.smul_mul, Matrix.mul_smul,
      Units.inv_mul, smul_smul, ← map_mul]
    ext i j
    by_cases h : i = j <;> simp [h]
  have carry (A X : GL I ℤ_[2])
      (h : GeneralLinearGroup.map ι₂ A * P = P * GeneralLinearGroup.map ι₂ X) :
      A.val * C = C * X.val := by
    apply Matrix.map_injective (IsFractionRing.injective ℤ_[2] ℚ_[2])
    dsimp only
    rw [Matrix.map_mul, Matrix.map_mul, ec, Matrix.mul_smul, Matrix.smul_mul]
    exact congrArg (fun g : GL I ℚ_[2] => ι₂ d • g.val) h
  exact ⟨(e * d).valuation, fun l A B X Y ha hb =>
    change_level l (e * d) (mul_ne_zero he hd) C C D split A B X Y
      (carry A X ha) (carry B Y hb)⟩

end SectionConjecture.LogBound.MarkedCharts.LevelTorsors
