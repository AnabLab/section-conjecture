import SectionConjecture.LogBound.TraceCharts.HotBridge

/-!
# Restored opening in the coordinates of the chosen mark

Trmark 197–211, 309–315. After identifying the seed index with the
input index, use the opening preceded by the input dock. This gives
the reference arrow in the opening clause of the plan.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors AlgebraicGeometry

/-- Return to the input index after computing both factors at the
precision of this reading. The dock acts first. -/
theorem openingMatrix_docked {I₁ I₂ : Type} [Fintype I₁] [DecidableEq I₁]
    [Fintype I₂] [DecidableEq I₂] {n k : ℕ} (le : k ≤ n)
    (B T : GL I₁ ℤ_[2]) (ι : I₂ ≃ I₁) :
    (Matrix.GeneralLinearGroup.map (PadicInt.toZModPow k) (B * T)).val =
      (openingMatrix B ι k *
        (reduce le (Matrix.GeneralLinearGroup.map (PadicInt.toZModPow n) T)).val).submatrix
          ι.symm id := by
  rw [reduce_map_toZModPow, map_mul, Units.val_mul]
  ext i j
  simp [Matrix.mul_apply, openingMatrix]

end SectionConjecture.LogBound.TraceCharts
