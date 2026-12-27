import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Operator
import SectionConjecture.LogBound.PriceChange.WireBudget

/-!
# Operator bound on a collected page

Trmean 37–109 and trmark 468–482. Count repeated factors in the
pile. The same estimate applies to the inverse via `collect_inv`.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafGates

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit Schanuel.ThermalPrice
open HodgeBounds VolumeComparison Groups Matrix LeafPlacement
open scoped Alphabet Kronecker

variable [Digit] {ι : Type} {P : SeedTable} {X : Type} [PeriodBounds.Alphabet X]
    {p : Pile} (K : ArithmeticPlans ι) (i : ι)

/-- A common operator bound on the shots costs one factor per
position of the pile, independently of the register dimensions. -/
theorem op_collect (g : Tags K i P ℂ) (x : SeedLeaf P X p)
    {B : ℝ} (hB : 1 ≤ B) (h : ∀ j, Op (g j).val B) :
    Op (collect K i g x).val (B ^ factors p) := by
  induction x with
  | known =>
    rw [collect, Units.val_one]
    exact Op.one.mono (one_le_pow₀ hB)
  | shot j e =>
    rw [collect, glReindex_val, Matrix.reindex_apply, factors, pow_one]
    exact (h j).reindex _ _
  | tensor a b ha hb =>
    rw [collect, glReindex_val, Matrix.reindex_apply, glTens_val, factors, pow_add]
    exact (Op.kronecker ha hb).reindex _ _
  | perm e a ha =>
    rw [collect, glReindex_val, Matrix.reindex_apply]
    exact ha.reindex _ _

end
end SectionConjecture.LogBound.LeafGates
