import SectionConjecture.LogBound.TapWindows.Rename

/-!
# A shown point carried to another register

Section 16 and `blueprint/Proof-TemplateProducts.md` §1: `TapPrices.point` across a relabelling
of the register (`TapPrices.realize_reindex`). If a point of the price space shows given row
tests, a presentation on another register that represents the carried tests is centred in the
origin component, and its realization is the reindexed point (`TapPrices.value`,
`TapWindows.measured`).
-/

namespace SectionConjecture.LogBound.TapPrices

noncomputable section
open Matrix
open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open PadicSchanuel.LatticeGeometry Schanuel.ShiftedLattice
open OAI.Analysis Filter
open scoped Classical ValuedScan
open ValuedCenter

open PeriodBounds Schanuel.Circuit FlagTests TapTemplates

variable [OperatorBounds] [HasFullValueGroup] {ι : Type} {b : ChargeScale ι}
    {k : DenseValueField} (s : ι → Side) (p : ∀ i, NonarchimedeanPrice ℂ (b.t i))
    {X : Safe (b.frost k)}

/-- **A shown point carried to another register realizes the carried tests** (Section 16;
`blueprint/Proof-TemplateProducts.md` §1, "this proves membership in the required component as
well as equality with the centered realization"). If a point `x` of the price space shows the
tests `R`, and a presentation `r` on a register `T` represents the tests `R` carried by `e`, then
`r` is centered in the origin component and its realization is the image of `x` under the
reindexing by `e`. This is `TapPrices.point` across a relabelling of the register. -/
theorem realize_reindex {T : Reg ι} (e : ∀ i, X i ≃ T i) {R : ∀ i, Tests (X i)}
    {x : Hall (PriceSystem.frost b k s p) X} (hx : Shows x R)
    {r : ValuedPresentation (b.envₚ s p) T.bulk T}
    (hr : Represents r fun i t u v => R i t ((e i).symm u) ((e i).symm v)) :
    Here r ∧ realize r = SmallSpaces.reindex s p X.toReg T e x.point := by
  obtain ⟨h₀, q, hq, ht⟩ := hx
  have hF := tests s p ht
  have hv : x.point.val = center (bare s p q).lat := value s p ⟨h₀, q, hq, ht⟩ hF
  have hm := TapWindows.measured e s p hF hr x.point hv
  have h : Here r := by
    unfold Here
    rw [← hm]
    exact Component.same _
  exact ⟨h, Component.ext (h.realized.trans hm.symm)⟩

end
end SectionConjecture.LogBound.TapPrices
