import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.TemplateSelection
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.SelectionExistence
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.Compatibility
import OAI.NumberTheory.Transcendence.PeriodBounds.SectorLimits.EdgeProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.ColdWireLawProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.FiniteComparisonProofs

/-!
# Intermediate taps under the original price tests

Section 16, [S, cloud-templates]. A lease controls the prices
and supplies the template law. The same successful prices also
give the comparison with arbitrary intermediate tap placements.
No additional event or change of ultrafilter is needed.
-/

namespace SectionConjecture.LogBound.TapTemplates

noncomputable section
open OAI.NumberTheory.Transcendence PeriodBounds
open ExactCosts Arith FlagTests Filter
open scoped EmbeddingLaw

variable {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    {ι : Type} {S : Set RPlace} {D : Roof K S} {v : RPlace}
    [OperatorBounds] {C : PriceSystem ι}


/-- The paired cold model is built using a constant family of
the same assigned height profile. -/
theorem laced (a : C.fire.Armed) (h : Ceiling D v C) : Laced C := by
  have := SectorLimits.FiniteEdge.holds
  have := ColdSwitchLaws.holds
  have := Slate.holds
  obtain ⟨_, hp⟩ := lease_pair (fun _ => D) (v := v) a h
  exact hp.laced

/-- Both ingredients for the register comparison on the original
prices, including at the locally rescaled temperature. -/
theorem lease {hv : v ∈ S} (L : FlagTests.Lease D v hv) (a : C.fire.Armed)
    (h : ∀ᶠ i in C.U, ∃ Q ∈ L.good (C.step i) (C.t i),
      Matches C.fire (C.price i) Q) : FlagTemplateLaws C ∧ Laced C :=
  ⟨L.flagTemplateLaws C a h, laced a (L.ceiling C h)⟩

end
end SectionConjecture.LogBound.TapTemplates
