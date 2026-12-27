import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PuncturedLine

/-! Restriction of the ordered punctures to a component of the base. -/

set_option autoImplicit false

open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

open Classical in
/-- Specialization to a nontrivial ring retains the distinct holes, the
cusp at zero, the auxiliary section and the equation of the divisor. -/
theorem ordered_restrict {R S : Type} [CommRing R] [CommRing S] [Nontrivial S]
    (C₀ : PuncturedLineData R) (f : R →+* S) (hc : C₀.cusp) (hl : C₀.large) :
    (C₀.map f).holes = C₀.holes.image f ∧
    (C₀.map f).holes.card = C₀.holes.card ∧
    (C₀.map f).cusp ∧ (C₀.map f).large ∧
    (C₀.map f).aux = f C₀.aux ∧
    (C₀.map f).divisor = C₀.divisor.map f := by
  refine ⟨C₀.map_holes f, C₀.map_card f, C₀.map_cusp f hc, ?_, C₀.map_aux f, C₀.map_divisor f⟩
  rwa [PuncturedLineData.large, C₀.map_card]

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
