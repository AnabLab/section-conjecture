import SectionConjecture.LogBound.SeedEstimates.RankOrders
import SectionConjecture.LogBound.CatalogueLevels.CuspRates

/-!
# Fix the orbit allowance before the wire bounds

Fxgrid 31–47, trchoice 371–425 and trcal 114–189. Only the finite
frame list and the weight cutoff enter the speed bound. Each future
reservation can retain its own bills and depth floors.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.TourFormats

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds Schanuel CAT CalibratedSides Construction
open scoped Grid Alphabet

local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds

/-- The cusp speed precedes the tariff. The demand numbers are then
fixed for every choice of rates, with a common depth bound at the
specified rates. In particular the bound does not use the schedule. -/
theorem fixed_speeds (v : TourFormats) {N : ℕ} (hn : 1 ≤ N) :
    ∃ (rank : ℕ) (rate : GridInputs.CuspRates N rank),
      (∀ z j, Fintype.card (v.ι z j) ≤ rank) ∧
      ∀ {r : WireLimits} {h d : ℕ} {b : Scales.Band}
        {δ Bc L : ℝ} {hδ : 0 < δ} {hB : 0 ≤ Bc}
        (R : v.Reservation h d b hδ hB L) (A : v.Bounds r) (T : r.Tariff),
      ∃ (index : v.Z ↪ ℕ) (book : ∀ speed, Orders R A T speed) (H : ℝ),
        (∀ speed z, (book speed).index z = index z ∧ (book speed).rank z = rank) ∧
        ∀ (vr : Grid.Rates), vr = rate.rates → ∀ z,
          (book vr.speed).depth z ≤ max (A.floor z) rate.u ∧
          max (A.floor z) rate.u ≤ H := by
  obtain ⟨rank, card⟩ := v.rank_bound
  obtain ⟨rate⟩ := GridInputs.cusp_rates hn rank
  refine ⟨rank, rate, card, ?_⟩
  intro r h d b δ Bc L hδ hB R A T
  obtain ⟨index, book, fixed⟩ := rank_orders R A T card
  obtain ⟨H, high⟩ := (Set.finite_range A.floor).bddAbove
  refine ⟨index, book, max H rate.u, fun s z => ⟨(fixed s z).1, (fixed s z).2.1⟩, ?_⟩
  rintro _ rfl z
  exact ⟨(fixed _ z).2.2 _ rate.speed, max_le_max (high ⟨z, rfl⟩) le_rfl⟩

end SectionConjecture.LogBound.SeedEstimates.TourFormats
