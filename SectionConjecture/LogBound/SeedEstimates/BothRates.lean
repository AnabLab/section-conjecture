import SectionConjecture.LogBound.SeedEstimates.FramePrices
import SectionConjecture.LogBound.SeedEstimates.ScalarPairings

/-!
# One rank allowance for the two pages

Trcal 114–189. Extend the moving rank and the speed floor before
issuing the order book. The grid and the capacities of the original
frame charts are unchanged. The scalar bound includes unused formats.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.FramePages

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds Schanuel Presentation CAT Circuit CalibratedSides Construction
open HodgeBounds Transport PeriodCalibration ArchSlice Wire.Letters
open TourFormats CircleSeed OrdinaryTree RootedSweep Topology
open scoped Grid Alphabet

local instance instJointSpace : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance instJointFacts : Arena.Facts := Arena.Facts.holds

variable (r : FramePages) {L : ∀ z, (Σ b, (r.frames z b).Tag) → Type}
    (c : ∀ z j, ShearRoutes (r.formats.block z j).gen (L z j))


    (size : ∀ z, (Σ b, (r.frames z b).Tag) → ℝ) (threshold : ℕ)
    {p q : ℕ} {b : Scales.Band} {δ Bc L₀ : ℝ} {hδ : 0 < δ} {hB : 0 ≤ Bc}
    (R : r.formats.Reservation p q b hδ hB L₀)

variable {r c size threshold R} {w : WireLimits} {T₀ : ℕ → ℝ}

/-- Both lists at a common rank. In particular one may add a separate
rank floor for the scalar probes without changing the amplitude. -/
theorem ReservedRates.both (a : r.ReservedRates c size threshold R w T₀)
    (s : ScalarFormats) (floor : s.Z → ℝ) (probe : ℕ) :
    ∃ (T : ℕ → ℝ) (b : r.ReservedRates c size threshold R w T),
      (∀ j, T₀ j ≤ T j) ∧ b.N = a.N ∧ b.rates.rates = a.rates.rates ∧
      b.bounds = a.bounds ∧ probe ≤ b.rank ∧
      (∀ z, s.rankBound z ≤ b.rank) ∧
      ∀ j z, s.tourDepth b.rates.rates.speed floor z ≤ T j := by
  obtain ⟨m, hm⟩ := (Set.finite_range s.rankBound).bddAbove
  let n := max a.rank (max probe m)
  obtain ⟨u, hu⟩ :=
    ((Set.finite_Iic n).image (fun i => a.rates.rates.speed i + 1)).bddAbove
  let rate : GridInputs.CuspRates a.N n :=
    ⟨a.rates.rates, max 1 u, zero_lt_one.trans_le (le_max_left _ _),
      fun i hi => (hu (Set.mem_image_of_mem _ hi)).trans (le_max_right _ _), a.rates.layer⟩
  have hc : ∀ z j, Fintype.card (r.formats.ι z j) ≤ n :=
    fun z j => (a.columns z j).trans (le_max_left _ _)
  obtain ⟨ix, bk, spec⟩ := TourFormats.rank_orders R a.bounds w.tariff hc
  obtain ⟨L, hl⟩ := (Set.finite_range fun z => max (a.bounds.floor z) rate.u).bddAbove
  obtain ⟨D, hd⟩ := (Set.finite_range (s.tourDepth rate.rates.speed floor)).bddAbove
  let T := fun j => max (T₀ j) (max L D)
  have hbook : ∀ (vr : Grid.Rates), vr = rate.rates → ∀ z j,
      (bk vr.speed).depth z ≤ max (a.bounds.floor z) rate.u ∧
        max (a.bounds.floor z) rate.u ≤ T j := by
    rintro _ rfl z j
    exact ⟨(spec _ z).2.2 rate.u rate.speed,
      (hl (Set.mem_range_self z)).trans ((le_max_left L D).trans (le_max_right _ _))⟩
  let b : r.ReservedRates c size threshold R w T :=
    ⟨a.caps, a.N, n, rate, a.bounds, a.framed, a.enough, a.same, a.covers, hc,
      ix, bk, fun speed z => ⟨(spec speed z).1, (spec speed z).2.1⟩,
      hbook⟩
  exact ⟨T, b, fun _ => le_max_left _ _, rfl, rfl, rfl,
    (le_max_left probe m).trans (le_max_right _ _),
    fun z => (hm (Set.mem_range_self z)).trans
      ((le_max_right probe m).trans (le_max_right _ _)),
    fun _ z => (hd (Set.mem_range_self z)).trans ((le_max_right L D).trans (le_max_right _ _))⟩

end SectionConjecture.LogBound.SeedEstimates.FramePages
