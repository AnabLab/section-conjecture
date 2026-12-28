import SectionConjecture.LogBound.SeedEstimates.EarlyRoutes
import SectionConjecture.LogBound.SeedEstimates.FixedSpeeds

/-!
# One set of chart and pairing bounds before the tariff

Fxgrid 31–47 and trcal 114–189. Include the prescribed tower
thresholds even for blocks with no chart tags. Fix the speed of
the marked grid first. The numerical wire limits can then use this
speed, and the price list can use the final numerical limits.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.TourFormats

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds Schanuel CAT CalibratedSides Construction
open scoped Grid Alphabet

local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds

variable {v : TourFormats} (c : Routes v)
    (size : ∀ z, (Σ b, v.Tag z b) → ℝ) (holes : ∀ z, (Σ b, v.Tag z b) → ℕ)

/-- The rank and speed are common to all later reservations. The
demand number is fixed before the grid and the schedule, and the
radius bound covers the column cost at every block. -/
theorem Routes.reserved_rates (threshold : ℕ) (punctures determinant : v.Z → ℕ) :
    ∃ (m : Caps c) (N rank : ℕ) (rate : GridInputs.CuspRates N rank)
      (h d : v.Z → ℕ) (floor : v.Z → ℝ),
      threshold ≤ N ∧ (∀ z, punctures z ≤ h z ∧ determinant z ≤ d z) ∧
      (∀ z j, Fintype.card (v.ι z j) ≤ rank) ∧
      ∀ r : WireLimits, ∃ A : v.Bounds r, m.Framed r size holes A ∧
        A.N = N ∧ A.holes = h ∧ A.det = d ∧
        (∀ z, A.floor z = max (floor z) (max r.C (r.C₀ : ℝ))) ∧
        ∀ {p q : ℕ} {b : Scales.Band} {δ Bc L : ℝ} {hδ : 0 < δ} {hB : 0 ≤ Bc}
          (R : v.Reservation p q b hδ hB L) (T : r.Tariff),
        ∃ (index : v.Z ↪ ℕ) (book : ∀ speed, Orders R A T speed) (H : ℝ),
          (∀ speed z, (book speed).index z = index z ∧ (book speed).rank z = rank) ∧
          ∀ (vr : Grid.Rates), vr = rate.rates → ∀ z,
            (book vr.speed).depth z ≤ max (A.floor z) rate.u ∧
            max (A.floor z) rate.u ≤ H := by
  obtain ⟨m, N, h, d, floor, hn, frames⟩ := c.before_rates size holes
  obtain ⟨rank, rate, card, books⟩ :=
    v.fixed_speeds (hn.trans (le_max_left N threshold))
  refine ⟨m, max N threshold, rank, rate, fun z => max (h z) (punctures z),
    fun z => max (d z) (determinant z), floor, le_max_right _ _,
    fun _ => ⟨le_max_right _ _, le_max_right _ _⟩, card, ?_⟩
  intro r
  obtain ⟨A, framed, hN, hh, hd, scheme⟩ := frames r
  let a : v.Bounds r := { A with
    N := max N threshold
    holes := fun z => max (h z) (punctures z)
    det := fun z => max (d z) (determinant z)
    plays := fun n hn => A.plays n (hN.trans_le ((le_max_left _ _).trans hn)) }
  refine ⟨a, ⟨hn.trans (le_max_left _ _), framed.2.1, ?_⟩,
    rfl, rfl, rfl, scheme, ?_⟩
  · intro z j
    obtain ⟨hole, det, cost⟩ := framed.2.2 z j
    rw [hh] at hole
    rw [hd] at det
    exact ⟨hole.trans (le_max_left _ _), det.trans (le_max_left _ _), cost⟩
  · intro p q b δ Bc L hδ hB R T
    exact books R a T

end SectionConjecture.LogBound.SeedEstimates.TourFormats
