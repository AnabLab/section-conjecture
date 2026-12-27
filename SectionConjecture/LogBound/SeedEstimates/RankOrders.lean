import SectionConjecture.LogBound.SeedEstimates.RateOrders

/-!
# A demand list for the ordered composite frames

Trchoice 371–425 and trcal 114–189. Fix the rank and the indices
of all the demands before choosing the grid. A block of the ordinary
plan may have arbitrary finite rank. At the speed of the chosen grid
take the maximum over all smaller ranks, including zero.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.TourFormats

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds Schanuel CAT CalibratedSides Construction
open scoped Grid Alphabet

local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds

variable {v : TourFormats} {r : WireLimits} {h d : ℕ} {b : Scales.Band}
    {δ Bc L : ℝ} {hδ : 0 < δ} {hB : 0 ≤ Bc}
    (R : v.Reservation h d b hδ hB L) (A : v.Bounds r) (T : r.Tariff)

/-- This bound depends only on the finite register of formats.
The empty register imposes no restriction. -/
theorem rank_bound (v : TourFormats) :
    ∃ n : ℕ, ∀ z j, Fintype.card (v.ι z j) ≤ n := by
  obtain ⟨n, hn⟩ :=
    (Set.finite_range fun j : Σ z, v.F z => Fintype.card (v.ι j.1 j.2)).bddAbove
  exact ⟨n, fun z j => hn ⟨⟨z, j⟩, rfl⟩⟩

/-- One numbering and a common rank work for all layers. At any
given speed a uniform speed allowance through this rank bounds every
depth together with that format's prescribed floor. -/
theorem rank_orders {n : ℕ} (card : ∀ z j, Fintype.card (v.ι z j) ≤ n) :
    ∃ (index : v.Z ↪ ℕ) (book : ∀ speed, Orders R A T speed),
      ∀ speed z, (book speed).index z = index z ∧ (book speed).rank z = n ∧
        ∀ u : ℝ, (∀ m ≤ n, speed m + 1 ≤ u) →
          (book speed).depth z ≤ max (A.floor z) u := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat v.Z
  let step (speed : ℕ → ℝ) := (Finset.range (n + 1)).sup'
    Finset.nonempty_range_add_one (fun m => speed m + 1)
  let depth (speed : ℕ → ℝ) (z : v.Z) := max (A.floor z) (step speed)
  let demand (speed : ℕ → ℝ) (z : v.Z) :=
    ((R.bill z).wireCost (T := GridInputs.cap) le_rfl (2 * r.n₀ + 1) (depth speed z) T.M₀).demand
  let book (speed : ℕ → ℝ) : Orders R A T speed :=
    { rank := fun _ => n
      depth := depth speed
      list := Function.extend f (demand speed) (fun _ => ⟨GridInputs.cap, 0, 0, 0⟩)
      index := f
      distinct := hf
      card := card
      room := fun _ => le_max_left _ _
      reaches := fun _ m hm => (Finset.le_sup' (fun m => speed m + 1)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))).trans (le_max_right _ _)
      price := fun z => (hf.extend_apply (demand speed) _ z).symm }
  refine ⟨⟨f, hf⟩, book, fun speed z => ⟨rfl, rfl, fun u hu => ?_⟩⟩
  refine max_le_max le_rfl ?_
  exact Finset.sup'_le _ _ fun m hm => hu m (Nat.le_of_lt_succ (Finset.mem_range.mp hm))

end SectionConjecture.LogBound.SeedEstimates.TourFormats
