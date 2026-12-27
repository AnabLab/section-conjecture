import SectionConjecture.LogBound.MarkedCatalogue.GateDepths
import SectionConjecture.LogBound.MovingGates.Meter

/-!
# The merged budgets of the point, seed and last gates

Trchoice 165–206, Proof-PrescribedRows §§5–6 and item 5 of the map on #2098. The budget of a gate
block merges the budget `u` of the point (moving) gates with the budget `w` of the remaining
gates, itself the merge of the seed budget and the last-gate budget (`GrowthBudget.merge`:
offsets and poles add, slopes take the maximum). This file turns bounds on the parts into the
depth conditions `GateBlock.Offsets`, `Ordinary` and `Lead`.

* `pit_merge`, `pit_parts`, `GateBlock.Offsets.of_parts`: the pit and the offset of a merge are
  the sums; the remaining offset is the seed offset plus the last-gate offset. The point and seed
  gates have their pole allowances at the cusp root (`MovingGates.pin`, `k₁` and `k₂` units,
  linear in the number of modes), so their pit is `S j₀ (k₁ + k₂)`: this is the bound for the
  field `GateBlock.pit`, checked before passing to the mesh.
* `Offsets.mono`, `Ordinary.mono`, `Lead.mono`: larger constants are allowed, so constants for
  finitely many labels can be replaced by their maximum.
* `Ordinary.of_slopes`, `Lead.of_slopes`: **the chosen depths.** Given slope bounds `σ i` for the
  merged parts, the depths `d i = max 1 (σ i / (g H))` work, with `H = ordinary + ramp` on the
  axes of a lead block other than time and `H = 1` on its time axes. The latter are paid with
  the exponent `a`, the others with `s`. What remains are the conditions on the chosen `S i`.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux

namespace MergedBudgets

variable {J K : Type} [Fintype J] [Field K] [NumberField K] {e : J → ℕ+}

/-- The pit of a merged budget is the sum of the pits. -/
theorem pit_merge (u w : GrowthBudget K e) (S : J → ℝ) :
    (u.merge w).pit S = u.pit S + w.pit S := by
  simp only [GrowthBudget.pit, depth, GrowthBudget.merge_m, Pi.add_apply, Int.cast_add, mul_add,
    Finset.sum_add_distrib]

/-- **The pit of the merged parts.** If the point budget and the seed budget have their pole
allowances at the cusp root `j₀`, with `k₁` and `k₂` units, the pit of the block budget is
`S j₀ (k₁ + k₂)` plus the pit of the last gates. -/
theorem pit_parts [DecidableEq J] {s u w₁ w₂ : GrowthBudget K e} (S : J → ℝ) (j₀ : J)
    {k₁ k₂ : ℕ} (hs : s = u.merge (w₁.merge w₂)) (hu : u.m = MovingGates.pin e j₀ k₁)
    (h₁ : w₁.m = MovingGates.pin e j₀ k₂) :
    s.pit S = S j₀ * (k₁ + k₂) + w₂.pit S := by
  rw [hs, pit_merge, pit_merge, GrowthBudget.pit, GrowthBudget.pit, hu, h₁,
    MovingGates.depth_pin, MovingGates.depth_pin]
  ring

end MergedBudgets

namespace SignedSamples.GateBlock

open Schanuel.Presentation PriceRows FullRows CostedLists PriceBounds Scales MarkedCatalogue

attribute [local instance] fintype field number

variable {κ : ℝ} {hk : 2 ≤ κ} {b j h o m : ℕ} {M : ℝ} {v : GateBlock hk b j h o M} {B : Band}
  {a s g H C₁ C₂ C₁' C₂' : ℝ} {c : Cutoffs κ (Flags.Amplitude.dyadic m) b j}
  {u w : GrowthBudget v.K v.e}

/-- The offsets with larger constants. -/
theorem Offsets.mono (l : v.Offsets H g C₁ C₂ c u w) (h₁ : C₁ ≤ C₁') (h₂ : C₂ ≤ C₂') :
    v.Offsets H g C₁' C₂' c u w :=
  ⟨l.count, l.budget, l.moving.trans h₁, by linarith only [l.remaining, h₂]⟩

/-- The ordinary depths with larger constants. -/
theorem Ordinary.mono (l : v.Ordinary H s g C₁ C₂ c) (h₁ : C₁ ≤ C₁') (h₂ : C₂ ≤ C₂') :
    v.Ordinary H s g C₁' C₂' c := by
  obtain ⟨u, w, d, l, hd, hs, ht⟩ := l
  exact ⟨u, w, d, l.mono h₁ h₂, hd, hs, ht⟩

/-- The lead depths with larger constants. -/
theorem Lead.mono (l : v.Lead B a s g C₁ C₂ c) (h₁ : C₁ ≤ C₁') (h₂ : C₂ ≤ C₂') :
    v.Lead B a s g C₁' C₂' c := by
  obtain ⟨u, w, d, time, l, hd, hs, ht, hs', ht'⟩ := l
  exact ⟨u, w, d, time, l.mono h₁ h₂, hd, hs, ht, hs', ht'⟩

/-- **The offsets from the parts.** The block budget merges the point budget `u` with the seed
budget `w₁` and the last-gate budget `w₂`. The point offset is at most `C₁`; the seed offset is
at most `C₂`; the last-gate offset is at most the order terms. -/
theorem Offsets.of_parts {w₁ w₂ : GrowthBudget v.K v.e} (hcount : (Fintype.card v.L : ℝ) ≤ v.N)
    (hs : v.s = u.merge (w₁.merge w₂)) (hu : u.offset ≤ C₁) (h₁ : w₁.offset ≤ C₂)
    (h₂ : w₂.offset ≤ g * (2 ^ c.moving * H + Real.log (2 * 2 ^ c.moving)) +
      g * ((1 + 2 ^ c.taylor) * κ)) :
    v.Offsets H g C₁ C₂ c u (w₁.merge w₂) :=
  ⟨hcount, hs, hu, by rw [offset_merge]; linarith only [h₁, h₂]⟩

/-- The slopes of the merged remaining budget are at most the sums. -/
theorem slope_parts_le (u w₁ w₂ : GrowthBudget v.K v.e) (i : v.L) :
    u.slope i + (w₁.merge w₂).slope i ≤ u.slope i + (w₁.slope i + w₂.slope i) := by
  linarith only [slope_merge_le w₁ w₂ i]

/-- A slope bound gives a depth at least one paying for it. -/
theorem le_max_div_mul {x y : ℝ} (hy : 0 < y) : x ≤ max 1 (x / y) * y :=
  (div_le_iff₀ hy).mp (le_max_right _ _)

/-- **The ordinary depths from slope bounds.** With slope bounds `σ i` for the merged parts,
`d i = max 1 (σ i / (g H))` are depths for the ordinary calculation, provided the chosen `S i`
satisfy `d i κ ^ s ≤ 5 g S i`. -/
theorem Ordinary.of_slopes (l : v.Offsets H g C₁ C₂ c u w) (hg : 0 < g) (hH : 0 < H)
    (σ : v.L → ℝ) (hσ : ∀ i, u.slope i + w.slope i ≤ σ i)
    (hS : ∀ i, max 1 (σ i / (g * H)) * κ ^ s ≤ 5 * g * v.S i) :
    v.Ordinary H s g C₁ C₂ c :=
  ⟨u, w, fun i => max 1 (σ i / (g * H)), l, fun _ => le_max_left _ _,
    fun i => (hσ i).trans (le_max_div_mul (mul_pos hg hH)), hS⟩

open Classical in
/-- **The lead depths from slope bounds.** The time axes pay their slope at depth `g` with the
exponent `a`, the other axes pay the ordinary height and the ramp with the exponent `s`:
`d i = max 1 (σ i / g)` on `time` and `max 1 (σ i / (g (ordinary + ramp)))` elsewhere. -/
theorem Lead.of_slopes (l : v.Offsets (ordinary B κ) g C₁ C₂ c u w) (hg : 0 < g)
    (hO : 0 < ordinary B κ + ramp B κ) (time : Set v.L) (σ : v.L → ℝ)
    (hσ : ∀ i, u.slope i + w.slope i ≤ σ i)
    (hS : ∀ i ∉ time, max 1 (σ i / (g * (ordinary B κ + ramp B κ))) * κ ^ s ≤ 5 * g * v.S i)
    (hS' : ∀ i ∈ time, max 1 (σ i / g) * κ ^ a ≤ 5 * g * v.S i) :
    v.Lead B a s g C₁ C₂ c := by
  refine ⟨u, w, fun i => if i ∈ time then max 1 (σ i / g) else
    max 1 (σ i / (g * (ordinary B κ + ramp B κ))), time, l, fun i => ?_, fun i hi => ?_,
    fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · dsimp only
    split_ifs <;> exact le_max_left _ _
  · dsimp only
    rw [ite_eq_right hi]
    exact (hσ i).trans (le_max_div_mul (mul_pos hg hO))
  · dsimp only
    rw [ite_eq_right hi]
    exact hS i hi
  · dsimp only
    rw [ite_eq_left hi]
    exact (hσ i).trans (le_max_div_mul hg)
  · dsimp only
    rw [ite_eq_left hi]
    exact hS' i hi

end SignedSamples.GateBlock

end

end SectionConjecture.LogBound
