import Mathlib.Analysis.Real.Cardinality
import OAI.AlgebraicGeometry.ZilberPink.Grid.Cells.Construction
import SectionConjecture.LogBound.Active.Floor

/-!
# Selecting the exponent on a family of grids

Sections 13–14, (12.2) and (14.6). Choose generic limits after the grid data are
given, with a lower bound determined before the jet orders.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid PadCalculus ValuedLattice

namespace SectionConjecture.LogBound.Active

noncomputable section

/-- Other countable sets can be reserved at the same time as the
exceptional sets of the grids. -/
theorem avoid (b : Scales.Band) {B : Set ℝ} (hB : B.Countable) :
    ∃ s ∈ interval b, s ∉ B := by
  by_contra! h
  have e := Cardinal.Real.Ioo_countable_iff.mp (hB.mono (show interval b ⊆ B from fun _ hs => h _ hs))
  unfold Scales.Band.δ at e
  linarith only [e, b.positive]

section

variable [M : World] [Arith M] [BandRules M]

/-- The active lengths are fixed *before* choosing the lifts of `s`.
Both the arenas and the grid constants are allowed to vary. -/
theorem simultaneous {ι : Type*} [Countable ι] {k : ι → ★ ℝ} {A : ι → ★ Arena}
    {c : ι → ℕ} (m : ∀ i, GridSystem (k i) (A i) (c i)) (b : Scales.Band)
    {B : Set ℝ} (hB : B.Countable) :
    ∃ s ∈ interval b, s ∉ B ∧ ∃ η : ι → ℝ, ∀ i,
      η i ∈ Set.Icc (floor b) 1 ∧
      ∀ β : ★ ℝ, st β = s → (m i).Generic β ∧ length (m i) β = η i := by
  obtain ⟨s, hs, hx⟩ := avoid b (hB.union (Set.countable_iUnion fun i => (m i).bad_countable))
  refine ⟨s, hs, fun h => hx (.inl h), fun i => length (m i) (realEmbed s), ?_⟩
  intro i
  have he : st (realEmbed s) = s := st_map_real realEmbed s
  have h : (m i).Generic (realEmbed s) := by
    constructor
    · rw [he]
      exact (bounds hs).1
    · rw [he]
      exact (bounds hs).2.1
    · rw [he]
      exact fun h => hx (.inr (Set.mem_iUnion.mpr ⟨i, h⟩))
  refine ⟨length_mem (m i) (he.symm ▸ hs) h, fun β hβ => ?_⟩
  have e := he.trans hβ.symm
  exact ⟨h.congr e, congrArg st (eta_eq (m i) h e).symm⟩

variable [Nonempty Arena]

/-- One scale family is chosen before the engines. The exponent can
then avoid the exceptional sets of all engines under consideration.
No hypothesis on the integrality of the exponents enters this step. -/
def Equipped (c : ℕ) : Prop :=
  ∀ k : ★ ℝ, Huge k → ∃ S : ★ ScaleFamily, ∀ (ι : Type) [Countable ι]
    (e : ι → ★ Engine), (∀ i, engineK (e i) = k) →
      ∃ m : ∀ i, GridSystem k (engineArena (e i)) c,
        (∀ i, (m i).W = sheet S (e i)) ∧
        ∀ (b : Scales.Band) (B : Set ℝ), B.Countable →
          ∃ s ∈ interval b, s ∉ B ∧ ∃ η : ι → ℝ, ∀ i,
            η i ∈ Set.Icc (floor b) 1 ∧
            ∀ β : ★ ℝ, st β = s → (m i).Generic β ∧ length (m i) β = η i

theorem equip {c : ℕ} (g : GridConditions c) : Equipped c := by
  intro k hk
  obtain ⟨S, hS⟩ := g k hk
  refine ⟨S, fun ι _ e he => ?_⟩
  choose m hm using fun i => hS (e i) (he i)
  exact ⟨m, hm, fun b _ hB => simultaneous m b hB⟩

end

/-- Pinned Zilber–Pink grid construction with the simultaneous choice
for §14. As in the original theorem the constant is absolute. -/
theorem grids [Nonempty Arena] : ∃ c : ℕ, 1 ≤ c ∧ ∀ᵂ M, ∀ [BandRules M], Equipped c := by
  obtain ⟨c, hc, h⟩ := gridworks
  refine ⟨c, hc, ?_⟩
  filter_upwards [h] with N hN
  intro _ _
  exact equip hN

end

end SectionConjecture.LogBound.Active
