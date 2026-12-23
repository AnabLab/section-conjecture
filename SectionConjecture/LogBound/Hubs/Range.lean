import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Choose
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Finite witnesses for all hub positions

Corollary 23.5 (`cor:orduse`). At a fixed positive accuracy
a bounded range of suprema requires only finitely many levels.
The number of levels can be fixed before choosing the finite grid.
The witnesses at those levels may depend on the grid.
-/

open Filter Topology

namespace SectionConjecture.LogBound.Hubs

noncomputable section

variable {ε C : ℝ}

/-- A comparison between the supremum and one evaluated value at
each nonnegative hub position. -/
structure Reading (X : Type) (C : ℝ) where
  target : ℝ → ℝ
  value : X → ℝ → ℝ
  bounded : ∀ h, 0 ≤ h → target h ∈ Set.Icc (-C) C
  decreasing : ∀ x, AntitoneOn (value x) (Set.Ici 0)

variable {X : Type} (f : Reading X C)

namespace Reading

/-- Accuracy at a specified point, at all finite positions. -/
def Good (ε : ℝ) (x : X) : Prop := ∀ h, 0 ≤ h → f.target h ≤ f.value x h + ε

/-- The number of levels is independent of the number of points
where the comparison is tested. -/
def levels (C ε : ℝ) := ⌊(2 * C) / ε⌋₊ + 1

private def level (ε : ℝ) (h : ℝ) := ⌊(f.target h + C) / ε⌋₊

private theorem level_lt (hε : 0 < ε) (h : ℝ) (hh : 0 ≤ h) :
    f.level ε h < levels C ε := by
  refine Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right ?_ hε.le))
  linarith [(f.bounded h hh).2]

private theorem gap (hε : 0 < ε) {h t : ℝ} (ht : 0 ≤ t)
    (e : f.level ε h = f.level ε t) : f.target h < f.target t + ε := by
  have hh := Nat.lt_floor_add_one ((f.target h + C) / ε)
  have hpos : 0 ≤ f.target t + C := by linarith [(f.bounded t ht).1]
  have hb := Nat.floor_le (div_nonneg hpos hε.le)
  unfold level at e
  rw [e, div_lt_iff₀ hε, add_mul, one_mul] at hh
  have ht' := (le_div_iff₀ hε).mp hb
  linarith

private theorem witnesses (ε : ℝ) (x : X) :
    ∃ t : ℝ, 0 ≤ t ∧ (¬f.Good (2*ε) x → f.value x t + 2*ε < f.target t) := by
  by_cases h : f.Good (2*ε) x
  · exact ⟨0, le_rfl, fun hn => (hn h).elim⟩
  unfold Good at h
  push Not at h
  obtain ⟨t, ht, hn⟩ := h
  exact ⟨t, ht, fun _ => hn⟩

/-- Among one witness for each failing point in a finite list,
keep only the latest one at each level. No continuity at infinity
is needed for this finite selection. -/
theorem select {Z : Type} [Fintype Z] (u : Z → X) (hε : 0 < ε) :
    ∃ t : Fin (levels C ε) → ℝ, (∀ j, 0 ≤ t j) ∧ ∀ z,
      (∀ j, f.target (t j) ≤ f.value (u z) (t j) + ε) → f.Good (2*ε) (u z) := by
  classical
  choose w hw hb using fun z => f.witnesses ε (u z)
  have last (j : Fin (levels C ε)) :
      ∃ t : ℝ, 0 ≤ t ∧ ∀ z, f.level ε (w z) = j.val →
        w z ≤ t ∧ f.level ε (w z) = f.level ε t := by
    let s := Finset.univ.filter fun z => f.level ε (w z) = j.val
    by_cases hs : s.Nonempty
    · obtain ⟨z, hz, ht⟩ := s.exists_max_image w hs
      refine ⟨w z, hw z, ?_⟩
      intro i hi
      exact ⟨ht i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩),
        hi.trans (Finset.mem_filter.mp hz).2.symm⟩
    · exact ⟨0, le_rfl, fun z hz => (hs ⟨z,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩⟩).elim⟩
  choose t ht hd using last
  refine ⟨t, ht, ?_⟩
  intro z good
  by_contra bad
  let j : Fin (levels C ε) := ⟨_, f.level_lt hε _ (hw z)⟩
  obtain ⟨hle, he⟩ := hd j z rfl
  have hm := f.decreasing (u z) (hw z) (ht j) hle
  linarith only [hm, good j, f.gap hε (ht j) he, hb z bad]

/-- Apply the all-position estimate before passing to the hub
limit. This also bounds the limiting value at any other point. -/
theorem Good.atInfinity {f : Reading X C} {x : X} {a b : ℝ} (h : f.Good ε x)
    (ha : Tendsto f.target atTop (𝓝 a)) (hb : Tendsto (f.value x) atTop (𝓝 b)) :
    a ≤ b + ε :=
  le_of_tendsto_of_tendsto ha (hb.add_const _) ((eventually_ge_atTop 0).mono h)

end Reading

end
end SectionConjecture.LogBound.Hubs
