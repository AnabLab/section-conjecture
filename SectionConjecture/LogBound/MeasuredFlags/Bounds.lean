import SectionConjecture.LogBound.Register.Mass

/-!
# A uniform bound for the paired register

In §§15–17 the speed constant precedes the choice of a time
or a tolerance. Use the same ordinary size bound at every stage,
up to a fixed additive margin.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.MeasuredFlags

noncomputable section

open Active Active.Stage

variable {u v w : ℕ → ℕ} {c : ℕ} {U : Ultrafilter (Stage u v c)}
variable (hU : Tendsto Stage.world U.toFilter World.good)

private theorem compl_test (s : Set ℕ) :
    ∀ᵂ M, ∀ i : ★ ℕ, ¬ test s i → test sᶜ i := by
  eventually M =>
  intro i h
  unfold test at *
  transfer [h]
  exact h

/-- Projection to the ordinary indices preserves the ultrafilter.
No new refinement is needed when bounding the group sizes. -/
theorem indices_eq : ∃ L : Ultrafilter ℕ, L.toFilter = indices hU := by
  have := free hU
  refine ⟨Ultrafilter.of (indices hU), ?_⟩
  refine le_antisymm (Ultrafilter.of_le _) ?_
  intro s hs
  by_contra hn
  have ha : {q : Stage u v c | test (M := q.world) s q.i} ∉ U := hn
  have hb := Ultrafilter.compl_mem_iff_notMem.mpr ha
  have hc : sᶜ ∈ indices hU := by
    rw [mem]
    filter_upwards [hU.eventually (compl_test s), hb] with q h t
    exact h q.i t
  exact Ultrafilter.compl_mem_iff_notMem.mp (Ultrafilter.of_le (indices hU) hc) hs

/-- Ordinary bounded values converge along these same indices. -/
theorem ordinary_limit {f : ℕ → ℝ} {a b : ℝ}
    (hb : ∀ᶠ j in indices hU, f j ∈ Set.Icc a b) :
    ∃ z ∈ Set.Icc a b, Tendsto f (indices hU) (𝓝 z) := by
  obtain ⟨L, e⟩ := indices_eq hU
  rw [← e] at hb ⊢
  exact isCompact_Icc.ultrafilter_le_nhds' (L.map f) hb

/-- The cap is independent of the state, weights and the ultrafilter. -/
theorem uniform {A : ℕ → Type} [∀ j, AddCommGroup (A j)] [∀ j, Alphabet (A j)]
    {C : ℝ} (hc : ∀ᶠ j in indices hU, Register.cost u A j ≤ C) :
    ∀ᶠ q in U.toFilter, Register.Fits (M := q.world) u A q.i (C + 1) := by
  obtain ⟨r, hr, lim⟩ := ordinary_limit hU (a := 0) (b := C) (f := Register.cost u A)
    (hc.mono fun j h =>
      ⟨div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _), h⟩)
  obtain ⟨fin, h⟩ := of_limit hU lim
  filter_upwards [fin, h.eventually (gt_mem_nhds (hr.2.trans_lt (lt_add_one C))),
    hU.eventually (Register.total u A)] with q l hq hm
  let : World := q.world
  unfold Register.Fits Wire.Narrow
  rw [hm, trim_of_limited l, st_map_real]
  exact ⟨Limited.map_real _ _, hq.le⟩

end
end SectionConjecture.LogBound.MeasuredFlags
