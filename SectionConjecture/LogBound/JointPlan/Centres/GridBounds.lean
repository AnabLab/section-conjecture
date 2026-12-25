import SectionConjecture.LogBound.JointPlan.Centres.Tapes

/-!
# How the bounds pass to the grids

Lemma 17.1 (`lem:table`), `blueprint/Proof-RankTable.md`, "How do the bounds pass to the grids?".
These are the bounds on one grid position that `Input.of_tapes` and `Check.lower_of_tapes` take
from the slot rather than from the row.

* `le_swell`: at an exponent with positive standard part the active scale dominates `k`
  (`Gap.exp_rpow`), which bounds the chart entries in `Poly (swell k β)`.
* `Markers.abs_le`: the ambient markers are bounded by the range of the gauge, from the two
  diagonal entries of the gauge and its inverse.
* `abs_le_of_lowers_reflects`: with lowering and reflection every source marker equals an
  ambient marker in the support of its column, so the same bound holds on the source.
-/

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice
open RankTests PadCalculus Availability Active
open Matrix

variable [M : World] [Arith M] [BandRules M]
  {D E : Type} [DecidableEq D] [Fintype D] [DecidableEq E] [Fintype E] {k : ★ ℝ} {P : ℕ}

omit [BandRules M] in
/-- At an exponent with positive standard part the active scale dominates the arithmetic size. -/
theorem le_swell (hk : Huge k) {β : ★ ℝ} (hβ : 0 < st β) : k ≤ swell k β := by
  have h := (Gap.exp_rpow hk (limited_of_st_ne_zero hβ.ne') hβ).jump 1 (by norm_num)
  simpa using h

omit [DecidableEq D] [Fintype D] in
/-- The ambient marker bound from the two diagonal entries of the gauge and its inverse. -/
theorem Markers.abs_le (hk : Huge k) {Y : Case E} {v : E → ℝ} (hm : Markers k Y v)
    (hc : Both (Cost k P) Y.D) (j : E) : |v j| ≤ P := by
  obtain ⟨n, hn, hl⟩ := hm
  have hinv : (Y.D⁻¹ : GL E (★ ℝ)).val = Matrix.diagonal fun j => (twoRaised (n j))⁻¹.val := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [hn, Matrix.diagonal_mul_diagonal]
    simp
  have h₁ : Cost k P |(twoRaised (n j)).val| := by
    have h := hc.val j j
    rw [hn, Matrix.diagonal_apply_eq] at h
    exact h
  have h₂ : Cost k P |(twoRaised (n j))⁻¹.val| := by
    have h := hc.back j j
    rw [hinv, Matrix.diagonal_apply_eq] at h
    exact h
  have e₁ := (lg_cost hk (twoRaised (n j)).ne_zero _).1 h₁
  have e₂ := (lg_cost hk (twoRaised (n j))⁻¹.ne_zero _).1 h₂
  rw [← level_lg, hl j] at e₁
  rw [Units.val_inv_eq_inv_val, lg_inv, ← level_lg, hl j, map_neg, neg_neg] at e₂
  have hs := realEmbed.monotone'.strictMono_of_injective realEmbed.toRingHom.injective
  rw [_root_.abs_le]
  exact ⟨by linarith [hs.le_iff_le.1 e₁], hs.le_iff_le.1 e₂⟩

omit [BandRules M] [DecidableEq D] [DecidableEq E] [Fintype E] in
/-- With lowering and reflection, each source marker is an ambient marker in the support of its
column: reflect at its own marker on the basis vector, then lower. -/
theorem exists_eq_of_lowers_reflects {w : D → ℝ} {v : E → ℝ} {f : Matrix E D (★ ℝ)}
    (hl : Lowers w v f) (hr : Reflects w v f) (i : D) : ∃ j, f j i ≠ 0 ∧ v j = w i := by
  classical
  by_contra hne
  push Not at hne
  have h := hr (w i) (Pi.single i 1) (fun j hj => ?_) i le_rfl
  · simp at h
  · rw [mulVec_single_one]
    by_contra h0
    exact (hne j h0) (le_antisymm (hl j i h0) hj)

omit [BandRules M] [DecidableEq D] [DecidableEq E] [Fintype E] in
/-- The source markers inherit the ambient bound. -/
theorem abs_le_of_lowers_reflects {w : D → ℝ} {v : E → ℝ} {f : Matrix E D (★ ℝ)}
    (hl : Lowers w v f) (hr : Reflects w v f) (hv : ∀ j, |v j| ≤ P) (i : D) : |w i| ≤ P := by
  obtain ⟨j, -, hj⟩ := exists_eq_of_lowers_reflects hl hr i
  exact hj ▸ hv j

end
end SectionConjecture.LogBound.JointPlan.Centres
