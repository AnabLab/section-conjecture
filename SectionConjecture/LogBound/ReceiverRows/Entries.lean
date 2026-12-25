import OAI.NumberTheory.Transcendence.VolumeComparison.Volume.Depth
import SectionConjecture.LogBound.ReceiverRows.Row

/-!
# Entries of the receiver row

Equation (20.2) (`eq:biggate5`, trmark.tex 475–478) at the finite place, as in
trchoice.tex 108–116. An entry of the receiver row is zero, or a column scalar
times an entry of a block of the test, evaluated at the point of the torus. If
the slopes of the budget stay below the radii, an evaluated block is bounded by
its offset and its pole term at the radii (`Puiseux.Guard.op_le`). The column
scalars are bounded by their scores.

* `norm_matrix_le`: bounds on these products bound the row.
* `norm_eval_le`: an evaluated block at the finite place.
* `lt_of_rounded`, `depth_le_of_rounded`: slopes and depths at rounded radii.
* `norm_le_of_scored`: the column scalars at the finite place.
-/

namespace SectionConjecture.LogBound.ReceiverRows

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel.Presentation Schanuel.ThermalPrice PeriodBounds Tensor
open VolumeComparison VolumeComparison.GaussNorm VolumeComparison.PriceSelection
open VolumeComparison.Puiseux PadicSchanuel.LocalWeights
open Arith UnitGrid

variable {p N : ℕ} [Fact p.Prime] {M : PortLayout} {Y : Finset ℝ} {Q C J K : Type}
  [Field K] [Fintype C] [Nonempty C] [Fintype J]

section Matrix

variable (T : VolumeComparison.Test M Y Q C J K) (y : Y) (σ : K →+* ℂ_[p]) (w : C → ℂ_[p])
  (x : J → ℂ_[p]) (wind : J → ℕ) (slot : J → Fin N)

/-- An entry of the receiver row is zero, or a column scalar times an entry of a
block, evaluated at the point of the torus. So bounds on these products bound
the row. -/
theorem norm_matrix_le (z : Torus p N) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ q c (r r' : M.port),
      ‖w c‖ * ‖eval σ (fun j => x j * restrict slot z j ^ wind j) (T.block q c r r')‖ ≤ B)
    (i : Q × M.port) (k : (bands M Y C).port) :
    ‖matrix T y σ w x wind slot z i k‖ ≤ B := by
  obtain ⟨f, r'⟩ := k
  simp only [matrix, Matrix.of_apply, panel, vec, norm_mul]
  by_cases hf : ∃ c, f = fun _ => c
  · obtain ⟨c, rfl⟩ := hf
    rw [stitch_sync M Y _ T.nonempty]
    exact h i.1 c i.2 r'
  · simp only [not_exists] at hf
    rw [stitch_off M Y _ i (f, r') hf, eval_zero, norm_zero, mul_zero]
    exact hB

end Matrix

/-- **An evaluated block at a finite place.** If the slopes of the budget are
below the radii `W`, an entry of a block evaluated at a point with these radii is
at most the exponential of the offset plus the pole term `depth e W s.m`
(`Puiseux.Guard.op_le`). -/
theorem norm_eval_le [NumberField K] {X X' : Type} [Fintype X] [Fintype X'] {e : J → ℕ+}
    {s : GrowthBudget K e} {B : Matrix X X' (Puiseux J K)} (hB : s.Full B)
    {v : Option Nat.Primes} (hv : v ≠ none) (σ : K →+* completedAt v) {W : J → ℝ}
    {z : J → completedAt v} (hz : ∀ j, ‖z j‖ = rad e W j) (hh : ∀ j, s.h v σ j < W j)
    (r : X) (r' : X') :
    ‖eval σ z (B r r')‖ ≤ Real.exp (s.b v σ + depth e W s.m) := by
  have h := (hB.holds.guard v σ).op_le hB.pole ⟨fun j => (hz j).le, fun j _ => hz j⟩ hh
  simp only [hv, ↓reduceIte, add_zero] at h
  exact (entry_le_opNorm v (evalM σ z B) r r').trans h

/-- A slope below a quarter of the matched depth `S / A` is below a radius rounded
to within `1 / (2 * k)` of it, for `2 ≤ k`. -/
theorem lt_of_rounded {S A k h W : ℝ} (hS : 0 < S) (hA : 0 < A) (hk : 2 ≤ k)
    (hW : |W - S / A| ≤ 1 / (2 * k) * (S / A)) (hh : A * h / S < 1 / 4) : h < W := by
  have hq : 0 < S / A := div_pos hS hA
  have h1 : h < 1 / 4 * (S / A) := by
    rw [div_lt_iff₀ hS] at hh
    rw [← mul_div_assoc, lt_div_iff₀ hA]
    linarith
  have h2 : 1 / (2 * k) * (S / A) ≤ 1 / 4 * (S / A) := by
    gcongr
    linarith
  linarith [(abs_le.mp hW).1]

/-- At radii rounded to within `1 / (2 * k)` of the matched depths `S / A`, for
`2 ≤ k`, the depth of a nonnegative pole order is at most `5 / 4` times its depth
at `S`, divided by `A`. -/
theorem depth_le_of_rounded {e : J → ℕ+} {S W : J → ℝ} {A k : ℝ} {m : J → ℤ} (hA : 0 < A)
    (hk : 2 ≤ k) (hS : ∀ j, 0 ≤ S j) (hm : 0 ≤ m) (hW : Rounded S A k W) :
    depth e W m ≤ 5 / 4 / A * depth e S m := by
  rw [← depth_smul]
  refine depth_mono_left e (fun j => ?_) hm
  have h1 : 1 / (2 * k) * (S j / A) ≤ 1 / 4 * (S j / A) := by
    have := div_nonneg (hS j) hA.le
    gcongr
    linarith
  have h2 := (abs_le.mp (hW j)).2
  rw [Pi.smul_apply, smul_eq_mul, show 5 / 4 / A * S j = 5 / 4 * (S j / A) by ring]
  linarith

omit [Fintype C] [Nonempty C] [Fintype J] in
/-- **The column scalars at the finite place.** If the scores are at most `B`, a
scalar scored at temperature `t` with tolerance `ε` has norm at most
`exp ((B + ε) / t)`. -/
theorem norm_le_of_scored [HasFullValueGroup] (T : VolumeComparison.Test M Y Q C J K)
    {I : Type} {u : Ultrafilter I} (D : LocalUltralimit p u) {t ε B : ℝ} (ht : 0 < t)
    {w : C → ℂ_[p]} (hw : T.Scored (.frost .full) t ε (D.ι ∘ w)) (hs : ∀ c, |T.score c| ≤ B)
    (c : C) : ‖w c‖ ≤ Real.exp ((B + ε) / t) := by
  have h1 := hw.bound c
  have hn : (ValuationType.frost DenseValueField.full).v ((D.ι ∘ w) c) = ‖w c‖ :=
    D.norm_const (w c)
  rw [hn] at h1
  have hpos : 0 < ‖w c‖ := norm_pos_iff.mpr fun h0 => hw.nonzero c (by simp [h0])
  rw [← Real.log_le_iff_le_exp hpos, le_div_iff₀ ht]
  linarith [(abs_le.mp h1).2, (abs_le.mp (hs c)).2]

end
end SectionConjecture.LogBound.ReceiverRows
