import OAI.NumberTheory.Transcendence.VolumeComparison.Volume.Depth
import OAI.NumberTheory.Transcendence.VolumeComparison.Volume.TestBound
import SectionConjecture.LogBound.ReceiverRows.Row

/-!
# Entries and format of the receiver row

Equation (20.2) (`eq:biggate5`, trmark.tex 475–478) at the finite place, as in
trchoice.tex 108–116. An entry of the receiver row is zero, or a column scalar
times an entry of a block of the test, evaluated at the point of the torus. If
the slopes of the budget stay below the radii, an evaluated block is bounded by
its offset and its pole term at the radii (`Puiseux.Guard.op_le`). The column
scalars and their inverses, the entries of the right inverse, are bounded by
their scores.

The format of the row in signal units, resgrid.tex 220–231: by `TestBound`, the
cloud lies within `tick * k * N` of the origin, the log dimension of the columns
exceeds that of the rows by at most `N * log N`, and the square of the cloud
radius times the log dimension is at most `R ^ 2 * N ^ 3 * (4 * log N + 1)`.

* `norm_matrix_le`: bounds on these products bound the row.
* `norm_eval_le`: an evaluated block at a finite place.
* `lt_of_rounded`, `depth_le_of_rounded`: slopes and depths at rounded radii.
* `norm_le_of_scored`, `norm_inv_le_of_scored`: the column scalars at the
  finite place.
* `entrywiseNormBound_inverse`: the right inverse.
* `exists_wall_of_mem_bank_supp`, `log_card_bands_le`,
  `sq_mul_log_card_bands_le`: the format.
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

omit [Fintype C] [Nonempty C] [Fintype J] in
/-- **The inverse column scalars at the finite place.** If the scores are at most
`B`, the inverse of a scalar scored at temperature `t` with tolerance `ε` has norm
at most `exp ((B + ε) / t)`. -/
theorem norm_inv_le_of_scored [HasFullValueGroup] (T : VolumeComparison.Test M Y Q C J K)
    {I : Type} {u : Ultrafilter I} (D : LocalUltralimit p u) {t ε B : ℝ} (ht : 0 < t)
    {w : C → ℂ_[p]} (hw : T.Scored (.frost .full) t ε (D.ι ∘ w)) (hs : ∀ c, |T.score c| ≤ B)
    (c : C) : ‖(w c)⁻¹‖ ≤ Real.exp ((B + ε) / t) := by
  have h1 := hw.bound c
  have hn : (ValuationType.frost DenseValueField.full).v ((D.ι ∘ w) c) = ‖w c‖ :=
    D.norm_const (w c)
  rw [hn] at h1
  have hpos : 0 < ‖w c‖ := norm_pos_iff.mpr fun h0 => hw.nonzero c (by simp [h0])
  rw [norm_inv, ← Real.log_le_iff_le_exp (inv_pos.mpr hpos), Real.log_inv, le_div_iff₀ ht]
  linarith [(abs_le.mp h1).1, (abs_le.mp (hs c)).1]

omit [Fintype J] in
/-- The right inverse of the receiver row: its entries are inverse column scalars
or zero. -/
theorem entrywiseNormBound_inverse (T : VolumeComparison.Test M Y Q C J K) (w : C → ℂ_[p])
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ c, ‖(w c)⁻¹‖ ≤ B) :
    PadicSchanuel.LocalWeights.EntrywiseNormBound (inverse T w) B := by
  refine ⟨hB, fun k i => ?_⟩
  simp only [inverse, Matrix.of_apply]
  split_ifs
  · exact h _
  · simpa using hB

/-- The sites of a bank lie on the wall, within the radius of the layout. -/
theorem exists_wall_of_mem_bank_supp (m : PortLayout) {q : Plane} (hq : q ∈ m.bank.supp) :
    ∃ y, q = wall y ∧ |y| ≤ m.rad := by
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (m.bank_supp hq)
  exact ⟨y, rfl, m.le_rad hy⟩

omit [Fintype J] in
/-- The log dimension of the columns of the bands. -/
theorem log_card_bands :
    Real.log (Fintype.card (bands M Y C).port) =
      Y.card * Real.log (Fintype.card C) + Real.log (Fintype.card M.port) := by
  simp only [bands, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe]
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]

section Format

variable [NumberField K] {T : VolumeComparison.Test M Y Q C J K} {d : Level} {N₀ : ℝ}
  {e : J → ℕ+} {S : J → ℝ} {s : GrowthBudget K e}

/-- The flag columns add at most `N * log N` to the log dimension. -/
theorem log_card_bands_le (hr : T.TestBound d N₀ S s) :
    Real.log (Fintype.card (bands M Y C).port) ≤
      N₀ * Real.log N₀ + Real.log (Fintype.card M.port) := by
  have hc : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  have h1 : Real.log (Fintype.card C) ≤ Real.log N₀ := Real.log_le_log hc hr.cols
  have h2 : 0 ≤ Real.log (Fintype.card C) :=
    Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
  have h3 : (Y.card : ℝ) * Real.log (Fintype.card C) ≤ N₀ * Real.log N₀ :=
    mul_le_mul hr.flags h1 h2 (zero_le_one.trans hr.one)
  rw [log_card_bands]
  linarith

/-- **The cloud in signal units.** The square of the cloud radius `tick * k * N`
times the log dimension of the columns is at most
`R ^ 2 * N ^ 3 * (4 * log N + 1)`: the flags contribute at most `N * log N`, and
the modem `(R / k) ^ 2 * N / tick ^ 2` (`dim`), with `tick * k ≤ 2 * R`. -/
theorem sq_mul_log_card_bands_le (hr : T.TestBound d N₀ S s) :
    (d.lam * d.k * N₀) ^ 2 * Real.log (Fintype.card (bands M Y C).port) ≤
      d.R ^ 2 * (N₀ ^ 3 * (4 * Real.log N₀ + 1)) := by
  have hk := d.k_pos
  have hl := d.lam_pos
  have hN : 0 ≤ N₀ := zero_le_one.trans hr.one
  have hlN : 0 ≤ Real.log N₀ := Real.log_nonneg hr.one
  have hc : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  have h1 : (Y.card : ℝ) * Real.log (Fintype.card C) ≤ N₀ * Real.log N₀ :=
    mul_le_mul hr.flags (Real.log_le_log hc hr.cols)
      (Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)) hN
  have h2 : d.lam * d.k ≤ 2 * d.R := by
    have := d.lam_le
    rw [← mul_div_assoc, le_div_iff₀ hk] at this
    exact this
  have e1 : (d.lam * d.k * N₀) ^ 2 * (Y.card * Real.log (Fintype.card C)) ≤
      d.R ^ 2 * (4 * (N₀ ^ 3 * Real.log N₀)) := by
    calc (d.lam * d.k * N₀) ^ 2 * (Y.card * Real.log (Fintype.card C))
        ≤ (d.lam * d.k * N₀) ^ 2 * (N₀ * Real.log N₀) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (d.lam * d.k) ^ 2 * (N₀ ^ 3 * Real.log N₀) := by ring
      _ ≤ (2 * d.R) ^ 2 * (N₀ ^ 3 * Real.log N₀) := by gcongr
      _ = d.R ^ 2 * (4 * (N₀ ^ 3 * Real.log N₀)) := by ring
  have e2 : (d.lam * d.k * N₀) ^ 2 * Real.log (Fintype.card M.port) ≤ d.R ^ 2 * N₀ ^ 3 := by
    calc (d.lam * d.k * N₀) ^ 2 * Real.log (Fintype.card M.port)
        = (d.k * N₀) ^ 2 * (d.lam ^ 2 * Real.log (Fintype.card M.port)) := by ring
      _ ≤ (d.k * N₀) ^ 2 * ((d.R / d.k) ^ 2 * N₀) :=
          mul_le_mul_of_nonneg_left hr.dim (by positivity)
      _ = d.R ^ 2 * N₀ ^ 3 := by field_simp
  rw [log_card_bands]
  nlinarith

end Format

end
end SectionConjecture.LogBound.ReceiverRows
