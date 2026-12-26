import SectionConjecture.LogBound.ArchDecay.Gates
import SectionConjecture.LogBound.ScalarGates.RelativeRun
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.OperatorBounds
import OAI.NumberTheory.Transcendence.Schanuel.Leakage.AnalyticData
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.CellPush
import OAI.NumberTheory.Transcendence.Schanuel.Pairing.Approximation

/-!
# Centred rescalings of the fresh modes

Part of #2722 (the relative jets of the complex step, Proof-ScalarEnergy §4).

The arithmetic leg of a scalar step from `a` to `b` is `S_b T S_a⁻¹`, with
`S_c = diag(c^k)_{k < D}` on the fresh mode (`ScalarGates.modeScale`). The rescaling `S_c`
changes the normalized log determinant by `t (D - 1) log |c| / 2`. This need not tend to
zero, so `S_c` is not a gate of the presentation. Dividing by the scalar `exp (s / t)`,
with `s` the ultralimit of that quantity, gives a gate that moves the origin cell by at most
the bound on the log determinant.

* `centredMat`: the matrix `exp (-s / t) • diag(c^k)`, with its operator norm
  (`norm_centredMat_le`) and determinant (`log_det_centredMat`).
* `centered_mode`: `S_{a_j} = exp (s / t_j) • g_j` for a gate `g` with `|s| ≤ A` that moves
  the origin cell by at most `A`.
* `conj_mat`, `conj_cold_le`, `exists_conjugated`: the conjugated gate
  `d' = (g_a⁻¹ ⊗ 1) ⨟ d ⨟ (g_b ⊗ 1)`. Its matrices are
  `exp ((s_a - s_b) / t) • (S_b ⊗ 1) d (S_a⁻¹ ⊗ 1)`. On arbitrary model endpoints with
  cold fresh mode, it moves by at most the additive model bound plus the two mode costs on
  the cold slot. The passage to finite cells is separate: the paid charts have their own,
  and `conj_dist_le_of_seat` passes through a `Pairing.Seat`. No splitting of the finite
  cells is used.
* `pushes_shift`: a scalar multiple `exp (s / t) • T` of a gate pushes a cell onto the
  image under `T`, shifted by `s`. The raw prices can therefore stay the raw matrices.
* `pushes_read_bump`: the same push of the reading of a term is the gate `T` on the term
  with all leaf shifts raised by `s` (`Term.read_bump`), with the same term shape.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.BoundaryCosts

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel Schanuel.Presentation Schanuel.Circuit Schanuel.ShiftedLattice Filter Topology
open ScalarGates (modeScale)
open Schanuel.Leakage (mode)
open scoped Kronecker Matrix.Norms.L2Operator

/-! ### The centred matrices -/

/-- The rescaling `diag(c^k)` of `D` modes, divided by `exp (s / t)`. -/
def centredMat (D : ℕ) (t s : ℝ) (c : ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  Matrix.diagonal fun k => (Real.exp (-s / t) : ℂ) * c ^ (k : ℕ)

theorem centredMat_eq (D : ℕ) (t s : ℝ) (c : ℂ) :
    centredMat D t s c = (Real.exp (-s / t) : ℂ) • modeScale D c := by
  rw [centredMat, modeScale, ← Matrix.diagonal_smul]
  rfl

theorem modeScale_eq_smul (D : ℕ) (t s : ℝ) (c : ℂ) :
    modeScale D c = (Real.exp (s / t) : ℂ) • centredMat D t s c := by
  rw [centredMat_eq, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add, neg_div,
    add_neg_cancel, Real.exp_zero, Complex.ofReal_one, one_smul]

theorem centredMat_mul (D : ℕ) (t s : ℝ) {c : ℂ} (hc : c ≠ 0) :
    centredMat D t s c * centredMat D t (-s) c⁻¹ = 1 := by
  rw [centredMat, centredMat, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext k
  rw [mul_mul_mul_comm, ← Complex.ofReal_mul, ← Real.exp_add, neg_neg, neg_div,
    neg_add_cancel, Real.exp_zero, Complex.ofReal_one, one_mul, ← mul_pow,
    mul_inv_cancel₀ hc, one_pow]

/-- The operator norm of `exp (-s / t) • diag(c^k)` is the largest of the two extreme
entries `exp (-s / t)` and `exp (-s / t) |c|^(D-1)`. -/
theorem norm_centredMat_le {D : ℕ} {t s r : ℝ} {c : ℂ} (ht : 0 < t) (hc : c ≠ 0)
    (h₁ : -s ≤ r) (h₂ : t * ((D : ℝ) - 1) * Real.log ‖c‖ - s ≤ r) :
    ‖centredMat D t s c‖ ≤ Real.exp (r / t) := by
  rw [centredMat, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr fun k => ?_
  have hk : ((k : ℕ) : ℝ) ≤ (D : ℝ) - 1 := by
    have : ((k : ℕ) : ℝ) + 1 ≤ D := by exact_mod_cast k.isLt
    linarith
  have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have he : (-s + t * ((k : ℕ) * Real.log ‖c‖)) / t = -s / t + (k : ℕ) * Real.log ‖c‖ := by
    rw [add_div, mul_div_cancel_left₀ _ ht.ne']
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    ← Real.exp_log hpos, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, ← he,
    div_le_div_iff_of_pos_right ht]
  rcases le_total 0 (Real.log ‖c‖) with hl | hl
  · nlinarith [mul_nonneg (sub_nonneg.mpr hk) (mul_nonneg ht.le hl)]
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ht.le (Nat.cast_nonneg (k : ℕ))) hl]

theorem sum_fin_cast (D : ℕ) [NeZero D] :
    ∑ k : Fin D, ((k : ℕ) : ℝ) = D * ((D : ℝ) - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => (k : ℝ)) D]
  have h := congrArg (Nat.cast : ℕ → ℝ) (Finset.sum_range_id_mul_two D)
  push_cast [Nat.cast_sub (NeZero.one_le : 1 ≤ D)] at h
  linarith

/-- The temperature-scaled mean log determinant of the centred matrix. -/
theorem log_det_centredMat {D : ℕ} [NeZero D] {t s : ℝ} {c : ℂ} (ht : 0 < t) (hc : c ≠ 0) :
    t * Real.log ‖(centredMat D t s c).det‖ / D =
      -s + t * ((D : ℝ) - 1) / 2 * Real.log ‖c‖ := by
  have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hD : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D)
  rw [centredMat, Matrix.det_diagonal, norm_prod, Real.log_prod]
  · simp only [norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [Finset.sum_congr rfl fun k _ => Real.log_mul (Real.exp_pos _).ne'
      (pow_pos hpos _).ne']
    simp only [Real.log_exp, Real.log_pow]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_mul, sum_fin_cast]
    field_simp
  · intro k _
    exact norm_ne_zero_iff.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
      (pow_ne_zero _ hc))

/-- A bounded real sequence has a limit along an ultrafilter, with the same bound. -/
theorem exists_tendsto_of_abs_le {ι : Type} (U : Ultrafilter ι) (f : ι → ℝ) {A : ℝ}
    (h : ∀ᶠ j in U, |f j| ≤ A) : ∃ s, |s| ≤ A ∧ Tendsto f U (𝓝 s) := by
  obtain ⟨s, hs, hl⟩ := (isCompact_Icc (a := -A) (b := A)).ultrafilter_le_nhds (U.map f)
    (by
      rw [Ultrafilter.coe_map, le_principal_iff]
      exact h.mono fun j hj => abs_le.mp hj)
  rw [Ultrafilter.coe_map] at hl
  exact ⟨s, abs_le.mpr hs, hl⟩

/-! ### The centred gate -/

variable {ι : Type} {W : Env ι}

/-- **The centred rescaling of the fresh mode.** If the log determinant change
`t_j (D_j - 1) |log |a_j|| / 2` of `S_{a_j}` is eventually at most `A`, then
`S_{a_j} = exp (s / t_j) • g_j` for a gate `g` and a constant `|s| ≤ A`, and `g` moves the
origin cell by at most `A`. -/
theorem centered_mode [Presentation.Sound] [HasCellAction]
    {D : ι → ℕ} [∀ j, NeZero (D j)] {A : ℝ}
    (a : ι → ℂˣ) (h : ∀ᶠ j in W.U, W.t j * ((D j : ℝ) - 1) / 2 *
      |Real.log ‖(a j : ℂ)‖| ≤ A) :
    ∃ (s : ℝ) (g : mode W.thermalScale D ⇝ mode W.thermalScale D), |s| ≤ A ∧
      (∀ j, modeScale (D j) (a j : ℂ) = (Real.exp (s / W.t j) : ℂ) • g.mat j) ∧
      (∀ j, g.mat j = centredMat (D j) (W.t j) s (a j : ℂ)) ∧
      (∀ j, g.back j = centredMat (D j) (W.t j) (-s) ((a j : ℂ))⁻¹) ∧
      dist (run g (cellO W (mode W.thermalScale D))) (cellO W (mode W.thermalScale D)) ≤ A := by
  set L : ι → ℝ := fun j => W.t j * ((D j : ℝ) - 1) / 2 * Real.log ‖(a j : ℂ)‖ with hL
  have hLA : ∀ᶠ j in W.U, |L j| ≤ A := h.mono fun j hj => by
    have hD : (0 : ℝ) ≤ (D j : ℝ) - 1 := by
      have : (1 : ℝ) ≤ D j := by exact_mod_cast NeZero.one_le
      linarith
    have ht := W.t_pos j
    rw [hL, abs_mul, abs_of_nonneg (by positivity : 0 ≤ W.t j * ((D j : ℝ) - 1) / 2)]
    exact hj
  obtain ⟨s, hs, hlim⟩ := exists_tendsto_of_abs_le W.U L hLA
  have ha : ∀ j, (a j : ℂ) ≠ 0 := fun j => (a j).ne_zero
  have hainv : ∀ j, Real.log ‖((a j : ℂ))⁻¹‖ = -Real.log ‖(a j : ℂ)‖ := fun j => by
    rw [norm_inv, Real.log_inv]
  -- the two extreme exponents, along the filter
  have hext : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in W.U,
      W.t j * ((D j : ℝ) - 1) * Real.log ‖(a j : ℂ)‖ - s ≤ A + ε ∧
      W.t j * ((D j : ℝ) - 1) * Real.log ‖((a j : ℂ))⁻¹‖ - -s ≤ A + ε := by
    intro ε hε
    filter_upwards [hlim (Metric.ball_mem_nhds s (half_pos hε))] with j hj
    rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, abs_lt] at hj
    have hsA := abs_le.mp hs
    rw [hainv]
    simp only [hL] at hj
    constructor <;> nlinarith
  set M : Mats (mode W.thermalScale D).toFrame (mode W.thermalScale D) :=
    fun j => centredMat (D j) (W.t j) s (a j : ℂ)
  set N : Mats (mode W.thermalScale D).toFrame (mode W.thermalScale D) :=
    fun j => centredMat (D j) (W.t j) (-s) ((a j : ℂ))⁻¹
  have hMN : ∀ j, M j * N j = 1 := fun j => centredMat_mul _ _ _ (ha j)
  have hnorm : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in W.U,
      ‖M j‖ ≤ Real.exp ((A + ε) / W.t j) ∧ ‖N j‖ ≤ Real.exp ((A + ε) / W.t j) := by
    intro ε hε
    have hsA := abs_le.mp hs
    filter_upwards [hext ε hε] with j hj
    exact ⟨norm_centredMat_le (W.t_pos j) (ha j) (by linarith) hj.1,
      norm_centredMat_le (W.t_pos j) (inv_ne_zero (ha j)) (by linarith) hj.2⟩
  have hdet : Tendsto (fun j => W.thermalScale.temp j * Real.log ‖(M j).det‖ /
      Fintype.card ((mode W.thermalScale D) j)) W.U (𝓝 0) := by
    have he : ∀ j, W.thermalScale.temp j * Real.log ‖(M j).det‖ /
        Fintype.card ((mode W.thermalScale D) j) = -s + L j := fun j => by
      simp only [Fintype.card_fin]
      exact log_det_centredMat (W.t_pos j) (ha j)
    simp only [he]
    simpa using (tendsto_const_nhds (x := -s)).add hlim
  let g : mode W.thermalScale D ⇝ mode W.thermalScale D :=
    ⟨M, N, MatrixIso.OK.of_operator_bounds _ M N hMN ⟨A + 1, hnorm 1 one_pos⟩ hdet⟩
  refine ⟨s, g, hs, fun j => modeScale_eq_smul _ (W.t j) s _, fun _ => rfl,
    fun _ => rfl, ?_⟩
  have hw : ArchDecay.Within g A :=
    ⟨fun ε hε => (hnorm ε hε).mono fun _ hj => hj.1,
      fun ε hε => (hnorm ε hε).mono fun _ hj => hj.2⟩
  have := hw.strip
  rw [ScanReading.enter_eq] at this
  exact this.dist_le

/-! ### The conjugated gate -/

section Conjugated

variable {D : ι → ℕ} [∀ j, NeZero (D j)] {V : ThermalReg W.thermalScale}

/-- **The conjugated gate, matrices.** Conjugating a gate on the fresh modes and labels by
two centred rescalings is the rescaled gate `(S_b ⊗ 1) d (S_a⁻¹ ⊗ 1)`, up to the scalar
`exp ((s_b - s_a) / t)`. -/
theorem conj_mat (d : mode W.thermalScale D ◇ V ⇝ mode W.thermalScale D ◇ V)
    (ga gb : mode W.thermalScale D ⇝ mode W.thermalScale D) {sa sb : ℝ} {a b : ι → ℂˣ}
    (hga : ∀ j, ga.back j = centredMat (D j) (W.t j) (-sa) ((a j : ℂ))⁻¹)
    (hgb : ∀ j, gb.mat j = centredMat (D j) (W.t j) sb (b j : ℂ)) (j : ι) :
    (TorusCovariance.scaleModes (m := V j) (D j) (b j)).val * d.mat j *
        (TorusCovariance.scaleModes (m := V j) (D j) (a j)).inv =
      (Real.exp ((sb - sa) / W.t j) : ℂ) • ((invG ga ⨷ idG) ⨟ d ⨟ (gb ⨷ idG)).mat j := by
  simp only [hga, hgb, centredMat_eq, TorusCovariance.scaleModes, Units.val_inv_eq_inv_val,
    Matrix.smul_kronecker, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.exp_add, ← Real.exp_add,
    show (sb - sa) / W.t j + (-(-sa) / W.t j + -sb / W.t j) = 0 by ring, Real.exp_zero,
    Complex.ofReal_one, one_smul]

/-- The inverse of a gate moves a point as far as the gate does. -/
theorem dist_run_invG {R : Type*} [Circuit.GateSystem R] {Z : R → Type*}
    [∀ A, MetricSpace (Z A)] [Circuit.Wires Z] [Circuit.IsometricGates Z] {A : R}
    (g : A ⇝ A) (x : Z A) :
    dist (run (invG g) x) x = dist (run g x) x := by
  rw [← dist_run g, run_inv', dist_comm]

variable {E : ThermalSystem W.thermalScale}

/-- A gate on the fresh mode alone moves a state with cold fresh mode as far as it moves
the cold state. -/
theorem dist_run_par_cold (g : mode W.thermalScale D ⇝ mode W.thermalScale D)
    (X : StateLimit E V) :
    dist (run (g ⨷ idG) (StateLimit.cold E (mode W.thermalScale D) ⊠ X))
        (StateLimit.cold E (mode W.thermalScale D) ⊠ X) =
      dist (run g (StateLimit.cold E (mode W.thermalScale D)))
        (StateLimit.cold E (mode W.thermalScale D)) := by
  rw [run_par, run_id, dist_pack_right]

/-- **The conjugated gate, model distance.** On arbitrary model endpoints with cold fresh
mode, suppose the gate `d` moves the two states by at most `ε`, and the two rescalings
move the cold mode by at most `A` and `B`. Then the conjugated gate moves them by at most
`ε + A + B`. -/
theorem conj_cold_le (d : mode W.thermalScale D ◇ V ⇝ mode W.thermalScale D ◇ V)
    (ga gb : mode W.thermalScale D ⇝ mode W.thermalScale D) (X : Bool → StateLimit E V)
    {ε A B : ℝ}
    (hmodel : dist (run d (StateLimit.cold E (mode W.thermalScale D) ⊠ X false))
      (StateLimit.cold E (mode W.thermalScale D) ⊠ X true) ≤ ε)
    (ha : dist (run ga (StateLimit.cold E (mode W.thermalScale D)))
      (StateLimit.cold E (mode W.thermalScale D)) ≤ A)
    (hb : dist (run gb (StateLimit.cold E (mode W.thermalScale D)))
      (StateLimit.cold E (mode W.thermalScale D)) ≤ B) :
    dist (run ((invG ga ⨷ idG) ⨟ d ⨟ (gb ⨷ idG))
        (StateLimit.cold E (mode W.thermalScale D) ⊠ X false))
      (StateLimit.cold E (mode W.thermalScale D) ⊠ X true) ≤ ε + A + B := by
  set u := StateLimit.cold E (mode W.thermalScale D) ⊠ X false
  set v := StateLimit.cold E (mode W.thermalScale D) ⊠ X true
  have h₁ : dist (run (invG ga ⨷ idG) u) u ≤ A := by
    rw [dist_run_par_cold, dist_run_invG]
    exact ha
  have h₂ : dist (run (gb ⨷ idG) v) v ≤ B := by
    rw [dist_run_par_cold]
    exact hb
  have h₃ : dist (run ((invG ga ⨷ idG) ⨟ d ⨟ (gb ⨷ idG)) u) v ≤
      dist (run (invG ga ⨷ idG) u) u + dist (run d u) v + dist (run (gb ⨷ idG) v) v := by
    rw [run_seq, run_seq]
    refine (dist_triangle4 _ (run (gb ⨷ idG) (run d u)) (run (gb ⨷ idG) v) _).trans ?_
    rw [dist_run, dist_run, dist_run]
  linarith

/-- **The conjugated gate.** Take the arithmetic leg `S_b d S_a⁻¹` of a step whose two
rescalings change the log determinant by at most `A` and `B`. Then there is a gate `d'`
with `S_b d S_a⁻¹ = exp ((s_b - s_a) / t) • d'`, `|s_a| ≤ A` and `|s_b| ≤ B`. On the
model endpoints, `d'` moves by at most the model bound of `d` plus `A + B`. The hypothesis
`hcold` compares the cold mode of the model with the finite origin cell. For the motor of
the paid charts it is an equality. -/
theorem exists_conjugated [Presentation.Sound] [HasCellAction]
    (d : mode W.thermalScale D ◇ V ⇝ mode W.thermalScale D ◇ V) (a b : ι → ℂˣ)
    (X : Bool → StateLimit E V) {ε A B : ℝ}
    (hmodel : dist (run d (StateLimit.cold E (mode W.thermalScale D) ⊠ X false))
      (StateLimit.cold E (mode W.thermalScale D) ⊠ X true) ≤ ε)
    (hcold : ∀ g : mode W.thermalScale D ⇝ mode W.thermalScale D,
      dist (run g (StateLimit.cold E (mode W.thermalScale D)))
          (StateLimit.cold E (mode W.thermalScale D)) ≤
        dist (run g (cellO W (mode W.thermalScale D))) (cellO W (mode W.thermalScale D)))
    (hA : ∀ᶠ j in W.U, W.t j * ((D j : ℝ) - 1) / 2 * |Real.log ‖(a j : ℂ)‖| ≤ A)
    (hB : ∀ᶠ j in W.U, W.t j * ((D j : ℝ) - 1) / 2 * |Real.log ‖(b j : ℂ)‖| ≤ B) :
    ∃ (sa sb : ℝ) (d' : mode W.thermalScale D ◇ V ⇝ mode W.thermalScale D ◇ V),
      |sa| ≤ A ∧ |sb| ≤ B ∧
      (∀ j, (TorusCovariance.scaleModes (m := V j) (D j) (b j)).val * d.mat j *
          (TorusCovariance.scaleModes (m := V j) (D j) (a j)).inv =
        (Real.exp ((sb - sa) / W.t j) : ℂ) • d'.mat j) ∧
      dist (run d' (StateLimit.cold E (mode W.thermalScale D) ⊠ X false))
        (StateLimit.cold E (mode W.thermalScale D) ⊠ X true) ≤ ε + A + B := by
  obtain ⟨sa, ga, hsa, -, -, hga, ha⟩ := centered_mode a hA
  obtain ⟨sb, gb, hsb, -, hgb, -, hb⟩ := centered_mode b hB
  exact ⟨sa, sb, _, hsa, hsb, conj_mat d ga gb hga hgb,
    conj_cold_le d ga gb X hmodel ((hcold ga).trans ha) ((hcold gb).trans hb)⟩

/-! #### Passing to finite cells through a seat

A different transfer, through a `Pairing.Seat`. The paid charts use their own transfer
instead, which gives `hcold` above as an equality. -/

variable [Presentation.Sound] [HasCellAction] [Circuit.Stabilize.{1, 1}] [Disk.HasSystem]
  [Disk.AtHeat W]

/-- Through a seat, the cold mode of the model moves at most as far as the origin cell. -/
theorem seat_cold_le (seat : Pairing.Seat W E)
    (g : mode W.thermalScale D ⇝ mode W.thermalScale D) :
    dist (run g (StateLimit.cold E (mode W.thermalScale D)))
        (StateLimit.cold E (mode W.thermalScale D)) ≤
      dist (run g (cellO W (mode W.thermalScale D))) (cellO W (mode W.thermalScale D)) := by
  have h := ((seat.on_cold (mode W.thermalScale D)).run g).left_le
    (seat.on_cold (mode W.thermalScale D))
  rw [← Circuit.Stable.pure_basePt, ← Circuit.Stable.pure_run, Circuit.Stable.dist_pure,
    zero_add, zero_add] at h
  exact h

/-- The conjugated gate on finite cells seated at the two model endpoints. -/
theorem conj_dist_le_of_seat (seat : Pairing.Seat W E)
    (d : mode W.thermalScale D ◇ V ⇝ mode W.thermalScale D ◇ V)
    (ga gb : mode W.thermalScale D ⇝ mode W.thermalScale D)
    (X : Bool → StateLimit E V) (z : Bool → Cell W (mode W.thermalScale D ◇ V))
    (δ : Bool → ℝ) {ε A B : ℝ}
    (hz : ∀ c, seat.On (δ c) (StateLimit.cold E (mode W.thermalScale D) ⊠ X c)
      (Circuit.Stable.pure (z c)))
    (hmodel : dist (run d (StateLimit.cold E (mode W.thermalScale D) ⊠ X false))
      (StateLimit.cold E (mode W.thermalScale D) ⊠ X true) ≤ ε)
    (ha : dist (run ga (cellO W (mode W.thermalScale D))) (cellO W (mode W.thermalScale D)) ≤ A)
    (hb : dist (run gb (cellO W (mode W.thermalScale D))) (cellO W (mode W.thermalScale D)) ≤ B) :
    dist (run ((invG ga ⨷ idG) ⨟ d ⨟ (gb ⨷ idG)) (z false)) (z true) ≤
      δ false + δ true + (ε + A + B) := by
  have key := ((hz false).run ((invG ga ⨷ idG) ⨟ d ⨟ (gb ⨷ idG))).right_le (hz true)
  rw [← Circuit.Stable.pure_run, Circuit.Stable.dist_pure] at key
  exact key.trans (add_le_add le_rfl (conj_cold_le d ga gb X hmodel
    ((seat_cold_le seat ga).trans ha) ((seat_cold_le seat gb).trans hb)))

end Conjugated

/-! ### Scalar multiples of gates and the raw prices -/

variable [Presentation.Sound] [HasCellAction]
  {X Y : ThermalReg W.thermalScale}

omit [HasCellAction] in
/-- Shifting a cell is pushing it by the scalar `exp (s / t)`. -/
theorem pushes_shift_self (x : Cell W X) (s : ℝ) :
    Pushes x (shift x s) (fun j => dilation (W.t j) s (X j)) :=
  ⟨ComparableDims.refl _, fun _ => Surj.dilation _ _ _, by
    rw [Lat.rescale_self, Cell.val_shift, Lat.shift_eq]⟩

/-- **A scalar multiple of a gate.** The raw matrix `exp (s / t) • T` pushes a cell onto
its image under `T`, shifted by `s`. -/
theorem pushes_run_shift (T : X ⇝ Y) (x : Cell W X) (s : ℝ) :
    Pushes x (shift (run T x) s) (fun j => (Real.exp (s / W.t j) : ℂ) • T.mat j) :=
  ((Cell.pushes_run T x).trans (pushes_shift_self _ s)).congr fun j => by
    rw [dilation, Matrix.smul_mul, Matrix.one_mul]

/-- Gates commute with shifts of cells. -/
theorem run_shift_cell (T : X ⇝ Y) (x : Cell W X) (s : ℝ) :
    run T (shift x s) = shift (run T x) s :=
  (Cell.pushes_run T (shift x s)).unique ((Cell.pushes_run T x).shift s)

/-- **The auxiliary witness of a raw price.** Pushing the reading of a term by the raw
matrix `exp (s / t) • T` gives the gate `T` applied to the reading of the term with every
leaf shift raised by `s`. The term shape is unchanged. -/
theorem pushes_read_bump {α : Type*} (T : X ⇝ Y) (f : α → Cell W X) (u : Pairing.Term α)
    (s : ℝ) :
    Pushes (u.read f) (run T ((u.bump s).read f))
      (fun j => (Real.exp (s / W.t j) : ℂ) • T.mat j) := by
  rw [Pairing.Term.read_bump, run_shift_cell]
  exact pushes_run_shift T _ s

/-- `pushes_run_shift` for the gate entering a cell. -/
theorem pushes_shift (T : X ⇝ X) (x : Cell W X) (s : ℝ) :
    Pushes x (shift (T.enter x) s) (fun j => (Real.exp (s / W.t j) : ℂ) • T.mat j) := by
  rw [ScanReading.enter_eq]
  exact pushes_run_shift T x s

end

end SectionConjecture.LogBound.BoundaryCosts
