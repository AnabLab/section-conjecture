import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.FourierActionProof
import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.ScalarRestriction
import SectionConjecture.LogBound.FullRows.Interface

/-!
# Fourier conjugation of the gates in all variables

`trmean.tex`, proof of Lemma `lem:compile5`: "the leaf gates on full arrays are Fourier
conjugates of the sampled operators for a single marking"; `trchoice.tex` §23.1 item 4: "the
coefficient matrix after Fourier conjugation has a cyclic shift on each term, with unchanged
norm", and l.22–28: neither the cyclic shifts nor the permutations need fields of degree growing
with the cloud.

openai/math's `FourierGates.Pump.pump` does this for `Puiseux Bool K`: the sampling variable
`s` is phased by all `n`-th roots and the root of the cusp variable by all `d`-th roots, and
after the unitary Fourier change on the sample index the matrix is again a Puiseux matrix whose
coefficient of `i` is `kick (i s) ⊗ flag ζ (i w) ⊗ (coefficient of i)`. Here the same is done
for Puiseux series in any finite set of variables `J`, with a sampling variable `js` and a cusp
root variable `jc`; the other variables (the chart or `Δ` coordinates, the errors, the arc
variable) are left unchanged. All of `Pump.Cert` carries over:

* coefficients, products and the unit (`coeffM_pump`, `pump_mul`, `pump_one`), so units go to
  units (`pumpU`);
* the cyclic shift and the branch factor have operator norm one at every place
  (`Pump.kick_op`, `Pump.flag_op`), so poles, coefficient bounds and `Bulk` are unchanged
  (`pole_pump`, `guard_pump`, `bulk_pump`), and so are `GrowthBudget.Full`, `Carries`
  (`full_pump`, `carries_pumpU`) and `FullRows.Stored` (`stored_pumpU`), with the same budget;
* only a primitive `d`-th root `ζ` of the coefficient field is used, with `d` the root order of
  the cusp variable, fixed at `k`; the `n`-th roots of the sampling variable are not needed;
* absolute convergence and the evaluation identity: the evaluation of the conjugated matrix is
  the Fourier change `prism` of the evaluations at all phased arguments (`absolute_pump`,
  `absolute_read`, `pump_eval`), with the determinant and branch reordering facts of openai/math
  (`Pump.det_prism`, `reorder`).
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.FourierPump

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds FourierGates Arith Schanuel Window VolumeComparison Puiseux Matrix
  Filter
open scoped Kronecker

variable {J K X Y : Type} [Field K] (js jc : J) (ζ : K) (n d : ℕ) [NeZero n]

/-- **Fourier conjugation** of a Puiseux matrix in the variables `J`: the coefficient of `i`
is the cyclic shift by the sampling exponent `i js`, times the branch factor of the cusp
exponent `i jc`, times the original coefficient. -/
def pump (M : Matrix X Y (Puiseux J K)) :
    Matrix (Pump.Hub n d X) (Pump.Hub n d Y) (Puiseux J K) :=
  .of fun x y => ⟨fun i =>
      (Pump.kick K n (i js) ⊗ₖ (Pump.flag ζ d (i jc) ⊗ₖ coeffM M i)) x y,
    (M x.2.2 y.2.2).isPWO_support.mono fun i hi h0 => hi (by simp [h0])⟩

theorem coeffM_pump (M : Matrix X Y (Puiseux J K)) (i : J → ℤ) :
    coeffM (pump js jc ζ n d M) i =
      Pump.kick K n (i js) ⊗ₖ (Pump.flag ζ d (i jc) ⊗ₖ coeffM M i) := rfl

theorem viaCoeff {M N : Matrix X Y (Puiseux J K)}
    (h : ∀ i, coeffM M i = coeffM N i) : M = N := by
  ext x y i
  exact congrArg (fun A => A x y) (h i)

theorem pump_C (M : Matrix X Y K) :
    pump js jc ζ n d (M.map HahnSeries.C) = (1 ⊗ₖ (1 ⊗ₖ M)).map HahnSeries.C := by
  classical
  refine viaCoeff fun i => ?_
  rw [coeffM_pump, coeffM_C, coeffM_C]
  split
  · subst i; simp
  · simp

theorem pump_one [DecidableEq X] :
    pump js jc ζ n d (1 : Matrix X X (Puiseux J K)) = 1 := by
  simpa using pump_C js jc ζ n d (1 : Matrix X X K)

theorem pump_mul [Fintype X] (hz : ζ ≠ 0) (M N : Matrix X X (Puiseux J K)) :
    pump js jc ζ n d (M * N) = pump js jc ζ n d M * pump js jc ζ n d N := by
  classical
  apply viaCoeff
  intro i
  obtain ⟨s, h, h'⟩ := ((eventually_coeffM_mul M N i).and
    (eventually_coeffM_mul (pump js jc ζ n d M) (pump js jc ζ n d N) i)).exists
  rw [coeffM_pump, h, h']
  simp_rw [coeffM_pump, ← mul_kronecker_mul, ← Pump.kick_add,
    ← Pump.flag_add _ _ hz, Pi.sub_apply, add_sub_cancel]
  ext
  simp [Matrix.sum_apply, Finset.mul_sum]

/-- Poles are unchanged. -/
theorem pole_pump {m : J → ℤ} {M : Matrix X Y (Puiseux J K)} (hm : Pole m M) :
    Pole m (pump js jc ζ n d M) :=
  fun i hi => hm i fun h0 => hi (by rw [coeffM_pump, h0]; simp)

/-! ## Norms and bulk -/

section Norms

variable (v : Option Nat.Primes) (σ : K →+* completedAt v)

theorem coeff_map (M : Matrix X Y (Puiseux J K)) (i : J → ℤ) :
    (coeffM (pump js jc ζ n d M) i).map σ =
      ((Pump.kick K n (i js)).map σ) ⊗ₖ
        (((Pump.flag ζ d (i jc)).map σ) ⊗ₖ ((coeffM M i).map σ)) := by
  rw [coeffM_pump]
  ext
  simp

variable [NeZero d] (h : IsPrimitiveRoot ζ d)
include h

/-- The coefficients keep their operator norms at every place. -/
theorem coeff_op [Fintype X] [Fintype Y] (M : Matrix X Y (Puiseux J K)) (i : J → ℤ) :
    opNorm v ((coeffM (pump js jc ζ n d M) i).map σ) = opNorm v ((coeffM M i).map σ) := by
  rw [coeff_map, opNorm_kron, opNorm_kron, Pump.kick_op n v σ, Pump.flag_op ζ d v σ h,
    one_mul, one_mul]

variable [Fintype J] [Fintype X] [Fintype Y] {e : J → ℕ+} {m : J → ℤ} {b : ℝ} {hh : J → ℝ}

/-- Coefficient bounds are unchanged. -/
theorem guard_pump {M : Matrix X Y (Puiseux J K)} (hm : Guard e m v σ b hh M) :
    Guard e m v σ b hh (pump js jc ζ n d M) := fun i => by
  rw [coeff_op js jc ζ n d v σ h]
  exact hm i

/-- The weighted `ℓ¹` bounds are unchanged. -/
theorem bulk_pump {M : Matrix X Y (Puiseux J K)} (hm : Bulk e m v σ b hh M) :
    Bulk e m v σ b hh (pump js jc ζ n d M) :=
  hm.mono_cost le_rfl fun i => by
    unfold fiberCost
    rw [coeff_op js jc ζ n d v σ h]

end Norms

/-! ## Budgets -/

section Budgets

variable [NumberField K] [Fintype J] [Fintype X] [DecidableEq X] [NeZero d] {e : J → ℕ+}
  {s : GrowthBudget K e} (h : IsPrimitiveRoot ζ d)
include h

omit [DecidableEq X] in
/-- **A full matrix stays full** for the same budget. -/
theorem full_pump [Fintype Y] {M : Matrix X Y (Puiseux J K)} (hM : s.Full M) :
    s.Full (pump js jc ζ n d M) :=
  ⟨pole_pump js jc ζ n d hM.pole, fun v σ => bulk_pump js jc ζ n d v σ h (hM.bulk v σ)⟩

omit [NumberField K] [Fintype J] in
/-- The Fourier conjugate of a unit. -/
def pumpU (u : (Matrix X X (Puiseux J K))ˣ) :
    (Matrix (Pump.Hub n d X) (Pump.Hub n d X) (Puiseux J K))ˣ where
  val := pump js jc ζ n d u.val
  inv := pump js jc ζ n d (u⁻¹).val
  val_inv := by
    rw [← pump_mul js jc ζ n d (h.ne_zero (NeZero.ne d)), u.mul_inv, pump_one]
  inv_val := by
    rw [← pump_mul js jc ζ n d (h.ne_zero (NeZero.ne d)), u.inv_mul, pump_one]

omit [NumberField K] [Fintype J] in
theorem pumpU_val (u : (Matrix X X (Puiseux J K))ˣ) :
    (pumpU js jc ζ n d h u).val = pump js jc ζ n d u.val := rfl

omit [NumberField K] [Fintype J] in
theorem pumpU_inv_val (u : (Matrix X X (Puiseux J K))ˣ) :
    ((pumpU js jc ζ n d h u)⁻¹).val = pump js jc ζ n d (u⁻¹).val := rfl

/-- **Gates keep their budget** under Fourier conjugation. -/
theorem carries_pumpU {u : Air J K X} (hu : s.Carries u) :
    s.Carries (pumpU js jc ζ n d h u) :=
  ⟨full_pump js jc ζ n d h hu.1, full_pump js jc ζ n d h hu.2⟩

end Budgets

/-! ## Coefficient fields -/

section Fields

variable {L : Type} [Field L] (φ : K →+* L)

theorem kick_map (j : ℤ) : (Pump.kick K n j).map φ = Pump.kick L n j := by
  ext
  simp [Pump.kick, apply_ite φ]

theorem flag_map (j : ℤ) : (Pump.flag ζ d j).map φ = Pump.flag (φ ζ) d j := by
  ext
  simp [Pump.flag, diagonal_apply, apply_ite φ]

/-- Fourier conjugation commutes with a change of coefficients. -/
theorem pump_map_up (M : Matrix X Y (Puiseux J K)) :
    (pump js jc ζ n d M).map (up φ) = pump js jc (φ ζ) n d (M.map (up φ)) := by
  refine viaCoeff fun i => ?_
  rw [coeffM_map_up, coeffM_pump, coeffM_pump, coeffM_map_up, ← kick_map n φ, ← flag_map ζ d φ]
  ext
  simp

variable [Fintype X] [DecidableEq X] [NeZero d] (h : IsPrimitiveRoot ζ d)

theorem pumpU_upU (u : (Matrix X X (Puiseux J K))ˣ) :
    pumpU js jc (φ ζ) n d (h.map_of_injective φ.injective) (upU φ u) =
      upU φ (pumpU js jc ζ n d h u) :=
  Units.ext (by rw [pumpU_val, upU_val, upU_val, pumpU_val, pump_map_up])

end Fields

section Stored

variable [NumberField K] [Fintype J] [Fintype X] [DecidableEq X] [NeZero d] {e : J → ℕ+}
  {s : GrowthBudget K e} {g : Air J qbar X} (φ : K →+* qbar) (h : IsPrimitiveRoot ζ d)

/-- **Stored gates stay stored** for the same budget, over every number field containing a
primitive `d`-th root of unity `ζ`. -/
theorem stored_pumpU (hg : FullRows.Stored φ s g) :
    FullRows.Stored φ s (pumpU js jc (φ ζ) n d (h.map_of_injective φ.injective) g) := by
  rw [← hg.upU_downU, pumpU_upU js jc ζ n d φ h]
  exact FullRows.Stored.of_carries (carries_pumpU js jc ζ n d h hg.carries)

end Stored

/-! ## Evaluation -/

section Eval

variable [Fintype J] (σc : K →+* ℂ) (z : J → ℂ) (M : Matrix X X (Puiseux J K))

/-- One term of the series of every entry, at the argument `z`. -/
def line (i : J → ℤ) : Matrix X X ℂ :=
  of fun x y => term σc z (M x y) i

theorem term_pump (i : J → ℤ) :
    line σc z (pump js jc ζ n d M) i =
      Pump.kick ℂ n (i js) ⊗ₖ (Pump.flag (σc ζ) d (i jc) ⊗ₖ line σc z M i) := by
  ext
  simp [line, term, pump, Pump.kick, Pump.flag, diagonal_apply, apply_ite σc, mul_assoc]

variable [NeZero d] (h : IsPrimitiveRoot ζ d)

include h in
theorem absolute_pump (ha : AbsoluteM σc z M) : AbsoluteM σc z (pump js jc ζ n d M) := by
  intro x y
  constructor
  · intro i hi
    apply (ha x.2.2 y.2.2).regular
    intro h0
    exact hi (by simp [pump, h0])
  · refine (ha x.2.2 y.2.2).summable.of_nonneg_of_le (fun _ => norm_nonneg _) fun i => ?_
    change ‖line σc z _ i x y‖ ≤ ‖line σc z _ i _ _‖
    rw [term_pump]
    have hz : ‖σc ζ‖ = 1 := Pump.norm_σ ζ d none σc h
    simp only [kroneckerMap_apply, Pump.kick, Pump.flag, diagonal_apply, of_apply]
    split_ifs <;> simp [hz]

variable [DecidableEq J]

/-- Phasing both root arguments: the sampling variable by the sample `l`, the cusp root by the
branch `ω ^ b`; the other variables are unchanged. -/
def read (ω : ℂ) (w : J → ℂ) {n d : ℕ} (l : Fin n) (b : Fin d) : J → ℂ := fun j =>
  w j * (if j = js then (sample l : ℂ) else if j = jc then ω ^ b.val else 1)

theorem mon_read {n d : ℕ} (hj : js ≠ jc) (ω : ℂ) (l : Fin n) (b : Fin d) (i : J → ℤ) :
    mon (read js jc ω z l b) i =
      ((sample l : ℂ) ^ i js) * (((ω ^ b.val) ^ i jc) * mon z i) := by
  have hc (j : J) : (z j * (if j = js then (sample l : ℂ) else if j = jc then ω ^ b.val
      else 1)) ^ i j = (if j = js then (sample l : ℂ) ^ i js else 1) *
        ((if j = jc then (ω ^ b.val) ^ i jc else 1) * z j ^ i j) := by
    by_cases h1 : j = js
    · subst h1; simp [hj, mul_zpow, mul_comm]
    · by_cases h2 : j = jc
      · subst h2; simp [h1, mul_zpow, mul_comm]
      · simp [h1, h2]
  simp only [mon, read, hc, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ,
    ite_true]

omit [NeZero n] in
include h in
theorem absolute_read (hj : js ≠ jc) (l : Fin n) (b : Fin d) (ha : AbsoluteM σc z M) :
    AbsoluteM σc (read js jc (σc ζ) z l b) M := by
  have hz : ‖σc ζ‖ = 1 := Pump.norm_σ ζ d none σc h
  have hz' : σc ζ ≠ 0 := norm_ne_zero_iff.mp (hz.symm ▸ one_ne_zero)
  intro x y
  constructor
  · intro i hi j hj'
    refine (ha x y).regular i hi j ?_
    simp only [read, mul_eq_zero] at hj'
    rcases hj' with h0 | h0
    · exact h0
    · split_ifs at h0 <;> simp [hz'] at h0
  · refine (ha x y).summable.congr fun i => ?_
    rw [term, term, mon_read js jc z hj]
    simp [hz]

omit [NeZero n] [NeZero d] in
theorem cross_line (hj : js ≠ jc) (i : J → ℤ) :
    OAI.Analysis.MatrixNorm.rowBlockDiagonal (fun l => OAI.Analysis.MatrixNorm.rowBlockDiagonal
      (fun b => line σc (read js jc (σc ζ) z l b) M i)) =
      diagonal (fun l : Fin n => (sample l : ℂ) ^ i js) ⊗ₖ
        (Pump.flag (σc ζ) d (i jc) ⊗ₖ line σc z M i) := by
  ext ⟨l, b, x⟩ ⟨l', b', y⟩
  simp only [OAI.Analysis.MatrixNorm.rowBlockDiagonal_apply, line, term, of_apply,
    mon_read js jc z hj]
  simp [Pump.flag, diagonal_apply]
  split_ifs <;> ring

variable {n d} [Fintype X] [DecidableEq X]

include h in
/-- **The evaluation identity.** At an argument of absolute convergence, the evaluation of the
Fourier conjugate is the Fourier change of the evaluations at all phased arguments. -/
theorem pump_eval (hj : js ≠ jc) (ha : AbsoluteM σc z M) :
    evalM σc z (pump js jc ζ n d M) =
      Pump.prism (fun l b => evalM σc (read js jc (σc ζ) z l b) M) := by
  have hs : HasSum
      (fun i => OAI.Analysis.MatrixNorm.rowBlockDiagonal (fun l : Fin n =>
        OAI.Analysis.MatrixNorm.rowBlockDiagonal (fun b : Fin d =>
          line σc (read js jc (σc ζ) z l b) M i)))
      (OAI.Analysis.MatrixNorm.rowBlockDiagonal (fun l =>
        OAI.Analysis.MatrixNorm.rowBlockDiagonal (fun b =>
          evalM σc (read js jc (σc ζ) z l b) M))) := by
    apply tendsto_pi_nhds.mpr
    rintro ⟨l, b, x⟩
    apply tendsto_pi_nhds.mpr
    rintro ⟨l', b', y⟩
    simp only [Matrix.sum_apply, OAI.Analysis.MatrixNorm.rowBlockDiagonal_apply]
    split_ifs
    · exact (absolute_read js jc ζ n d σc z M h hj l b ha x y).hasSum
    all_goals exact hasSum_zero
  have hp : HasSum (line σc z (pump js jc ζ n d M)) (evalM σc z (pump js jc ζ n d M)) := by
    apply tendsto_pi_nhds.mpr
    intro x
    apply tendsto_pi_nhds.mpr
    intro y
    simp only [Matrix.sum_apply]
    exact (absolute_pump js jc ζ n d σc z M h ha x y).hasSum
  refine hp.unique (((hs.mul_left (dft n ⊗ₖ 1)).mul_right ((dft n)ᴴ ⊗ₖ 1)).congr_fun ?_)
  intro i
  rw [term_pump, cross_line js jc ζ n d σc z M hj, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Pump.dft_kick, Matrix.one_mul, Matrix.mul_one]

omit [NeZero n] [Fintype J] in
include h in
/-- **Changing the initial branch** of the cusp root (and the primitive root used to phase it)
permutes the branches. -/
theorem reorder (hj : js ≠ jc) {ω : ℂ} (hω : IsPrimitiveRoot ω d) {w w' : J → ℂ}
    (hs : ∀ j, j ≠ jc → w j = w' j) (hw : w jc ^ d = w' jc ^ d) :
    ∃ p : Equiv.Perm (Fin d), (∀ (l : Fin n) (b : Fin d),
      read js jc (σc ζ) w l (p b) = read js jc ω w' l b) ∧
      ∀ A : (J → ℂ) → Matrix X X ℂ,
        (Pump.prism (n := n) (fun l b => A (read js jc (σc ζ) w l b))).submatrix
          (Pump.branch p) (Pump.branch p) = Pump.prism (fun l b => A (read js jc ω w' l b)) := by
  obtain ⟨p, hp⟩ := Pump.reorder_branch (h.map_of_injective σc.injective) hω hw
  have hr (l : Fin n) (b : Fin d) : read js jc (σc ζ) w l (p b) = read js jc ω w' l b := by
    funext t
    simp only [read]
    by_cases h1 : t = js
    · subst h1; simp [hs _ hj]
    · by_cases h2 : t = jc
      · subst h2; simp [h1, hp b]
      · simp [h1, h2, hs t h2]
  exact ⟨p, hr, fun A => by rw [Pump.prism_sub]; simp_rw [hr]⟩

end Eval

end

end SectionConjecture.LogBound.FourierPump
