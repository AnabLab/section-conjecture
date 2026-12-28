import OAI.NumberTheory.Transcendence.Geo.Betti.Path
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.RingTheory.RootsOfUnity.Complex
import SectionConjecture.LogBound.PlaneAnchor.ProbeTwist

/-!
# The rotated squares detect the first cohomology of the affine Fermat curve

On the affine Fermat curve `x ^ d + y ^ d = 1` let `β` be the real arc from `(0, 1)` to `(1, 0)`,
and let `r`, `s` multiply `x`, `y` by `ζ = exp (2πi/d)`. The alternating square
`δ = (1 − r)(1 − s) β` and its translates `r ^ i s ^ j δ` detect every class in `H¹`.

Use the deformation of oai-miner in #4832 to move loops to the union of the rotated arcs.
The adjacent-square relations give compatible primitives on those arcs by addition and
subtraction alone, as in Davis–Pries–Wickelgren §4.1 (4.j). Subdivision into vertex stars
extends the resulting formula to every path in the graph.

This supplies the detection hypothesis for `Routes.rotation_witnesses_of_detect`
in Prefix III of #2920, C2 step 6 of #2721.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.FermatGraph

open OAI.NumberTheory.Transcendence Betti
open scoped unitInterval

variable (d : ℕ) [NeZero d]

/-- The affine Fermat curve `x ^ d + y ^ d = 1` in `ℂ²`. -/
def Curve : Set (ℂ × ℂ) := {p | p.1 ^ d + p.2 ^ d = 1}

/-- The primitive root `exp (2πi/d)`. -/
def ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)

/-- Each power of the chosen rotation is a `d`-th root of unity. -/
theorem ζ_pow_pow (i : ℕ) : (ζ d ^ i) ^ d = 1 := by
  rw [← pow_mul, mul_comm, pow_mul,
    show ζ d ^ d = 1 from (Complex.isPrimitiveRoot_exp d (NeZero.ne d)).pow_eq_one, one_pow]

/-- The rotation `(x, y) ↦ (ζ ^ i x, ζ ^ j y)` of the curve. -/
def rot (i j : ℕ) : C(Curve d, Curve d) where
  toFun p := ⟨(ζ d ^ i * p.1.1, ζ d ^ j * p.1.2), by
    change (ζ d ^ i * p.1.1) ^ d + (ζ d ^ j * p.1.2) ^ d = 1
    rw [mul_pow, mul_pow, ζ_pow_pow, ζ_pow_pow, one_mul, one_mul]
    exact p.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_const.mul (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_const.mul (continuous_snd.comp continuous_subtype_val))

/-- The point `(0, ζ ^ j)`. -/
def p0 (j : ℕ) : Curve d := ⟨(0, ζ d ^ j), by
  change (0 : ℂ) ^ d + (ζ d ^ j) ^ d = 1
  rw [zero_pow (NeZero.ne d), ζ_pow_pow, zero_add]⟩

/-- The point `(ζ ^ i, 0)`. -/
def p1 (i : ℕ) : Curve d := ⟨(ζ d ^ i, 0), by
  change (ζ d ^ i) ^ d + (0 : ℂ) ^ d = 1
  rw [zero_pow (NeZero.ne d), ζ_pow_pow, add_zero]⟩

/-- The second coordinate `(1 − u ^ d) ^ (1/d)` of the real arc. -/
def arcY (u : ℝ) : ℝ := (1 - u ^ d) ^ ((d : ℝ)⁻¹)

/-- The real arc satisfies the Fermat equation. -/
theorem arcY_mem (u : I) : ((u : ℝ) : ℂ) ^ d + ((arcY d u : ℝ) : ℂ) ^ d = 1 := by
  have h : 0 ≤ 1 - (u : ℝ) ^ d := sub_nonneg.mpr (pow_le_one₀ u.2.1 u.2.2)
  have e : arcY d u ^ d = 1 - (u : ℝ) ^ d := Real.rpow_inv_natCast_pow h (NeZero.ne d)
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, e]
  push_cast
  ring

/-- The real arc `β` from `(0, 1)` to `(1, 0)`. -/
def arc : Path (p0 d 0) (p1 d 0) where
  toFun u := ⟨(((u : ℝ) : ℂ), ((arcY d u : ℝ) : ℂ)), arcY_mem d u⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (Complex.continuous_ofReal.comp continuous_subtype_val).prodMk
      (Complex.continuous_ofReal.comp ?_)
    exact ((continuous_const.sub ((continuous_pow d).comp continuous_subtype_val)).rpow_const
      fun _ => Or.inr (inv_nonneg.mpr (Nat.cast_nonneg d)))
  source' := by
    apply Subtype.ext
    simp [p0, arcY, zero_pow (NeZero.ne d)]
  target' := by
    apply Subtype.ext
    simp [p1, arcY, NeZero.ne d]

/-- The translated arc `r ^ i s ^ j β` from `(0, ζ ^ j)` to `(ζ ^ i, 0)`. -/
def arcAt (i j : ℕ) : Path (p0 d j) (p1 d i) :=
  ((arc d).map (rot d i j).continuous).cast
    (Subtype.ext (by simp [rot, p0])) (Subtype.ext (by simp [rot, p1]))

/-- The translated alternating square `r ^ i s ^ j (1 − r)(1 − s) β`, based at `(0, ζ ^ j)`. -/
def square (i j : ℕ) : Path (p0 d j) (p0 d j) :=
  (((arcAt d i j).trans (arcAt d i (j + 1)).symm).trans (arcAt d (i + 1) (j + 1))).trans
    (arcAt d (i + 1) j).symm

/-! ## Deformation to the rotated arcs -/

/-- The projection of the real part of a complex number to the unit interval. -/
private def clampReal (z : ℂ) : I := Set.projIcc 0 1 zero_le_one z.re

private theorem clampReal_zero : clampReal 0 = 0 := by
  simp [clampReal]

private theorem continuous_clampReal : Continuous clampReal :=
  continuous_projIcc.comp Complex.continuous_re

private theorem clampReal_compl (z : ℂ) :
    (clampReal z : ℝ) + (clampReal (1 - z) : ℝ) = 1 := by
  have h := congrArg Subtype.val (unitInterval.symm_projIcc z.re)
  simp only [unitInterval.coe_symm_eq] at h
  have h' : (clampReal (1 - z) : ℝ) = 1 - (clampReal z : ℝ) := by
    simpa [clampReal, Complex.sub_re, Complex.one_re] using h.symm
  rw [h']
  ring

/-- The ratio whose principal root rescales one Fermat coordinate. -/
private def retractRatio (t : I) (z : ℂ) : ℂ :=
  (1 - (t : ℝ) : ℂ) + ((t : ℝ) : ℂ) * ((clampReal z : ℝ) / z)

private theorem retractRatio_re_nonneg (t : I) (z : ℂ) :
    0 ≤ (retractRatio t z).re := by
  have h : 0 ≤ (clampReal z : ℝ) * z.re := by
    by_cases hz : 0 ≤ z.re
    · exact mul_nonneg (clampReal z).2.1 hz
    · have hclamp : clampReal z = 0 := projIcc_eq_zero.mpr (le_of_not_ge hz)
      simp [hclamp]
  have hquot : 0 ≤ (((clampReal z : ℝ) : ℂ) / z).re := by
    rw [Complex.div_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, add_zero]
    exact div_nonneg h (Complex.normSq_nonneg z)
  simp only [retractRatio, Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
    Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact add_nonneg (sub_nonneg.mpr t.2.2) (mul_nonneg t.2.1 hquot)

private theorem retractRatio_norm_le (t : I) (z : ℂ) : ‖retractRatio t z‖ ≤ 1 := by
  have hclamp : (clampReal z : ℝ) ≤ ‖z‖ := by
    change max 0 (min 1 z.re) ≤ ‖z‖
    exact max_le (norm_nonneg _) ((min_le_right _ _).trans (Complex.re_le_norm z))
  have hquot : ‖((clampReal z : ℝ) : ℂ) / z‖ ≤ 1 := by
    by_cases hz : z = 0
    · simp [hz]
    · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (clampReal z).2.1]
      exact (div_le_one (norm_pos_iff.mpr hz)).mpr hclamp
  have ht : 0 ≤ (t : ℝ) := t.2.1
  have ht' : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  calc
    ‖retractRatio t z‖ ≤ ‖(1 - (t : ℝ) : ℂ)‖ +
        ‖((t : ℝ) : ℂ) * ((clampReal z : ℝ) / z)‖ := norm_add_le _ _
    _ ≤ 1 - (t : ℝ) + (t : ℝ) * 1 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht,
        abs_of_nonneg ht']
      exact add_le_add_right (mul_le_mul_of_nonneg_left hquot ht) _
    _ = 1 := by ring

/-- Move a coordinate using the principal root of the rescaling ratio.
The product implements the zero-coordinate case by multiplication by zero. -/
private def retractCoord (p : I × ℂ) : ℂ :=
  p.2 * (retractRatio p.1 (p.2 ^ d)) ^ ((d : ℂ)⁻¹)

private theorem retractCoord_pow (t : I) (x : ℂ) :
    retractCoord d (t, x) ^ d =
      (1 - (t : ℝ) : ℂ) * x ^ d + ((t : ℝ) : ℂ) * (clampReal (x ^ d) : ℝ) := by
  by_cases hx : x = 0
  · simp [hx, retractCoord, zero_pow (NeZero.ne d), clampReal_zero]
  · have hpow : x ^ d ≠ 0 := pow_ne_zero _ hx
    rw [retractCoord, mul_pow, Complex.cpow_nat_inv_pow _ (NeZero.ne d), retractRatio]
    field_simp

omit [NeZero d] in
private theorem retractCoord_zero_time (x : ℂ) : retractCoord d (0, x) = x := by
  simp [retractCoord, retractRatio]

omit [NeZero d] in
private theorem retractCoord_norm_le (p : I × ℂ) : ‖retractCoord d p‖ ≤ ‖p.2‖ := by
  rw [retractCoord, norm_mul, Complex.norm_cpow_inv_nat]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (Real.rpow_le_one (norm_nonneg _) (retractRatio_norm_le _ _)
      (inv_nonneg.mpr (Nat.cast_nonneg _)))

private theorem continuous_retractCoord : Continuous (retractCoord d) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases hp : p.2 = 0
  · -- Although the ratio can jump at zero, the product is bounded by the coordinate norm.
    have hzero : retractCoord d p = 0 := by simp [retractCoord, hp]
    rw [ContinuousAt, hzero, tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (retractCoord_norm_le d) ?_
    simpa [hp] using continuous_snd.norm.tendsto p
  · have hpow : p.2 ^ d ≠ 0 := pow_ne_zero _ hp
    have hz : Continuous (fun q : I × ℂ => q.2 ^ d) := continuous_snd.pow _
    have ht : Continuous (fun q : I × ℂ => ((q.1 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
    have hclamp : Continuous (fun q : I × ℂ => ((clampReal (q.2 ^ d) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        ((continuous_subtype_val.comp continuous_clampReal).comp hz)
    have hratio : ContinuousAt (fun q : I × ℂ => retractRatio q.1 (q.2 ^ d)) p :=
      (continuousAt_const.sub ht.continuousAt).add
        (ht.continuousAt.mul (hclamp.continuousAt.div hz.continuousAt hpow))
    have hpos : 0 < ((d : ℂ)⁻¹).re := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
      exact inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d)))
    exact continuous_snd.continuousAt.mul
      ((Complex.continuousAt_cpow_const_of_re_pos
        (Or.inl (retractRatio_re_nonneg p.1 (p.2 ^ d))) hpos).comp_of_eq hratio rfl)

/-- The Fermat homotopy moves the coordinate powers linearly towards the real segment. -/
private def retractHomotopy : C(I × Curve d, Curve d) where
  toFun p := ⟨(retractCoord d (p.1, p.2.1.1), retractCoord d (p.1, p.2.1.2)), by
    change retractCoord d (p.1, p.2.1.1) ^ d + retractCoord d (p.1, p.2.1.2) ^ d = 1
    have hcurve : p.2.1.1 ^ d + p.2.1.2 ^ d = 1 := p.2.2
    have hcompl : p.2.1.2 ^ d = 1 - p.2.1.1 ^ d := by
      linear_combination hcurve
    have hclamp : ((clampReal (p.2.1.1 ^ d) : ℝ) : ℂ) + (clampReal (p.2.1.2 ^ d) : ℝ) = 1 := by
      rw [hcompl, ← Complex.ofReal_add, clampReal_compl, Complex.ofReal_one]
    rw [retractCoord_pow, retractCoord_pow]
    linear_combination ((1 - (p.1 : ℝ)) : ℂ) * hcurve + ((p.1 : ℝ) : ℂ) * hclamp⟩
  continuous_toFun := by
    have hv : Continuous (fun p : I × Curve d => p.2.1) :=
      continuous_subtype_val.comp continuous_snd
    exact Continuous.subtype_mk
      (((continuous_retractCoord d).comp (continuous_fst.prodMk hv.fst)).prodMk
        ((continuous_retractCoord d).comp (continuous_fst.prodMk hv.snd))) _

/-- The identity on the affine Fermat curve deforms to a map whose first-coordinate
power lies in the real unit interval. -/
theorem retract_to_real :
    ∃ H : C(I × Curve d, Curve d), (∀ p, H (0, p) = p) ∧
      ∀ p, ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ (H (1, p)).1.1 ^ d = (r : ℂ) := by
  refine ⟨retractHomotopy d, ?_, ?_⟩
  · intro p
    apply Subtype.ext
    apply Prod.ext
    · exact retractCoord_zero_time d _
    · exact retractCoord_zero_time d _
  · intro p
    let r := clampReal (p.1.1 ^ d)
    refine ⟨r, r.2.1, r.2.2, ?_⟩
    change retractCoord d (1, p.1.1) ^ d = _
    rw [retractCoord_pow]
    simp [r]

private theorem same_power {z w : ℂ} (h : z ^ d = w ^ d) :
    ∃ i : ℕ, ζ d ^ i * w = z := by
  by_cases hw : w = 0
  · have hz : z = 0 := by
      rw [hw, zero_pow (NeZero.ne d)] at h
      exact eq_zero_of_pow_eq_zero h
    exact ⟨0, by rw [hw, hz, mul_zero]⟩
  have one : (z / w) ^ d = 1 := by rw [div_pow, h, div_self (pow_ne_zero _ hw)]
  obtain ⟨i, _, hi⟩ := (Complex.isPrimitiveRoot_exp d (NeZero.ne d)).eq_pow_of_pow_eq_one one
  exact ⟨i, (eq_div_iff hw).mp hi⟩

/-- At the end of the deformation the power of the first coordinate determines a point of
the real arc. The two choices of roots give its two independent rotations. -/
theorem mem_arcs {p : Curve d} {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r ≤ 1)
    (h : p.1.1 ^ d = (r : ℂ)) :
    ∃ (i j : ℕ) (u : I), arcAt d i j u = p := by
  let u : I := ⟨r ^ ((d : ℝ)⁻¹), Real.rpow_nonneg h₀ _,
    Real.rpow_le_one h₀ h₁ (inv_nonneg.mpr (Nat.cast_nonneg d))⟩
  have hu : p.1.1 ^ d = ((u : ℝ) : ℂ) ^ d := by
    rw [h, ← Complex.ofReal_pow]
    exact congrArg Complex.ofReal (Real.rpow_inv_natCast_pow h₀ (NeZero.ne d)).symm
  have hv : p.1.2 ^ d = (arcY d u : ℂ) ^ d := by
    apply add_left_cancel (a := p.1.1 ^ d)
    rw [show p.1.1 ^ d + p.1.2 ^ d = 1 from p.2, hu, arcY_mem]
  obtain ⟨i, hi⟩ := same_power d hu
  obtain ⟨j, hj⟩ := same_power d hv
  exact ⟨i, j, u, Subtype.ext (Prod.ext hi hj)⟩

/-! ## A common potential on the edges -/

private theorem norm_rotated_real (i : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ‖ζ d ^ i * (r : ℂ)‖ = r := by
  rw [norm_mul, Complex.norm_eq_one_of_pow_eq_one (ζ_pow_pow d i) (NeZero.ne d),
    one_mul, Complex.norm_of_nonneg hr]

/-- The norm of the first coordinate recovers the parameter of a rotated arc. -/
theorem arcAt_parameter (i j : ℕ) (u : I) :
    ‖(arcAt d i j u).1.1‖ = (u : ℝ) := by
  exact norm_rotated_real d i u.2.1

/-- At a positive parameter, the first coordinate determines the first rotation. -/
theorem arcAt_eq_pow_fst {i j i' j' : ℕ} {u : I} (hu : u ≠ 0)
    (h : arcAt d i j u = arcAt d i' j' u) : ζ d ^ i = ζ d ^ i' := by
  have he := congrArg (fun z : Curve d => z.1.1) h
  change ζ d ^ i * ((u : ℝ) : ℂ) = ζ d ^ i' * ((u : ℝ) : ℂ) at he
  have hu' : (u : ℝ) ≠ 0 := fun e => hu (Subtype.ext e)
  exact mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hu') he

/-- At a parameter less than one, the second coordinate determines the second rotation. -/
theorem arcAt_eq_pow_snd {i j i' j' : ℕ} {u : I} (hu : u ≠ 1)
    (h : arcAt d i j u = arcAt d i' j' u) : ζ d ^ j = ζ d ^ j' := by
  have he := congrArg (fun z : Curve d => z.1.2) h
  change ζ d ^ j * (arcY d u : ℂ) = ζ d ^ j' * (arcY d u : ℂ) at he
  have hu' : (u : ℝ) < 1 := lt_of_le_of_ne u.property.2 (fun e => hu (Subtype.ext e))
  have hy : 0 < arcY d u :=
    Real.rpow_pos_of_pos (sub_pos.mpr (pow_lt_one₀ u.property.1 hu' (NeZero.ne d))) _
  exact mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hy.ne') he

/-- Vanishing on adjacent squares makes the array of oriented edge values a sum of row and
column potentials. -/
private theorem edge_values {A : Type} [AddCommGroup A] {c : (cochain A (Curve d)).E 1}
    (hc : (cochain A (Curve d)).Cycle c)
    (h : ∀ i j : ℕ, pathEval (square d i j) c = 0) :
    ∀ i j : ℕ, pathEval (arcAt d i j) c =
      pathEval (arcAt d i 0) c + pathEval (arcAt d 0 j) c - pathEval (arcAt d 0 0) c := by
  let a (i j : ℕ) := pathEval (arcAt d i j) c
  have adj (i j : ℕ) :
      a (i + 1) (j + 1) - a (i + 1) j = a i (j + 1) - a i j := by
    have hs : a i j + -a i (j + 1) + a (i + 1) (j + 1) + -a (i + 1) j = 0 := by
      simpa only [square, pathEval_trans hc, pathEval_symm hc] using h i j
    calc
      _ = (a i j + -a i (j + 1) + a (i + 1) (j + 1) + -a (i + 1) j) +
          (a i (j + 1) - a i j) := by abel
      _ = _ := by rw [hs, zero_add]
  have step (i j : ℕ) : a i (j + 1) - a i j = a 0 (j + 1) - a 0 j := by
    induction i with
    | zero => rfl
    | succ i ih => exact (adj i j).trans ih
  intro i j
  change a i j = a i 0 + a 0 j - a 0 0
  induction j with
  | zero => abel
  | succ j ih =>
    calc
      a i (j + 1) = (a i (j + 1) - a i j) + a i j := by abel
      _ = a i 0 + a 0 (j + 1) - a 0 0 := by rw [step, ih]; abel

/-- A cocycle that vanishes on the translated squares has one potential on the union of the
rotated arcs, giving the cocycle evaluation on every path that lifts to an arc. -/
theorem edge_potential {A : Type} [AddCommGroup A] {c : (cochain A (Curve d)).E 1}
    (hc : (cochain A (Curve d)).Cycle c)
    (h : ∀ i j : ℕ, pathEval (square d i j) c = 0) :
    ∃ v : Curve d → A, ∀ (i j : ℕ) ⦃x y : Curve d⦄ (p : Path x y) (q : C(I, I)),
      (∀ t, arcAt d i j (q t) = p t) → pathEval p c = v y - v x := by
  classical
  let : ContractibleSpace I := contractible_interval
  have primitive (i j : ℕ) :=
    Node.ProbeTwist.exists_primitive hc (arcAt d i j).toContinuousMap
  choose w hw using primitive
  let a (i j : ℕ) := pathEval (arcAt d i j) c
  let F (i j : ℕ) (u : I) := a 0 0 - a 0 j + (w i j u - w i j 0)
  have hF (i j : ℕ) ⦃x y : Curve d⦄ (p : Path x y) (q : C(I, I))
      (hq : ∀ t, arcAt d i j (q t) = p t) :
      pathEval p c = F i j (q 1) - F i j (q 0) := by
    rw [hw i j p q hq]
    dsimp only [F]
    abel
  have F_zero (i j : ℕ) : F i j 0 = a 0 0 - a 0 j := by simp [F]
  have F_one (i j : ℕ) : F i j 1 = a i 0 := by
    have e : a i j = w i j 1 - w i j 0 :=
      hw i j (arcAt d i j) (ContinuousMap.id I) (fun _ => rfl)
    have ha : a i j = a i 0 + a 0 j - a 0 0 := edge_values d hc h i j
    rw [show F i j 1 = a 0 0 - a 0 j + (w i j 1 - w i j 0) from rfl, ← e, ha]
    abel
  have equal_arcs {i j i' j' : ℕ} (hi : ζ d ^ i = ζ d ^ i') (hj : ζ d ^ j = ζ d ^ j')
      (u : I) : arcAt d i j u = arcAt d i' j' u := by
    apply Subtype.ext
    change (ζ d ^ i * ((u : ℝ) : ℂ), ζ d ^ j * (arcY d u : ℂ)) =
      (ζ d ^ i' * ((u : ℝ) : ℂ), ζ d ^ j' * (arcY d u : ℂ))
    rw [hi, hj]
  have equal_zero (j j' : ℕ) (hj : ζ d ^ j = ζ d ^ j') : a 0 j = a 0 j' :=
    DFunLike.congr_fun (pathEval_congr (equal_arcs rfl hj)) c
  have equal_one (i i' : ℕ) (hi : ζ d ^ i = ζ d ^ i') : a i 0 = a i' 0 :=
    DFunLike.congr_fun (pathEval_congr (equal_arcs hi rfl)) c
  have agree {i j i' j' : ℕ} {u u' : I}
      (e : arcAt d i j u = arcAt d i' j' u') : F i j u = F i' j' u' := by
    have eu : u = u' := by
      apply Subtype.ext
      rw [← arcAt_parameter d i j u, ← arcAt_parameter d i' j' u', e]
    subst u'
    by_cases h0 : u = 0
    · have hj := arcAt_eq_pow_snd d (show u ≠ 1 from h0.symm ▸ zero_ne_one) e
      rw [h0, F_zero, F_zero, equal_zero j j' hj]
    by_cases h1 : u = 1
    · have hi := arcAt_eq_pow_fst d h0 e
      rw [h1, F_one, F_one, equal_one i i' hi]
    have hi := arcAt_eq_pow_fst d h0 e
    have hj := arcAt_eq_pow_snd d h1 e
    let q : C(I, I) := ⟨Set.Icc.convexComb 0 u, Set.Icc.continuous_convexComb _ _⟩
    let p : Path (arcAt d i j (q 0)) (arcAt d i j (q 1)) :=
      ⟨(arcAt d i j).toContinuousMap.comp q, rfl, rfl⟩
    have hp := hF i j p q (fun _ => rfl)
    have hp' := hF i' j' p q (fun t => equal_arcs hi.symm hj.symm (q t))
    have hq0 : q 0 = 0 := Set.Icc.convexComb_zero _ _
    have hq1 : q 1 = u := Set.Icc.convexComb_one _ _
    have hdiff := hp.symm.trans hp'
    rw [hq0, hq1, F_zero, F_zero, equal_zero j j' hj] at hdiff
    exact sub_left_inj.mp hdiff
  let v (x : Curve d) : A :=
    if hx : ∃ k : ℕ × ℕ × I, arcAt d k.1 k.2.1 k.2.2 = x then
      F hx.choose.1 hx.choose.2.1 hx.choose.2.2
    else 0
  have hv (i j : ℕ) (u : I) : v (arcAt d i j u) = F i j u := by
    dsimp only [v]
    split
    next hx => exact agree hx.choose_spec
    next hx => exact (hx ⟨(i, j, u), rfl⟩).elim
  refine ⟨v, fun i j x y p q hq => ?_⟩
  have hx : arcAt d i j (q 0) = x := (hq 0).trans p.source
  have hy : arcAt d i j (q 1) = y := (hq 1).trans p.target
  rw [hF i j p q hq, ← hv, ← hv, hx, hy]

/-! ## Contraction of paths in a vertex star -/

private theorem arcAt_val (i j : ℕ) (u : I) :
    (arcAt d i j u).1 = (ζ d ^ i * (u : ℝ), ζ d ^ j * arcY d u) := rfl

private theorem arcY_pow (u : I) : arcY d u ^ d = 1 - (u : ℝ) ^ d :=
  Real.rpow_inv_natCast_pow (sub_nonneg.mpr (pow_le_one₀ u.2.1 u.2.2)) (NeZero.ne d)

/-- The second coordinate of the real arc is a continuous interval parameter. -/
private def arcComplement : C(I, I) where
  toFun u := ⟨arcY d u,
    Real.rpow_nonneg (sub_nonneg.mpr (pow_le_one₀ u.2.1 u.2.2)) _,
    Real.rpow_le_one (sub_nonneg.mpr (pow_le_one₀ u.2.1 u.2.2))
      (sub_le_self _ (pow_nonneg u.2.1 _)) (inv_nonneg.mpr (Nat.cast_nonneg d))⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_const.sub ((continuous_pow d).comp continuous_subtype_val)).rpow_const
      fun _ => Or.inr (inv_nonneg.mpr (Nat.cast_nonneg d)))

private theorem arcY_arcComplement (u : I) : arcY d (arcComplement d u) = (u : ℝ) := by
  apply (pow_left_inj₀ (arcComplement d (arcComplement d u)).2.1 u.2.1 (NeZero.ne d)).mp
  change arcY d (arcComplement d u) ^ d = (u : ℝ) ^ d
  rw [arcY_pow, show (arcComplement d u : ℝ) = arcY d u from rfl, arcY_pow, sub_sub_cancel]

/-- Interchanging the complex coordinates preserves the affine Fermat curve. -/
private def swapCoords : C(Curve d, Curve d) where
  toFun p := ⟨(p.1.2, p.1.1), by
    change p.1.2 ^ d + p.1.1 ^ d = 1
    exact (add_comm _ _).trans p.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_swap.comp continuous_subtype_val

private theorem swapCoords_arcAt (i j : ℕ) (u : I) :
    swapCoords d (arcAt d i j u) = arcAt d j i (arcComplement d u) := by
  apply Subtype.ext
  change ((arcAt d i j u).1.2, (arcAt d i j u).1.1) = (arcAt d j i (arcComplement d u)).1
  rw [arcAt_val, arcAt_val, arcY_arcComplement]
  rfl

private theorem star_homotopy_snd (p : C(I, Curve d))
    (hp : ∀ t, ∃ (i j : ℕ) (u : I), arcAt d i j u = p t)
    (hn : ∀ t, (p t).1.2 ≠ 0) :
    ∃ H : C(I × I, Curve d), (∀ t, H (1, t) = p t) ∧ (∀ t, H (0, t) = H (0, 0)) ∧
      ∀ t, ∃ (i j : ℕ) (q : C(I, I)), ∀ s, arcAt d i j (q s) = H (s, t) := by
  let x : C(I, ℂ) := ⟨fun t => (p t).1.1,
    continuous_fst.comp (continuous_subtype_val.comp p.continuous)⟩
  let y : C(I, ℂ) := ⟨fun t => (p t).1.2,
    continuous_snd.comp (continuous_subtype_val.comp p.continuous)⟩
  have hnormx (t : I) : ‖x t‖ ∈ I := by
    obtain ⟨i, j, u, hu⟩ := hp t
    change ‖(p t).1.1‖ ∈ I
    rw [← hu, arcAt_parameter]
    exact u.2
  let q : C(I × I, I) := ⟨fun st => ⟨(st.1 : ℝ) * ‖x st.2‖,
    unitInterval.mul_mem st.1.2 (hnormx st.2)⟩, by
    exact ((continuous_subtype_val.comp continuous_fst).mul
      ((x.continuous.comp continuous_snd).norm)).subtype_mk _⟩
  let w : C(I, ℂ) := ⟨fun t => y t / (‖y t‖ : ℂ),
    y.continuous.div (Complex.continuous_ofReal.comp y.continuous.norm) (fun t => by
      exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hn t)))⟩
  have hphase {i j : ℕ} {u t : I} (hu : arcAt d i j u = p t) : w t = ζ d ^ j := by
    have hy : y t = ζ d ^ j * (arcY d u : ℂ) := by
      change (p t).1.2 = _
      rw [← hu, arcAt_val]
    have hne : (arcY d u : ℂ) ≠ 0 := by
      intro hzero
      exact hn t (by change y t = 0; rw [hy, hzero, mul_zero])
    change y t / (‖y t‖ : ℂ) = _
    have hnonneg : 0 ≤ arcY d u := (arcComplement d u).2.1
    rw [hy, norm_rotated_real d j hnonneg, mul_div_cancel_right₀ _ hne]
  let F : C(I × I, ℂ × ℂ) := ⟨fun st => ((st.1 : ℝ) * x st.2,
    w st.2 * (arcY d (q st) : ℂ)), by
    exact ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
      (x.continuous.comp continuous_snd)).prodMk ((w.continuous.comp continuous_snd).mul
        (Complex.continuous_ofReal.comp (continuous_subtype_val.comp
          ((arcComplement d).continuous.comp q.continuous))))⟩
  have hF {i j : ℕ} {u t : I} (hu : arcAt d i j u = p t) (s : I) :
      F (s, t) = (arcAt d i j (q (s, t))).1 := by
    have hx : x t = ζ d ^ i * (u : ℝ) := by
      change (p t).1.1 = _
      rw [← hu, arcAt_val]
    change ((s : ℝ) * x t, w t * (arcY d (q (s, t)) : ℂ)) = _
    rw [arcAt_val, hphase hu, hx]
    apply Prod.ext
    · change (s : ℝ) * (ζ d ^ i * (u : ℝ)) = ζ d ^ i * ((s : ℝ) * ‖x t‖ : ℝ)
      rw [hx, norm_rotated_real d i u.2.1, Complex.ofReal_mul]
      ring
    · rfl
  have hmem (st : I × I) : F st ∈ Curve d := by
    obtain ⟨i, j, u, hu⟩ := hp st.2
    rw [show F st = (arcAt d i j (q st)).1 from hF hu st.1]
    exact (arcAt d i j (q st)).2
  let H : C(I × I, Curve d) := ⟨fun st => ⟨F st, hmem st⟩, F.continuous.subtype_mk hmem⟩
  have hfinite : (Set.range w).Finite := by
    refine (Set.finite_range (fun j : Fin d => ζ d ^ (j : ℕ))).subset ?_
    rintro z ⟨t, rfl⟩
    obtain ⟨i, j, u, hu⟩ := hp t
    obtain ⟨k, hk, hpow⟩ := (Complex.isPrimitiveRoot_exp d (NeZero.ne d)).eq_pow_of_pow_eq_one
      (ζ_pow_pow d j)
    exact ⟨⟨k, hk⟩, hpow.trans (hphase hu).symm⟩
  have hw (t : I) : w t = w 0 :=
    ((isPreconnected_range w.continuous).isDiscrete_iff_subsingleton.mp hfinite.isDiscrete)
      ⟨t, rfl⟩ ⟨0, rfl⟩
  refine ⟨H, ?_, ?_, ?_⟩
  · intro t
    obtain ⟨i, j, u, hu⟩ := hp t
    apply Subtype.ext
    change F (1, t) = (p t).1
    rw [hF hu]
    have hq : q (1, t) = u := by
      apply Subtype.ext
      change (1 : ℝ) * ‖(p t).1.1‖ = (u : ℝ)
      rw [one_mul, ← hu, arcAt_parameter]
    rw [hq, hu]
  · intro t
    apply Subtype.ext
    change ((0 : ℝ) * x t, w t * (arcY d ((0 : ℝ) * ‖x t‖) : ℂ)) =
      ((0 : ℝ) * x 0, w 0 * (arcY d ((0 : ℝ) * ‖x 0‖) : ℂ))
    simp [hw t]
  · intro t
    obtain ⟨i, j, u, hu⟩ := hp t
    refine ⟨i, j, ⟨fun s => q (s, t), q.continuous.comp (continuous_id.prodMk continuous_const)⟩,
      fun s => Subtype.ext (hF hu s).symm⟩

/-- A path in the union of the Fermat arcs which avoids one side of the graph contracts
through the incident arcs to its star vertex. Each vertical slice stays in one arc. -/
theorem star_homotopy (p : C(I, Curve d))
    (hp : ∀ t, ∃ (i j : ℕ) (u : I), arcAt d i j u = p t)
    (hn : (∀ t, (p t).1.1 ≠ 0) ∨ (∀ t, (p t).1.2 ≠ 0)) :
    ∃ H : C(I × I, Curve d), (∀ t, H (1, t) = p t) ∧ (∀ t, H (0, t) = H (0, 0)) ∧
      ∀ t, ∃ (i j : ℕ) (q : C(I, I)), ∀ s, arcAt d i j (q s) = H (s, t) := by
  rcases hn with hn | hn
  · let p' := (swapCoords d).comp p
    have hp' (t : I) : ∃ (i j : ℕ) (u : I), arcAt d i j u = p' t := by
      obtain ⟨i, j, u, hu⟩ := hp t
      refine ⟨j, i, arcComplement d u, ?_⟩
      rw [← swapCoords_arcAt, hu]
      rfl
    obtain ⟨H, hOne, hZero, hVertical⟩ := star_homotopy_snd d p' hp' hn
    refine ⟨(swapCoords d).comp H, ?_, ?_, ?_⟩
    · intro t
      change swapCoords d (H (1, t)) = p t
      rw [hOne]
      rfl
    · intro t
      exact congrArg (swapCoords d) (hZero t)
    · intro t
      obtain ⟨i, j, q, hq⟩ := hVertical t
      refine ⟨j, i, (arcComplement d).comp q, fun s => ?_⟩
      change arcAt d j i (arcComplement d (q s)) = swapCoords d (H (s, t))
      rw [← swapCoords_arcAt, hq]
  · exact star_homotopy_snd d p hp hn

/-! ## Subdivision and detection -/

open Node.ProbeTwist

variable {A : Type} [AddCommGroup A] {c : (cochain A (Curve d)).E 1}

/-- The two vertical paths of a star contraction come from individual edges.
Their potential differences give the evaluation along the entire path. -/
private theorem star_eval (hc : (cochain A (Curve d)).Cycle c)
    (v : Curve d → A)
    (he : ∀ (i j : ℕ) ⦃x y : Curve d⦄ (p : Path x y) (q : C(I, I)),
      (∀ t, arcAt d i j (q t) = p t) → pathEval p c = v y - v x)
    {x y : Curve d} (p : Path x y)
    (H : C(I × I, Curve d)) (h₁ : ∀ t, H (1, t) = p t) (h₀ : ∀ t, H (0, t) = H (0, 0))
    (hseg : ∀ t, ∃ (i j : ℕ) (q : C(I, I)), ∀ s, arcAt d i j (q s) = H (s, t)) :
    pathEval p c = v y - v x := by
  let a : Path (H (0, 0)) x :=
    ⟨⟨fun s => H (s, 0), by fun_prop⟩, rfl, (h₁ 0).trans p.source⟩
  let b : Path (H (0, 0)) y :=
    ⟨⟨fun s => H (s, 1), by fun_prop⟩, h₀ 1, (h₁ 1).trans p.target⟩
  obtain ⟨i, j, q, hq⟩ := hseg 0
  obtain ⟨k, l, r, hr⟩ := hseg 1
  have e := interval_square hc H (Path.refl (H (0, 0))) p a b h₀ h₁
    (fun _ => rfl) (fun _ => rfl)
  rw [pathEval_refl hc, zero_add, he i j a q hq, he k l b r hr] at e
  rw [← add_left_cancel_iff (a := v x - v (H (0, 0))), ← e]
  abel

/-- Compare the potential on the graph with a primitive on the parameter interval.
On each subinterval where one coordinate stays nonzero their increments agree. -/
private theorem on_graph (hc : (cochain A (Curve d)).Cycle c) (v : Curve d → A)
    (hs : ∀ ⦃x y : Curve d⦄ (p : Path x y),
      (∀ t, ∃ (i j : ℕ) (u : I), arcAt d i j u = p t) →
      ((∀ t, (p t).1.1 ≠ 0) ∨ (∀ t, (p t).1.2 ≠ 0)) → pathEval p c = v y - v x)
    {x y : Curve d} (p : Path x y)
    (hp : ∀ t, ∃ (i j : ℕ) (u : I), arcAt d i j u = p t) :
    pathEval p c = v y - v x := by
  let U : Bool → Set I := fun b =>
    if b then {t | (p t).1.1 ≠ 0} else {t | (p t).1.2 ≠ 0}
  have ho : ∀ b, IsOpen (U b) := by
    intro b
    cases b <;> simp only [U, Bool.false_eq_true, ↓reduceIte] <;>
      exact isOpen_ne_fun (by fun_prop) continuous_const
  have cover : Set.univ ⊆ ⋃ b, U b := by
    intro t _
    apply Set.mem_iUnion.mpr
    by_cases h : (p t).1.1 = 0
    · refine ⟨false, ?_⟩
      change (p t).1.2 ≠ 0
      intro h'
      have e : (p t).1.1 ^ d + (p t).1.2 ^ d = 1 := (p t).2
      simp [h, h', NeZero.ne d] at e
    · exact ⟨true, h⟩
  obtain ⟨s, hzero, hm, ⟨n, hn⟩, small⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval ho cover
  let _ : ContractibleSpace I := contractible_interval
  obtain ⟨w, hw⟩ := exists_primitive hc p.toContinuousMap
  have diff (k : ℕ) : w (s k) - w 0 = v (p (s k)) - v (p 0) := by
    induction k with
    | zero => simp [hzero]
    | succ k ih =>
      let q : C(I, I) := ⟨Set.Icc.convexComb (s k) (s (k + 1)), Set.Icc.continuous_convexComb _ _⟩
      have hz : q 0 = s k := Set.Icc.convexComb_zero _ _
      have ht : q 1 = s (k + 1) := Set.Icc.convexComb_one _ _
      let r : Path (p (s k)) (p (s (k + 1))) :=
        ⟨p.toContinuousMap.comp q, congrArg p hz, congrArg p ht⟩
      have piece : pathEval r c = v (p (s (k + 1))) - v (p (s k)) := by
        apply hs r (fun t => hp (q t))
        obtain ⟨b, hb⟩ := small k
        have hle := hm (Nat.le_succ k)
        have hq (t) : q t ∈ U b :=
          hb ⟨Set.Icc.le_convexComb hle t, Set.Icc.convexComb_le hle t⟩
        cases b
        · exact Or.inr hq
        · exact Or.inl hq
      rw [hw r q (fun _ => rfl), ht, hz] at piece
      rw [← sub_add_sub_cancel (w (s (k + 1))) (w (s k)) (w 0), piece, ih,
        sub_add_sub_cancel]
  have e := diff n
  rw [hn n le_rfl, p.source, p.target] at e
  exact (hw p (ContinuousMap.id I) (fun _ => rfl)).trans e

omit [NeZero d] in
/-- During the deformation the basepoint also moves. Its two sides
of the parameter square coincide, so their contributions cancel. -/
private theorem moving_loop (hc : (cochain A (Curve d)).Cycle c)
    (H : C(I × Curve d, Curve d)) (h : ∀ p, H (0, p) = p)
    {x : Curve d} (p : Path x x) :
    pathEval p c = pathEval (p.map (f := fun z => H (1, z)) (by fun_prop)) c := by
  let a : Path x (H (1, x)) := ⟨⟨fun s => H (s, x), by fun_prop⟩, h x, rfl⟩
  let q := p.map (f := fun z => H (1, z)) (by fun_prop)
  have e := interval_square hc (⟨fun w => H (w.1, p w.2), by fun_prop⟩ : C(I × I, Curve d))
    p q a a (fun t => h (p t)) (fun _ => rfl)
    (fun s => congrArg (fun z => H (s, z)) p.source)
    (fun s => congrArg (fun z => H (s, z)) p.target)
  rw [add_comm (pathEval a c)] at e
  exact add_right_cancel e

/-- A class on the affine Fermat curve that vanishes on all translated squares is zero. -/
theorem detect {A : Type} [AddCommGroup A] (α : cohom A (Curve d) 1)
    (h : ∀ i j : ℕ, loopValue (square d i j) α = 0) : α = 0 := by
  obtain ⟨c, hc, rfl⟩ := Cx.cl_surj α
  obtain ⟨H, h₀, h₁⟩ := retract_to_real d
  obtain ⟨v, he⟩ := edge_potential d hc (fun i j => by
    rw [← loopValue_cl _ hc]
    exact h i j)
  have hs : ∀ ⦃x y : Curve d⦄ (p : Path x y),
      (∀ t, ∃ (i j : ℕ) (u : I), arcAt d i j u = p t) →
      ((∀ t, (p t).1.1 ≠ 0) ∨ (∀ t, (p t).1.2 ≠ 0)) → pathEval p c = v y - v x := by
    intro x y p hp hn
    obtain ⟨F, a, b, sides⟩ := star_homotopy d p.toContinuousMap hp hn
    exact star_eval d hc v he p F a b sides
  apply loopValue_ext
  intro x p
  rw [map_zero, loopValue_cl _ hc, moving_loop d hc H h₀ p]
  refine (on_graph d hc v hs _ ?_).trans (sub_self _)
  intro t
  obtain ⟨r, hr, hr', eq⟩ := h₁ (p t)
  exact mem_arcs d hr hr' eq

end SectionConjecture.LogBound.PlaneAnchor.FermatGraph
