import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreBranches
import OAI.NumberTheory.Transcendence.IteratedPeriods.LegendreRecovery
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Tactic.LinearCombination

/-!
# Normalization of the invariant column of the Legendre limit

Use the calibrated branch of the inverse comparison. The arithmetic
identification of the rational graph generator remains a separate input.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.PlaneAnchor.LegendreScale

open Matrix Filter Topology
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreFamily

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {X : Panel 2 (line E).H Ix}

/-- The scalar is common to all marks in the original period frame. -/
theorem determinant (h : BettiBranches X) (hs : X.Sound) :
    ∃ q : ℚ, q ≠ 0 ∧ ∀ s, (X.P s).val.det = (q : ℂ) * tatePeriod := by
  let d s := (X.P s).val.det
  have mem (s) : d s ∈ Set.range (fun q : ℚ => (q : ℂ) * tatePeriod) := by
    obtain ⟨B, b, e⟩ := h s
    obtain ⟨q, hq⟩ := IteratedPeriods.Legendre.periodRecovery.det (B.comparison _ b)
    have mul : ((X.P s)⁻¹).val.det * d s = 1 := by
      unfold d
      rw [← det_mul, Units.inv_mul, det_one]
    rw [e.self_of_nhds, hq] at mul
    have ne : (q : ℂ) ≠ 0 := by intro hz; simp [hz] at mul
    refine ⟨q⁻¹, ?_⟩
    dsimp only
    rw [Rat.cast_inv, inv_mul_eq_iff_eq_mul₀ ne]
    rw [mul_comm (q : ℂ), mul_assoc, inv_mul_eq_iff_eq_mul₀ tatePeriod_ne_zero, mul_one] at mul
    exact mul.symm
  have c : Continuous d := (Units.continuous_val.comp hs.cont).matrix_det
  have ss := (Set.countable_range _).isTotallyDisconnected _
    (Set.range_subset_iff.mpr mem) (isPreconnected_range c)
  obtain ⟨q, hq⟩ := mem (line E).H.zero
  refine ⟨q, ?_, fun s => (ss (Set.mem_range_self s) (Set.mem_range_self _)).trans hq.symm⟩
  rintro rfl
  exact (X.P (line E).H.zero).det_ne_zero (by simpa [d] using hq.symm)

/-- In the Euler solution the exponential sits to the right of the
constant. Its logarithmic scalar includes the Tate period. -/
theorem limit_determinant (h : BettiBranches X) (hs : X.Sound)
    {α : Type} {l : Filter α} [l.NeBot] (s : α → (line E).H.Mark)
    (U : GL Ix ℂ) (G : α → Sq) (z : α → ℂ) (hg : Tendsto G l (𝓝 1))
    (eq : ∀ᶠ i in l, (X.P (s i)).val = U.val * (1 + z i • (-num 0)) * G i) :
    ∃ q : ℚ, q ≠ 0 ∧ U.val.det = (q : ℂ) * tatePeriod := by
  obtain ⟨q, ne, det⟩ := determinant h hs
  refine ⟨q, ne, ?_⟩
  have unip (x : ℂ) : (1 + x • (-num 0)).det = 1 := by
    simp [Matrix.det_fin_two, num]
    ring
  have t : Tendsto (fun i => (G i).det) l (𝓝 1) := by
    simpa [Function.comp_def] using (continuous_id.matrix_det.tendsto (1 : Sq)).comp hg
  have u : Tendsto (fun i => U.val.det * (G i).det) l (𝓝 U.val.det) := by
    simpa using t.const_mul U.val.det
  refine tendsto_nhds_unique u (tendsto_const_nhds.congr' ?_)
  filter_upwards [eq] with i hi
  rw [← det (s i), hi, det_mul, det_mul, unip, mul_one]

/-- The given rational column j is the image of an algebraic multiple
of the residue applied to the first de Rham basis vector. -/
theorem normalize (U : GL Ix ℂ) {q : ℚ} (hq : q ≠ 0)
    (det : U.val.det = (q : ℂ) * tatePeriod)
    (N : Sq) (res : N * U.val = tatePeriod • (U.val * (-num 0)))
    (j k : Ix → ℚ) (hj : j ≠ 0) {a : ℚ} (ha : a ≠ 0)
    (turn : N *ᵥ (fun i => (k i : ℂ)) = (a : ℂ) • (fun i => (j i : ℂ))) :
    ∃ c : ℂ, c ≠ 0 ∧ IsAlgebraic ℚ c ∧
      U.val *ᵥ (c • ![-(1 : ℂ)/3, 1]) = fun i => (j i : ℂ) := by
  let v := U.inv *ᵥ (fun i => (j i : ℂ))
  let w := U.inv *ᵥ (fun i => (k i : ℂ))
  have jv : U.val *ᵥ v = fun i => (j i : ℂ) := by
    unfold v; rw [mulVec_mulVec, U.val_inv, one_mulVec]
  have kw : U.val *ᵥ w = fun i => (k i : ℂ) := by
    unfold w; rw [mulVec_mulVec, U.val_inv, one_mulVec]
  have e : tatePeriod • ((-num 0) *ᵥ w) = (a : ℂ) • v := by
    apply Matrix.mulVec_injective_of_isUnit U.isUnit
    rw [mulVec_smul, mulVec_smul, mulVec_mulVec, ← smul_mulVec, ← res,
      ← mulVec_mulVec, kw, jv, turn]
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have e₀ := congrFun e 0
  have e₁ := congrFun e 1
  simp [num, dotProduct, Fin.sum_univ_two] at e₀ e₁
  have v₀ : v 0 = -v 1 / 3 := by
    apply mul_left_cancel₀ ha'
    linear_combination -e₀ - e₁ / 3
  have ev : v 1 • ![-(1 : ℂ)/3, 1] = v := by
    funext i
    fin_cases i <;> simp [v₀]
    ring
  have cmp := (congrArg U.val.mulVec ev).trans jv
  refine ⟨v 1, ?_, ?_, cmp⟩
  · intro hz
    rw [hz, zero_smul, mulVec_zero] at cmp
    apply hj
    funext i
    simpa using (congrFun cmp i).symm
  · have area : (k 0 : ℂ) * j 1 - (k 1 : ℂ) * j 0 = q * (a : ℂ) * (v 1)^2 := by
      calc
        _ = (U.val *ᵥ w) 0 * (U.val *ᵥ v) 1 - (U.val *ᵥ w) 1 * (U.val *ᵥ v) 0 := by
          rw [kw, jv]
        _ = U.val.det * (w 0 * v 1 - w 1 * v 0) := by
          simp [Matrix.det_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          ring
        _ = _ := by
          rw [det, v₀]
          linear_combination (q : ℂ) * v 1 * e₁
    have sq : (v 1)^2 = algebraMap ℚ ℂ ((k 0 * j 1 - k 1 * j 0) / (q * a)) := by
      have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq
      simp only [map_div₀, map_sub, map_mul, eq_ratCast]
      apply (eq_div_iff (mul_ne_zero hq' ha')).mpr
      rw [area, mul_comm]
    apply isAlgebraic_iff_isIntegral.mpr
    apply IsIntegral.of_pow (n := 2) (by decide)
    rw [sq]
    exact isIntegral_algebraMap

end SectionConjecture.LogBound.PlaneAnchor.LegendreScale
