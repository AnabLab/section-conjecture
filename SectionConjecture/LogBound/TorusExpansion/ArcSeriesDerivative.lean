import OAI.NumberTheory.ShaAV.Analytic.Complex
import OAI.NumberTheory.ShaAV.Analytic.Lipschitz
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.RingTheory.MvPowerSeries.Derivative

/-!
# Velocity of a convergent scalar series

Restrict a multivariate expansion to a coordinate line. Only the multiples
of one basis vector contribute. The coefficient of the linear term then
gives the ordinary complex derivative of the analytic function.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusExpansion

open OAI.NumberTheory.RankCircuits.EC MvPowerSeries Filter Topology

variable {h : ℕ} {x : Fin h → ℂ} {f : (Fin h → ℂ) → ℂ}
    {F : MvPowerSeries (Fin h) ℂ}

private theorem axis_sum (i : Fin h) (t a : ℂ)
    (hs : (World.inf (RingEquiv.refl ℂ)).Sums F (Pi.single i t) a) :
    HasSum (fun n : ℕ => t ^ n * coeff (Finsupp.single i n) F) a := by
  let term := fun d => coeff d F * World.monomialValue d (Pi.single i t)
  have sum : HasSum term a := World.hasSum_iff_loc.mp (World.sums_iff.mp hs)
  have van : ∀ d, d ∉ Set.range (Finsupp.single i : ℕ → (Fin h →₀ ℕ)) → term d = 0 := by
    intro d hd
    have ex : ∃ j, j ≠ i ∧ d j ≠ 0 := by
      by_contra! he
      apply hd
      refine ⟨d i, ?_⟩
      ext j
      by_cases hji : j = i
      · simp [hji]
      · rw [Finsupp.single_eq_of_ne hji, he j hji]
    obtain ⟨j, hji, hj⟩ := ex
    unfold term World.monomialValue Finsupp.prod
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hj)
    change (Pi.single i t : Fin h → ℂ) j ^ d j = 0
    rw [Pi.single_eq_of_ne hji, zero_pow hj]
  have eq : term ∘ Finsupp.single i =
      fun n : ℕ => t ^ n * coeff (Finsupp.single i n) F := by
    funext n
    simp only [Function.comp_apply, term, World.monomialValue]
    rw [Finsupp.prod_single_index (h := fun j n => (Pi.single i t : Fin h → ℂ) j ^ n)
      (by simp), Pi.single_eq_same, mul_comm]
  rw [← eq]
  exact ((Finsupp.single_injective i).hasSum_iff van).mpr sum

set_option maxHeartbeats 400000 in
theorem axis_derivative (hf : (World.inf (RingEquiv.refl ℂ)).HasSeriesAt f x F)
    (i : Fin h) : fderiv ℂ f x (Pi.single i 1) = constantCoeff (pderiv i F) := by
  let v : Fin h → ℂ := Pi.single i 1
  let p := FormalMultilinearSeries.ofScalars ℂ (fun n => coeff (Finsupp.single i n) F)
  have series : HasFPowerSeriesAt (fun z : ℂ => f (x + z • v)) p 0 := by
    obtain ⟨r, hr, sum⟩ := hf
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with z hz
    have norm : ‖z‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hz
    have inside : Pi.single i z ∈ (World.inf (RingEquiv.refl ℂ)).disc
        (fun _ : Fin h => r) := by
      intro j
      change ‖(Pi.single i z : Fin h → ℂ) j‖ < r
      by_cases e : j = i
      · simpa [e] using norm
      · simpa [Pi.single_eq_of_ne e] using hr
    have eq : z • v = Pi.single i z := by
      funext j
      by_cases e : j = i <;> simp [v, Pi.single_apply, e]
    simp only [p, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, zero_add, eq]
    exact axis_sum i z _ (sum _ inside)
  have line : HasDerivAt (fun z : ℂ => x + z • v) v 0 := by
    simpa using (((hasDerivAt_id' (0 : ℂ)).smul_const v).const_add x)
  have df : HasFDerivAt f (fderiv ℂ f x) (x + (0 : ℂ) • v) := by
    simpa using hf.analyticAt.differentiableAt.hasFDerivAt
  have eq := (df.comp_hasDerivAt 0 line).unique series.hasDerivAt
  change fderiv ℂ f x v = p.coeff 1 at eq
  simpa [p, v, FormalMultilinearSeries.coeff_ofScalars,
    ← coeff_zero_eq_constantCoeff_apply, coeff_pderiv] using eq

theorem series_derivative (hf : (World.inf (RingEquiv.refl ℂ)).HasSeriesAt f x F)
    (v : Fin h → ℂ) :
    fderiv ℂ f x v = ∑ i, v i * constantCoeff (pderiv i F) := by
  have decomp : ∑ i, v i • (Pi.single i 1 : Fin h → ℂ) = v := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [← decomp]
  simp only [map_sum, map_smul, smul_eq_mul, axis_derivative hf]

end SectionConjecture.LogBound.TorusExpansion
