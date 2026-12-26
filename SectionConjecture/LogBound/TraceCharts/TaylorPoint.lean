import SectionConjecture.LogBound.MarkedCharts.ArcEvaluation
import SectionConjecture.LogBound.TraceCharts.EtaleLift

/-!
# The evaluated Taylor series of a chart is a point of the chart

Part (I4d) of #2120 (plan in comment 8094345431, step 4: the base condition). The room lifts
`MarkedChart.RoomLift` sit over the Taylor expansion `U.taylor q` of the chart at its centre `q`.
At an endpoint the lift is evaluated where it converges absolutely (the original Puiseux
convergence of the substituted series). This file identifies the evaluated Taylor series with
a point of the chart:
* `Absolute.smul`, `continuousOn_eval_smul`, `eval_zero_point`: a Puiseux series with
  nonnegative exponents converging absolutely at `w` converges absolutely at `τ • w` for
  `‖τ‖ ≤ 1`, continuously in `τ`, and is its constant term at `0`.
* `chartSeries U q`: the Taylor expansion as Puiseux series in the variables `U.Var` of the
  room lifts; `point`: its evaluation at `w`, a point of `S.A` over the coordinates
  `q (u i) + w (some i)` (`point_u`).
* `eval_eq_of_ray`: for a formal lift `γ` of an étale algebra converging absolutely at `w`,
  a continuous family of points along the ray `τ • w` (`‖τ‖ ≤ 1`) over the evaluated base
  points, with the constant terms at `0`, is the evaluation of `γ` at `w`. This is étale
  uniqueness along `τ ∈ closedBall 0 1` (`EtaleLift.eqOn_of_isPreconnected`); it needs no
  convergence beyond `w`.
* `eval_chartSeries_eq`: every continuous family of points `b τ` over the coordinates
  `q (u i) + τ w (some i)` with `b 0 = q` is the evaluated Taylor series at `τ = 1`; for the
  moving chart `b τ = a (z, τ s)` comes from `EtaleLift.exists_movingLift`.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Metric
open MarkedCharts

namespace TaylorPoint

/-! ### Scaling the evaluation point -/

section Scaling

variable {J K : Type} [Fintype J] [CommRing K] (σ₀ : K →+* ℂ) {w : J → ℂ} {f : Puiseux J K}

theorem norm_mon_smul_le {τ : ℂ} (hτ : ‖τ‖ ≤ 1) {i : J → ℤ} (hi : 0 ≤ i) :
    ‖mon (τ • w) i‖ ≤ ‖mon w i‖ := by
  rw [mon, mon, norm_prod, norm_prod]
  refine Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => ?_
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (hi j)
  rw [hn, zpow_natCast, zpow_natCast, Pi.smul_apply, smul_eq_mul, mul_pow, norm_mul, norm_pow,
    norm_pow]
  exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) hτ)

theorem norm_term_smul_le (hf : ∀ i ∈ f.support, 0 ≤ i) {τ : ℂ} (hτ : ‖τ‖ ≤ 1)
    (i : J → ℤ) : ‖term σ₀ (τ • w) f i‖ ≤ ‖term σ₀ w f i‖ := by
  by_cases hi : i ∈ f.support
  · rw [term, term, norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_mon_smul_le hτ (hf i hi)) (norm_nonneg _)
  · rw [HahnSeries.mem_support, not_not] at hi
    simp [term, hi]

/-- Absolute convergence at `w` gives absolute convergence at `τ • w` for `‖τ‖ ≤ 1`. -/
theorem absolute_smul (hf : ∀ i ∈ f.support, 0 ≤ i) (ha : Absolute σ₀ w f) {τ : ℂ}
    (hτ : ‖τ‖ ≤ 1) : Absolute σ₀ (τ • w) f where
  regular i hi j _ := hf i hi j
  summable := ha.summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (norm_term_smul_le σ₀ hf hτ)

/-- The evaluation at `τ • w` is continuous on the closed unit disk. -/
theorem continuousOn_eval_smul (hf : ∀ i ∈ f.support, 0 ≤ i) (ha : Absolute σ₀ w f) :
    ContinuousOn (fun τ : ℂ => eval σ₀ (τ • w) f) (closedBall 0 1) := by
  refine continuousOn_tsum (fun i => ?_) ha.summable fun i τ hτ =>
    norm_term_smul_le σ₀ hf (by simpa using hτ) i
  by_cases hi : i ∈ f.support
  · refine (continuous_const.mul ?_).continuousOn
    simp only [mon, Pi.smul_apply, smul_eq_mul]
    exact continuous_finsetProd _ fun j _ =>
      (continuous_id.mul continuous_const).zpow₀ _ fun _ => Or.inr (hf i hi j)
  · rw [HahnSeries.mem_support, not_not] at hi
    simp only [term, hi, map_zero, zero_mul]
    exact continuousOn_const

/-- At the origin a series with nonnegative exponents evaluates to its constant term. -/
theorem eval_zero_point : eval σ₀ 0 f = σ₀ (f.coeff 0) := by
  rw [eval, tsum_eq_single 0]
  · simp [term]
  · intro i hi0
    by_cases hi : i ∈ f.support
    · obtain ⟨j, hj⟩ : ∃ j, i j ≠ 0 := by
        by_contra h
        exact hi0 (funext fun j => not_not.mp fun hj => h ⟨j, hj⟩)
      rw [term, mon, Finset.prod_eq_zero (Finset.mem_univ j) (by simp [zero_zpow _ hj]),
        mul_zero]
    · rw [HahnSeries.mem_support, not_not] at hi
      simp [term, hi]

end Scaling

/-! ### Evaluation along a ray and étale uniqueness -/

section Ray

variable {J K : Type} [Fintype J] [CommRing K] (σ₀ : K →+* ℂ) {P T : Type} [CommRing P]
  [CommRing T] [Algebra P T] [Algebra.Etale P T]

/-- **Along the ray to a point of convergence, a formal lift evaluates to the continued
point.** Let `γ` be a ring map from an étale `P`-algebra `T` to Puiseux series with nonnegative
exponents, converging absolutely at `w`. A continuous family `v τ` (`‖τ‖ ≤ 1`) of points of `T`,
over the points of `P` given by evaluating `γ` at `τ • w` and with the constant terms of `γ`
at `τ = 0`, is the evaluation of `γ` at `w`. Only absolute convergence at `w` is used. -/
theorem eval_eq_of_ray (γ : T →+* Puiseux J K) (hγ : ∀ x, ∀ i ∈ (γ x).support, 0 ≤ i)
    {w : J → ℂ} (habs : ∀ x, Absolute σ₀ w (γ x)) (v : ℂ → T →+* ℂ)
    (hv : ∀ x, ContinuousOn (fun τ => v τ x) (closedBall 0 1))
    (hsame : ∀ τ ∈ closedBall (0 : ℂ) 1, ∀ d,
      v τ (algebraMap P T d) = eval σ₀ (τ • w) (γ (algebraMap P T d)))
    (h0 : ∀ x, v 0 x = σ₀ ((γ x).coeff 0)) (x : T) : eval σ₀ w (γ x) = v 1 x := by
  classical
  have hτ : ∀ τ ∈ closedBall (0 : ℂ) 1, ∀ x, Absolute σ₀ (τ • w) (γ x) :=
    fun τ h x => absolute_smul σ₀ (hγ x) (habs x) (by simpa using h)
  let u : ℂ → T →+* ℂ := fun τ => if h : τ ∈ closedBall (0 : ℂ) 1 then
    (evalRingHom σ₀ (τ • w)).comp (γ.codRestrict (absoluteRing σ₀ (τ • w)) (hτ τ h)) else v τ
  have hu : ∀ τ ∈ closedBall (0 : ℂ) 1, ∀ x, u τ x = eval σ₀ (τ • w) (γ x) :=
    fun τ h x => by simp only [u, h, ↓reduceDIte]; rfl
  have h1 : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have h0' : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hcont : ∀ a, ContinuousOn (fun τ => u τ a) (closedBall 0 1) := fun a =>
    (continuousOn_eval_smul σ₀ (hγ a) (habs a)).congr fun τ h => hu τ h a
  have hzero : u 0 = v 0 := RingHom.ext fun x => by
    rw [hu 0 h0', zero_smul, eval_zero_point, h0]
  have key := EtaleLift.eqOn_of_isPreconnected (P := P)
    (convex_closedBall (0 : ℂ) 1).isPreconnected hcont hv
    (fun τ h d => by rw [hu τ h, hsame τ h]) h0' hzero
  have := DFunLike.congr_fun (key h1) x
  rwa [hu 1 h1, one_smul] at this

end Ray

/-! ### The Taylor series of a chart -/

section Chart

variable {S : Bottom} (U : Coords S) (q : S.A →+* qbar) (σ₀ : qbar →+* ℂ)

/-- The Taylor expansion of the chart at `q`, as Puiseux series in the variables of the room
lifts (the coordinates `some i`; the root variable `none` does not occur). -/
def chartSeries : S.A →+* Puiseux U.Var qbar :=
  (sew U.Var qbar).comp ((MvPowerSeries.rename (R := qbar) some).toRingHom.comp (U.taylor q))

theorem support_chartSeries (f : S.A) : ∀ i ∈ (chartSeries U q f).support, 0 ≤ i :=
  fun _ hi => by_contra fun h => hi (coeff_sew_of_not_nonneg _ h)

theorem chartSeries_u (i : U.V) :
    chartSeries U q (U.u i) = HahnSeries.C (q (U.u i)) +
      HahnSeries.single (Sew.extend U.Var (Finsupp.single (some i) 1)) 1 := by
  simp only [chartSeries, RingHom.comp_apply, U.taylor_u, map_add, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, MvPowerSeries.rename_C, sew_C, MvPowerSeries.X_def,
    MvPowerSeries.rename_monomial, Finsupp.mapDomain_single, sew_monomial]

theorem eval_chartSeries_u (w : U.Var → ℂ) (i : U.V) :
    eval σ₀ w (chartSeries U q (U.u i)) = σ₀ (q (U.u i)) + w (some i) := by
  have hn : ∀ j, w j = 0 → 0 ≤ Sew.extend U.Var (Finsupp.single (some i) 1) j :=
    fun j _ => (Sew.mem_range_extend _).mp ⟨_, rfl⟩ j
  rw [chartSeries_u, eval_add (absolute_C _) (absolute_single _ hn), eval_C, eval_single,
    Sew.mon_extend_single, map_one, one_mul, pow_one]

theorem eval_chartSeries_zero (f : S.A) : eval σ₀ 0 (chartSeries U q f) = σ₀ (q f) := by
  rw [eval_zero_point σ₀, chartSeries, RingHom.comp_apply,
    show (0 : U.Var → ℤ) = Sew.extend U.Var 0 from (map_zero _).symm, coeff_sew,
    MvPowerSeries.coeff_zero_eq_constantCoeff_apply, RingHom.comp_apply,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPowerSeries.constantCoeff_rename,
    U.constantCoeff_taylor]

/-- The evaluated Taylor series, where it converges absolutely, as a point of the chart. -/
def point (w : U.Var → ℂ) (habs : ∀ f, Absolute σ₀ w (chartSeries U q f)) : S.A →+* ℂ :=
  (evalRingHom σ₀ w).comp ((chartSeries U q).codRestrict (absoluteRing σ₀ w) habs)

theorem point_apply (w : U.Var → ℂ) (habs : ∀ f, Absolute σ₀ w (chartSeries U q f))
    (f : S.A) : point U q σ₀ w habs f = eval σ₀ w (chartSeries U q f) := rfl

/-- **The evaluated Taylor series is the point over the shifted coordinates.** Let the Taylor
series of the chart converge absolutely at `w`, and let `b τ` (`‖τ‖ ≤ 1`) be a continuous
family of points of the chart over the coordinates `q (u i) + τ w (some i)`, with `b 0 = q`.
Then the evaluated Taylor series at `w` is `b 1`. -/
theorem eval_chartSeries_eq (w : U.Var → ℂ) (habs : ∀ f, Absolute σ₀ w (chartSeries U q f))
    (b : ℂ → S.A →+* ℂ) (hb : ∀ f, ContinuousOn (fun τ => b τ f) (closedBall 0 1))
    (hb0 : b 0 = σ₀.comp q)
    (hbu : ∀ τ ∈ closedBall (0 : ℂ) 1, ∀ i, b τ (U.u i) = σ₀ (q (U.u i)) + τ * w (some i))
    (f : S.A) : eval σ₀ w (chartSeries U q f) = b 1 f := by
  let _ := (MvPolynomial.aeval (R := ℚ) U.u).toRingHom.toAlgebra
  have : Algebra.Etale (MvPolynomial U.V ℚ) S.A := U.etale
  refine eval_eq_of_ray σ₀ (P := MvPolynomial U.V ℚ) (chartSeries U q) (support_chartSeries U q)
    habs b hb (fun τ h x => ?_) (fun x => ?_) f
  · let pt := point U q σ₀ (τ • w) fun f =>
      absolute_smul σ₀ (support_chartSeries U q f) (habs f) (by simpa using h)
    have e : (b τ).comp (algebraMap (MvPolynomial U.V ℚ) S.A) =
        pt.comp (algebraMap (MvPolynomial U.V ℚ) S.A) := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
      · exact DFunLike.congr_fun (RingHom.ext_rat
          ((b τ).comp ((algebraMap (MvPolynomial U.V ℚ) S.A).comp MvPolynomial.C))
          (pt.comp ((algebraMap (MvPolynomial U.V ℚ) S.A).comp MvPolynomial.C))) r
      · have hx : algebraMap (MvPolynomial U.V ℚ) S.A (MvPolynomial.X i) = U.u i :=
          MvPolynomial.aeval_X U.u i
        rw [RingHom.comp_apply, RingHom.comp_apply, hx, point_apply, eval_chartSeries_u,
          hbu τ h i, Pi.smul_apply, smul_eq_mul]
    exact DFunLike.congr_fun e x
  · rw [hb0, RingHom.comp_apply, ← eval_chartSeries_zero U q σ₀ x, eval_zero_point]

end Chart

end TaylorPoint

end

end SectionConjecture.LogBound.TraceCharts
