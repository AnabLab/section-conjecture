import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Factoring the quadratic terms at an ordinary node

Use the same square root at the central point for all perturbations with
the same face. The explicit formula then gives the same coordinate functions
wherever the coefficients agree. See C2.5–7 on #2721.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.PlaneAnchor.Node

open Filter Topology

/-- The root of a discriminant near r² that takes the value r there. -/
def branchRoot (r d : ℂ) : ℂ :=
  r * Complex.exp (Complex.log (d / r ^ 2) / 2)

namespace TangentFactors

/-- Where `d ≠ 0`, the branch `branchRoot r d` is a square root of `d`. -/
theorem branchRoot_sq {r d : ℂ} (hr : r ≠ 0) (hd : d ≠ 0) : branchRoot r d ^ 2 = d := by
  have hq : d / r ^ 2 ≠ 0 := div_ne_zero hd (pow_ne_zero 2 hr)
  rw [branchRoot, mul_pow, sq (Complex.exp _), ← Complex.exp_add, add_halves, Complex.exp_log hq]
  field_simp

/-- The branch takes the value `r` at `r ^ 2`. -/
theorem branchRoot_self {r : ℂ} (hr : r ≠ 0) : branchRoot r (r ^ 2) = r := by
  simp [branchRoot, div_self (pow_ne_zero 2 hr)]

/-- The branch is analytic along an analytic function which takes the value `r ^ 2` at the
centre: there the quotient by `r ^ 2` is `1`, which lies in the slit plane. -/
theorem analyticAt_branchRoot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {d : E → ℂ} {z₀ : E} {r : ℂ} (hd : AnalyticAt ℂ d z₀) (hr : r ≠ 0) (h : d z₀ = r ^ 2) :
    AnalyticAt ℂ (fun z => branchRoot r (d z)) z₀ := by
  have hq : AnalyticAt ℂ (fun z => d z / r ^ 2) z₀ :=
    hd.div analyticAt_const (pow_ne_zero 2 hr)
  have hslit : d z₀ / r ^ 2 ∈ Complex.slitPlane := by
    rw [h, div_self (pow_ne_zero 2 hr)]
    exact Complex.one_mem_slitPlane
  exact analyticAt_const.mul ((hq.clog hslit).div analyticAt_const two_ne_zero).cexp

/-- At a point where both fibre coordinates vanish, the derivative of `f z * y + g z * x` in the
fibre direction `(s, t)` is `f z₀ * t + g z₀ * s`: the derivatives of `f` and `g` drop out. -/
theorem fderiv_fibre {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] {p : B}
    {f g : B × ℂ × ℂ → ℂ} (hf : DifferentiableAt ℂ f (p, 0, 0))
    (hg : DifferentiableAt ℂ g (p, 0, 0)) (s t : ℂ) :
    fderiv ℂ (fun z : B × ℂ × ℂ => f z * z.2.2 + g z * z.2.1) (p, 0, 0) (0, s, t) =
      f (p, 0, 0) * t + g (p, 0, 0) * s := by
  have hx : HasFDerivAt (fun z : B × ℂ × ℂ => z.2.1)
      ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (.snd ℂ B (ℂ × ℂ))) (p, 0, 0) :=
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (.snd ℂ B (ℂ × ℂ))).hasFDerivAt
  have hy : HasFDerivAt (fun z : B × ℂ × ℂ => z.2.2)
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (.snd ℂ B (ℂ × ℂ))) (p, 0, 0) :=
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (.snd ℂ B (ℂ × ℂ))).hasFDerivAt
  have h := ((hf.hasFDerivAt.mul hy).add (hg.hasFDerivAt.mul hx)).fderiv
  refine (DFunLike.congr_fun h (0, s, t)).trans ?_
  simp

end TangentFactors

open TangentFactors in
/-- After translation to a critical point, the analytic coefficients may
depend on both the parameters and the two fibre coordinates. If the
vertical line is not tangent, the two factors are transverse coordinates. -/
theorem tangent_factors {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {p : B} {a b c : B × ℂ × ℂ → ℂ} {r : ℂ}
    (ha : AnalyticAt ℂ a (p, 0, 0)) (hb : AnalyticAt ℂ b (p, 0, 0))
    (hc : AnalyticAt ℂ c (p, 0, 0)) (hn : c (p, 0, 0) ≠ 0) (hr : r ≠ 0)
    (hd : r ^ 2 = b (p, 0, 0) ^ 2 - 4 * a (p, 0, 0) * c (p, 0, 0)) :
    let z₀ := (p, (0 : ℂ), (0 : ℂ))
    let R := fun z => branchRoot r (b z ^ 2 - 4 * a z * c z)
    let u := fun z : B × ℂ × ℂ => z.2.2 + (b z + R z) / (2 * c z) * z.2.1
    let v := fun z : B × ℂ × ℂ => c z * z.2.2 + (b z - R z) / 2 * z.2.1
    AnalyticAt ℂ u z₀ ∧ AnalyticAt ℂ v z₀ ∧
    (∀ᶠ z in 𝓝 z₀, u z * v z = a z * z.2.1 ^ 2 + b z * z.2.1 * z.2.2 + c z * z.2.2 ^ 2) ∧
    fderiv ℂ u z₀ (0, 1, 0) * fderiv ℂ v z₀ (0, 0, 1) -
      fderiv ℂ u z₀ (0, 0, 1) * fderiv ℂ v z₀ (0, 1, 0) = r := by
  intro z₀ R u v
  have hdisc : AnalyticAt ℂ (fun z => b z ^ 2 - 4 * a z * c z) z₀ :=
    (hb.pow 2).sub ((analyticAt_const.mul ha).mul hc)
  have hR : AnalyticAt ℂ R z₀ := analyticAt_branchRoot hdisc hr hd.symm
  have hRz : R z₀ = r := by
    change branchRoot r (b (p, 0, 0) ^ 2 - 4 * a (p, 0, 0) * c (p, 0, 0)) = r
    rw [← hd, branchRoot_self hr]
  have hx : AnalyticAt ℂ (fun z : B × ℂ × ℂ => z.2.1) z₀ :=
    analyticAt_fst.comp analyticAt_snd
  have hy : AnalyticAt ℂ (fun z : B × ℂ × ℂ => z.2.2) z₀ :=
    analyticAt_snd.comp analyticAt_snd
  have hg : AnalyticAt ℂ (fun z => (b z + R z) / (2 * c z)) z₀ :=
    (hb.add hR).div (analyticAt_const.mul hc) (mul_ne_zero two_ne_zero hn)
  have hh : AnalyticAt ℂ (fun z => (b z - R z) / 2) z₀ :=
    (hb.sub hR).div analyticAt_const two_ne_zero
  refine ⟨hy.add (hg.mul hx), (hc.mul hy).add (hh.mul hx), ?_, ?_⟩
  · have hdn : b z₀ ^ 2 - 4 * a z₀ * c z₀ ≠ 0 := by
      change b (p, 0, 0) ^ 2 - 4 * a (p, 0, 0) * c (p, 0, 0) ≠ 0
      rw [← hd]
      exact pow_ne_zero 2 hr
    filter_upwards [hdisc.continuousAt.eventually_ne hdn, hc.continuousAt.eventually_ne hn]
      with z hz hcz
    have hsq : R z ^ 2 = b z ^ 2 - 4 * a z * c z := branchRoot_sq hr hz
    change (z.2.2 + (b z + R z) / (2 * c z) * z.2.1) *
      (c z * z.2.2 + (b z - R z) / 2 * z.2.1) = _
    field_simp
    linear_combination (-z.2.1 ^ 2) * hsq
  · have hu (s t : ℂ) : fderiv ℂ u z₀ (0, s, t) = t + (b z₀ + r) / (2 * c z₀) * s := by
      have := fderiv_fibre (differentiableAt_const (1 : ℂ)) hg.differentiableAt s t
      simp only [one_mul] at this
      rw [← hRz]
      exact this
    have hv (s t : ℂ) : fderiv ℂ v z₀ (0, s, t) = c z₀ * t + (b z₀ - r) / 2 * s := by
      rw [← hRz]
      exact fderiv_fibre hc.differentiableAt hh.differentiableAt s t
    have hn' : c z₀ ≠ 0 := hn
    rw [hu, hu, hv, hv]
    field_simp
    ring

end SectionConjecture.LogBound.PlaneAnchor.Node
