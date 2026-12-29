import OAI.NumberTheory.Transcendence.Geo.An.Hadamard

/-!
# The quadratic expansion at a moving critical point

Translate each critical point to the origin of the two fibre coordinates.
Take the analytic divided difference twice along the same vertical segment.
This gives an exact expansion with holomorphic coefficients that retain
the dependence on the base parameter.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open Filter Topology
open OAI.NumberTheory.Transcendence

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]

/-- The second divided difference evaluated on two vertical vectors. -/
def second (F : B × ℂ × ℂ → ℂ) (z : B × ℂ × ℂ) (a b : ℂ × ℂ) : ℂ :=
  Analytic.divDiff (fun q : B × ℂ × ℂ => Analytic.divDiff F q (q.1, 0))
    z (z.1, 0) (0, a) (0, b)

/-- Coefficient of the square of the first coordinate. -/
def qa (F : B × ℂ × ℂ → ℂ) (z : B × ℂ × ℂ) : ℂ :=
  second F z (1, 0) (1, 0)

/-- Mixed coefficient, retaining both orders of the two directions. -/
def qb (F : B × ℂ × ℂ → ℂ) (z : B × ℂ × ℂ) : ℂ :=
  second F z (1, 0) (0, 1) + second F z (0, 1) (1, 0)

/-- Coefficient of the square of the second coordinate. -/
def qc (F : B × ℂ × ℂ → ℂ) (z : B × ℂ × ℂ) : ℂ :=
  second F z (0, 1) (0, 1)

/-- Expand the two equal arguments by bilinearity. -/
theorem second_diag (F : B × ℂ × ℂ → ℂ) (z : B × ℂ × ℂ) (a : ℂ × ℂ) :
    second F z a a = qa F z * a.1 ^ 2 + qb F z * a.1 * a.2 + qc F z * a.2 ^ 2 := by
  have h : ((0 : B), a) =
      a.1 • ((0 : B), (1 : ℂ), (0 : ℂ)) + a.2 • ((0 : B), (0 : ℂ), (1 : ℂ)) := by
    simp [Prod.smul_mk]
  unfold qa qb qc second
  rw [h]
  simp only [map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul]
  ring

variable [FiniteDimensional ℂ B] {p : B} {F : B × ℂ × ℂ → ℂ}

/-- Taking one divided difference along the vertical slice preserves analyticity. -/
theorem analytic_vertical_divDiff {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [CompleteSpace Y] {f : B × ℂ × ℂ → Y} (hf : AnalyticAt ℂ f (p, 0)) :
    AnalyticAt ℂ (fun z : B × ℂ × ℂ => Analytic.divDiff f z (z.1, 0)) (p, 0) := by
  have hr : AnalyticAt ℂ (fun z : B × ℂ × ℂ => (z.1, (0 : ℂ × ℂ))) (p, 0) :=
    analyticAt_fst.prod analyticAt_const
  exact (Analytic.divDiff_analyticAt hf).comp₂ (x := (p, (0 : ℂ × ℂ))) (f := id)
    (g := fun z : B × ℂ × ℂ => (z.1, (0 : ℂ × ℂ))) analyticAt_id hr

/-- Analyticity in all parameters for any two fixed directions. -/
theorem analyticAt_second (hF : AnalyticAt ℂ F (p, 0)) (a b : ℂ × ℂ) :
    AnalyticAt ℂ (fun z => second F z a b) (p, 0) := by
  have h := analytic_vertical_divDiff (analytic_vertical_divDiff hF)
  have ha := ((ContinuousLinearMap.apply ℂ ((B × ℂ × ℂ) →L[ℂ] ℂ) ((0 : B), a)).analyticAt
    _).fun_comp h
  exact ((ContinuousLinearMap.apply ℂ ℂ ((0 : B), b)).analyticAt _).fun_comp ha

/-- The first pure quadratic coefficient is analytic. -/
theorem analyticAt_qa (hF : AnalyticAt ℂ F (p, 0)) : AnalyticAt ℂ (qa F) (p, 0) :=
  analyticAt_second hF (1, 0) (1, 0)

/-- The mixed coefficient is analytic. -/
theorem analyticAt_qb (hF : AnalyticAt ℂ F (p, 0)) : AnalyticAt ℂ (qb F) (p, 0) :=
  (analyticAt_second hF (1, 0) (0, 1)).add (analyticAt_second hF (0, 1) (1, 0))

/-- The second pure quadratic coefficient is analytic. -/
theorem analyticAt_qc (hF : AnalyticAt ℂ F (p, 0)) : AnalyticAt ℂ (qc F) (p, 0) :=
  analyticAt_second hF (0, 1) (0, 1)

/-- The linear term vanishes along the translated critical section. -/
theorem quadratic_expansion (hF : AnalyticAt ℂ F (p, 0))
    (hc : ∀ᶠ s in 𝓝 p, ∀ a : ℂ × ℂ, fderiv ℂ F (s, 0) (0, a) = 0) :
    ∀ᶠ z in 𝓝 (p, (0 : ℂ × ℂ)), F z = F (z.1, 0) +
      (qa F z * z.2.1 ^ 2 + qb F z * z.2.1 * z.2.2 + qc F z * z.2.2 ^ 2) := by
  let L := fun z : B × ℂ × ℂ => Analytic.divDiff F z (z.1, 0)
  have hL : AnalyticAt ℂ L (p, 0) := analytic_vertical_divDiff hF
  have ht₁ : Tendsto (@Prod.fst B (ℂ × ℂ)) (𝓝 (p, 0)) (𝓝 p) := continuous_fst.tendsto _
  have ht : Tendsto (fun z : B × ℂ × ℂ => (z, (z.1, (0 : ℂ × ℂ)))) (𝓝 (p, 0))
      (𝓝 ((p, 0), (p, 0))) := tendsto_id.prodMk_nhds (ht₁.prodMk_nhds tendsto_const_nhds)
  filter_upwards [ht.eventually (Analytic.divDiff_eventually hF),
    ht.eventually (Analytic.divDiff_eventually hL), ht₁.eventually hc] with z h₁ h₂ hz
  change L z (z - (z.1, 0)) = F z - F (z.1, 0) at h₁
  change Analytic.divDiff L z (z.1, 0) (z - (z.1, 0)) = L z - L (z.1, 0) at h₂
  have e : z - (z.1, (0 : ℂ × ℂ)) = (0, z.2) := by ext <;> simp
  rw [e] at h₁ h₂
  have h₀ : L (z.1, 0) (0, z.2) = 0 := by
    simp only [L, Analytic.divDiff_self, hz]
  rw [← second_diag]
  change F z = F (z.1, 0) + Analytic.divDiff L z (z.1, 0) (0, z.2) (0, z.2)
  rw [h₂, sub_apply, h₁, h₀, sub_zero, add_comm, sub_add_cancel]

end SectionConjecture.LogBound.PlaneAnchor.Node
