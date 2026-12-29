import SectionConjecture.LogBound.PlaneAnchor.LocalForm

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open Filter Topology

/-- C2.12–15 of trperiod, Lemma `lem:gen`. A single parameter neighbourhood
works for all points of the affine plane. The derivative is the total
derivative on the base, free coefficients, time and plane coordinates. -/
theorem pencil_differentiable {d : ℕ} {S R : Type}
    [NormedAddCommGroup S] [NormedSpace ℂ S] [CommRing R]
    (e : S → R →+* ℂ) (a b : Terms d → R) (p : S) (g : Terms d → ℂ)
    (he : ∀ r, AnalyticAt ℂ (fun t => e t r) p) :
    ∀ᶠ t in 𝓝 (p, g, (0 : ℂ)), ∀ z : ℂ × ℂ,
      DifferentiableAt ℂ (analyticPencil e a b).equation (t, z) := by
  have hc : ∀ᶠ t in 𝓝 (p, g, (0 : ℂ)),
      ∀ i, AnalyticAt ℂ (fun s => localForm e a b s i) t :=
    eventually_all.2 fun i => (localForm_analytic (g := g) he i).eventually_analyticAt
  filter_upwards [hc] with t ht z
  rw [show (analyticPencil e a b).equation = fun s =>
      MvPolynomial.eval ![s.2.2, 1, s.2.1] (form (localForm e a b s.1)) from
    funext localForm_chart]
  exact (analytic_form (c := fun s : (S × (Terms d → ℂ) × ℂ) × ℂ × ℂ => localForm e a b s.1)
    (fun i => (ht i).comp_of_eq analyticAt_fst rfl)
    (analyticAt_fst.comp analyticAt_snd) (analyticAt_snd.comp analyticAt_snd)).differentiableAt

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
