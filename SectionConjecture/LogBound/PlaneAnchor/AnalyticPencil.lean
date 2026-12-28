import SectionConjecture.LogBound.PlaneAnchor.NodalForm
import SectionConjecture.LogBound.PlaneAnchor.NodalJet
import SectionConjecture.LogBound.PlaneAnchor.NodalCharts
import Mathlib.Analysis.Analytic.Polynomial

/-!
# The analytic pencil on the full coefficient face

Every chart uses the same labels and the prescribed first variation.
Restricting the final incidence chart at any complex mark gives
a moving analytic node for every choice of the free coefficients.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open Filter Topology MvPolynomial

variable {d : ℕ} {R S : Type} [CommRing R] [NormedAddCommGroup S] [NormedSpace ℂ S]

/-- Evaluate the affine polynomial with its moving coefficients and coordinates. -/
theorem analytic_form {c : S → Terms d → ℂ} {x y : S → ℂ} {p : S}
    (hc : ∀ i, AnalyticAt ℂ (fun s => c s i) p)
    (hx : AnalyticAt ℂ x p) (hy : AnalyticAt ℂ y p) :
    AnalyticAt ℂ (fun s => eval ![y s, 1, x s] (form (c s))) p := by
  simp only [form, map_sum, eval_monomial]
  refine Finset.analyticAt_fun_sum _ fun i _ => (hc i).mul ?_
  let f (s : S) := ![y s, (1 : ℂ), x s]
  have h (j : Fin 3) : AnalyticAt ℂ (fun s => f s j) p := by
    fin_cases j
    · exact hy
    · exact analyticAt_const
    · exact hx
  simpa only [aeval_eq_eval, eval_monomial, one_mul] using
    AnalyticAt.aeval_mvPolynomial (f := f) h (monomial i.val (1 : ℂ))

/-- The unscaled equation in x and y over an analytic reading of the base. -/
def analyticPencil (e : S → R →+* ℂ) (a b : Terms d → R) :
    Node.Pencil S (Terms d → ℂ) where
  central t := eval ![t.2.2, 1, t.2.1] (form (e t.1 ∘ a))
  first t := eval ![t.2.2, 1, t.2.1] (form (e t.1 ∘ b))
  free t := eval ![t.2.2, 1, t.2.1] (form t.1.2.1)

private theorem node_eval {F : MvPolynomial (Fin 3) ℂ} {v : Fin 3 → ℂ}
    (h : ordinaryAt F v) (h1 : v 1 = 1) :
    let f := fun z : ℂ × ℂ => eval ![z.2, 1, z.1] F
    f (v 2, v 0) = 0 ∧ fderiv ℂ f (v 2, v 0) = 0 ∧
      Node.ordinary (fun z => f ((v 2, v 0) + z)) := by
  intro f
  have he : v = ![v 0, 1, v 2] := by
    funext i
    fin_cases i
    · rfl
    · exact h1
    · rfl
  rw [he] at h
  exact ⟨h.1, nodal_jet F _ _ h.2.2.1 h.2.1 h.2.2.2.1 h.2.2.2.2⟩

/-- Each marked node has a single choice of branch coordinates compatible
on the whole time-zero face, even at zero free coefficients. -/
theorem analytic_nodes [FiniteDimensional ℂ S] {N : Type} {p : S}
    (e : S → R →+* ℂ) (he : ∀ r, AnalyticAt ℂ (fun s => e s r) p)
    (a b : Terms d → R) (v : N → Fin 3 → R)
    (h : ∀ s : R →+* ℂ, NodalForm (s ∘ a) (fun i => s ∘ v i))
    (hu : ∀ i, IsUnit (eval (v i) (form b))) (i : N) :
    let F := analyticPencil e a b
    let c := fun s => (e s (v i 2), e s (v i 0))
    F.Nodal p c ∧ Nonempty (Node.Charts F p c) := by
  intro F c
  have test (s : S) := node_eval ((h (e s)).node i) ((h (e s)).affine i)
  have poly (r : Terms d → R) :
      AnalyticAt ℂ (fun t : S × ℂ × ℂ => eval ![t.2.2, 1, t.2.1] (form (e t.1 ∘ r)))
        (p, c p) :=
    analytic_form (c := fun t : S × ℂ × ℂ => e t.1 ∘ r)
      (x := fun t => t.2.1) (y := fun t => t.2.2)
      (fun j => (he (r j)).comp_of_eq analyticAt_fst rfl)
      (analyticAt_fst.comp analyticAt_snd) (analyticAt_snd.comp analyticAt_snd)
  refine (fun h : F.Nodal p c => ⟨h, h.charts⟩) ?_
  refine ⟨(he _).prod (he _), poly a, poly b, ?_, ?_, (test p).2.2, ?_⟩
  · intro g
    apply analytic_form
    · intro j
      exact ((ContinuousLinearMap.proj j : (Terms d → ℂ) →L[ℂ] ℂ).analyticAt _).comp
        (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst))
    · exact analyticAt_fst.comp analyticAt_snd
    · exact analyticAt_snd.comp analyticAt_snd
  · exact Eventually.of_forall fun s => ⟨(test s).1, (test s).2.1⟩
  · have good := ((hu i).map (e p)).ne_zero
    rw [eval₂_comp, eval₂_eq_eval_map, map_form] at good
    have hv : e p ∘ v i = ![e p (v i 0), 1, e p (v i 2)] := by
      funext k
      fin_cases k
      · rfl
      · exact (h (e p)).affine i
      · rfl
    rw [hv] at good
    exact good

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
