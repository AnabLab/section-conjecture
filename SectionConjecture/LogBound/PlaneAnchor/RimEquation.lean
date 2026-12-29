import SectionConjecture.LogBound.PlaneAnchor.LocalForm
import SectionConjecture.LogBound.PlaneAnchor.PlanePatchPoints

/-!
# The affine equation read along a positive ray

For trperiod, Lemma `lem:gen`, C2.13 of #2721, fix the evaluation of
the base. The vertical derivatives are taken in the analytic pencil,
with the same equation as on the marked affine chart.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open MvPolynomial
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open OAI.AlgebraicGeometry.ZilberPink.Transport (splice)

variable {d : ℕ}

private theorem differentiable_polynomial {T : Type} [NormedAddCommGroup T] [NormedSpace ℂ T]
    (c : T → Terms d → ℂ) (y : T) (z : ℂ × ℂ)
    (hc : ∀ i, AnalyticAt ℂ (fun t => c t i) y) :
    DifferentiableAt ℂ (fun t : T × ℂ × ℂ =>
      eval ![t.2.2, 1, t.2.1] (form (c t.1))) (y, z) :=
  (analytic_form (c := fun t : T × ℂ × ℂ => c t.1)
    (p := (y, z)) (x := fun t => t.2.1) (y := fun t => t.2.2)
    (fun i => (hc i).comp_of_eq analyticAt_fst rfl)
    (analyticAt_fst.comp analyticAt_snd) (analyticAt_snd.comp analyticAt_snd)).differentiableAt

set_option maxHeartbeats 400000 in
private theorem rim_coefficient {A : Type} [CommRing A] (σ : A →+* ℂ) (a b : Terms d → A)
    (y : ℂ × (Terms d → ℂ) × ℂ) (i : Terms d) :
    AnalyticAt ℂ (fun t => localForm (fun _ : ℂ => σ) a b t i) y := by
  have h (r : A) : AnalyticAt ℂ (fun _ : ℂ × (Terms d → ℂ) × ℂ => σ r) y :=
    analyticAt_const
  have w : AnalyticAt ℂ (fun t : ℂ × (Terms d → ℂ) × ℂ => t.2.2) y :=
    analyticAt_snd.comp analyticAt_snd
  have v : AnalyticAt ℂ (fun t : ℂ × (Terms d → ℂ) × ℂ => t.2.1 i) y :=
    ((ContinuousLinearMap.proj i : (Terms d → ℂ) →L[ℂ] ℂ).analyticAt _).comp
      (analyticAt_fst.comp analyticAt_snd)
  exact ((h (a i)).add (w.mul (h (b i)))).add ((w.pow 2).mul v)

set_option maxHeartbeats 400000 in
/-- With the base fixed, the equation is analytic at every point, including
the smooth fibres on which we read the rim. -/
theorem rim_differentiable {A : Type} [CommRing A] (σ : A →+* ℂ) (a b : Terms d → A)
    (y : ℂ × (Terms d → ℂ) × ℂ) (z : ℂ × ℂ) :
    DifferentiableAt ℂ (analyticPencil (fun _ : ℂ => σ) a b).equation (y, z) := by
  let e := fun _ : ℂ => σ
  have eq : (analyticPencil e a b).equation =
      fun t => eval ![t.2.2, 1, t.2.1] (form (localForm e a b t.1)) :=
    funext (fun t => localForm_chart (e := e) (a := a) (b := b) t)
  change DifferentiableAt ℂ (analyticPencil e a b).equation (y, z)
  rw [eq]
  exact differentiable_polynomial (localForm e a b) y z (rim_coefficient σ a b y)

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type}
    {H : AffineChart E} {coords : ι → H.A} {F : MvPolynomial (Option (Terms d)) H.A}

set_option maxHeartbeats 400000 in
/-- On the marked fibre above the ray, evaluation of the dehomogenized
equation is the equation of the analytic pencil at zero free coefficients. -/
theorem rim_equation (P : PlaneChart H coords F) (a b : Terms d → H.A)
    (σ : H.A →+* ℂ) (t : P.star.U.H.Mark) {w : ℂ}
    (hp : P.coords (P.star.U.H.loc t) = eval₂Hom σ (splice (0 : Terms d → ℂ) w))
    (z : ℂ × ℂ) :
    (analyticPencil (fun _ : ℂ => σ) a b).equation ((0, 0, w), z) =
      eval₂ (P.star.U.H.eval t) ![z.1, z.2] (affineEquation (P.star.loc.ψ ∘ pencil P a b)) := by
  let e := fun _ : ℂ => σ
  let c := P.star.loc.ψ ∘ pencil P a b
  have read : P.star.U.H.eval t ∘ c = localForm e a b (0, 0, w) :=
    localForm_star (e := e) (t := (0, 0, w)) P a b (P.star.U.H.loc t) hp
  calc
    _ = eval ![z.2, 1, z.1] (form (localForm e a b (0, 0, w))) :=
      localForm_chart (e := e) (a := a) (b := b) ((0, 0, w), z)
    _ = eval₂ (P.star.U.H.eval t) ![z.2, 1, z.1] (form c) := by
      rw [eval₂_eq_eval_map, map_form, read]
    _ = _ := (chart_eval c (P.star.U.H.eval t) ![z.1, z.2]).symm

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
