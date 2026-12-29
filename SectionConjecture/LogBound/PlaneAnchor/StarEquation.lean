import SectionConjecture.LogBound.PlaneAnchor.LocalForm
import SectionConjecture.LogBound.PlaneAnchor.PlanePatchPoints

/-!
# The analytic pencil and the polynomial on a marked sheet

In trperiod, Lemma `lem:gen`, C2.12–15, all partial derivatives are taken
in the chart with representatives `![y, 1, x]`.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open MvPolynomial
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open OAI.AlgebraicGeometry.ZilberPink.Transport (splice)

variable {d : ℕ} {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type}
    {H : AffineChart E} {z : ι → H.A} {F : MvPolynomial (Option (Terms d)) H.A}
    {B : Type} (e : B → H.A →+* ℂ)
    (P : PlaneChart H z F) (a b : Terms d → H.A)

/-- The fibre equation agrees at every affine point, including points
away from the zero set where one computes its derivatives. -/
theorem star_equation (t : B × (Terms d → ℂ) × ℂ) (v : P.star.U.H.Pt)
    (hv : P.coords v = eval₂Hom (e t.1) (splice t.2.1 t.2.2)) (w : ℂ × ℂ) :
    (analyticPencil e a b).equation (t, w) =
      eval₂ v.toRingHom ![w.1, w.2] (affineEquation (P.star.loc.ψ ∘ pencil P a b)) := by
  refine Eq.trans ?_ (chart_eval _ v.toRingHom ![w.1, w.2]).symm
  change (analyticPencil e a b).equation (t, w) =
    eval₂ v.toRingHom ![w.2, 1, w.1] (form (P.star.loc.ψ ∘ pencil P a b))
  rw [eval₂_eq_eval_map, map_form, localForm_star P a b v hv]
  exact localForm_chart _

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
