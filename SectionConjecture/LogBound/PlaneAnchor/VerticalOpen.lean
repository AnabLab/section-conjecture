import SectionConjecture.LogBound.PlaneAnchor.VerticalProduct
import SectionConjecture.LogBound.PlaneAnchor.VerticalLoops

/-!
# The vertical fibre is a Zariski-open subset of forms and times

Prefix piece III (part of #2920). `vertical_product` identifies a vertical fibre of the plane
chart with the principal open `{y | Q(verticalCoordinates A y) ≠ 0}` of
`A.H.Pt × (line E).H.Pt`. The coordinates are regular functions on that product, so this
set is Zariski open (`VerticalLoops.zo_eval`). This is the form `vert` in which
`FermatFibreSpan.fermat_fibre_span` takes the vertical chart, and which
`VerticalLoops.exists_loop_of_zo` uses to lift loops.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.VerticalOpen

open MvPolynomial
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Transport Coefficients.LegendreFamily

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {τ : Type} [Finite τ]
  (A : Plain E τ)

attribute [local instance] VerticalLoops.varPt

/-- Each vertical coordinate is a regular function on forms and times. -/
theorem morph_verticalCoordinates (i : Option τ) :
    AG.Morph fun y : A.H.Pt × (line E).H.Pt => verticalCoordinates A y i := by
  cases i with
  | none => exact (VerticalLoops.morph_coord (line E) ()).comp AG.morph_snd
  | some i => exact (VerticalLoops.morph_coord A i).comp AG.morph_fst

/-- **The vertical chart in the form used for loops.** A space homeomorphic to the principal
open of a polynomial in the vertical coordinates is homeomorphic to a Zariski-open subset of
`A.H.Pt × (line E).H.Pt`, by the same map. -/
theorem exists_zo_of_principal {W : Type} [TopologicalSpace W] (Q : MvPolynomial (Option τ) ℂ)
    (e : W ≃ₜ {y : A.H.Pt × (line E).H.Pt // eval (verticalCoordinates A y) Q ≠ 0}) :
    ∃ (U : Set (A.H.Pt × (line E).H.Pt)) (_ : AG.ZO U) (e' : W ≃ₜ U),
      ∀ x, (e' x).val = (e x).val :=
  ⟨_, VerticalLoops.zo_eval (verticalCoordinates A) (morph_verticalCoordinates A) Q, e,
    fun _ => rfl⟩

end SectionConjecture.LogBound.PlaneAnchor.VerticalOpen
