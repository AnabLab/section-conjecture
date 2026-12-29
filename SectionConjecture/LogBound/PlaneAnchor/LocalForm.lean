import SectionConjecture.LogBound.PlaneAnchor.AnalyticPencil
import SectionConjecture.LogBound.PlaneAnchor.PencilModels
import SectionConjecture.LogBound.PlaneAnchor.FaceLocation

/-!
# Local coefficients on the two charts of the smoothing

Read the full projective equation on the ambient chart and the star.
The ambient formula also applies at the zero endpoint of a radial probe.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open MvPolynomial Node
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open OAI.AlgebraicGeometry.ZilberPink.Transport (splice)

section

variable {S R : Type} [NormedAddCommGroup S] [NormedSpace ℂ S] [CommRing R] {d : ℕ}
    {e : S → R →+* ℂ} {a b : Terms d → R} {p : S} {g : Terms d → ℂ}

/-- Coefficients in the projective model before passage to either affine chart. -/
def localForm (e : S → R →+* ℂ) (a b : Terms d → R)
    (t : S × (Terms d → ℂ) × ℂ) (i : Terms d) : ℂ :=
  e t.1 (a i) + t.2.2 * e t.1 (b i) + t.2.2 ^ 2 * t.2.1 i

omit [NormedAddCommGroup S] [NormedSpace ℂ S] in
theorem localForm_face : localForm e a b (p, g, 0) = e p ∘ a := by
  ext i
  simp [localForm]

omit [NormedAddCommGroup S] [NormedSpace ℂ S] in
theorem localForm_chart (t : (S × (Terms d → ℂ) × ℂ) × ℂ × ℂ) :
    (analyticPencil e a b).equation t = eval (![t.2.2, 1, t.2.1]) (form (localForm e a b t.1)) := by
  simp only [Pencil.equation, analyticPencil, form, map_sum,
    eval_monomial, localForm, Function.comp_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem localForm_analytic (he : ∀ r, AnalyticAt ℂ (fun t => e t r) p) (i : Terms d) :
    AnalyticAt ℂ (fun t => localForm e a b t i) (p,g,0) := by
  let y := (p,g,(0 : ℂ))
  have h (r) : AnalyticAt ℂ (fun t : S × (Terms d → ℂ) × ℂ => e t.1 r) y :=
    (he r).comp_of_eq analyticAt_fst rfl
  have w : AnalyticAt ℂ (fun t : S × (Terms d → ℂ) × ℂ => t.2.2) y :=
    analyticAt_snd.comp analyticAt_snd
  have v : AnalyticAt ℂ (fun t : S × (Terms d → ℂ) × ℂ => t.2.1 i) y :=
    ((ContinuousLinearMap.proj i : (Terms d → ℂ) →L[ℂ] ℂ).analyticAt _).comp
      (analyticAt_fst.comp analyticAt_snd)
  exact ((h _).add (w.mul (h _))).add ((w.pow 2).mul v)

end

variable {d : ℕ} {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type}
    {H : AffineChart E} {z : ι → H.A} {F : MvPolynomial (Option (Terms d)) H.A}
    {B : Type} {e : B → H.A →+* ℂ} {t : B × (Terms d → ℂ) × ℂ}
    (P : PlaneChart H z F) (a b : Terms d → H.A)

/-- Evaluation on a radial segment, including the central fibre. -/
theorem localForm_ambient (v : P.Y.A →+* ℂ)
    (hv : v.comp P.p.toRingHom = eval₂Hom (e t.1) (splice t.2.1 t.2.2)) :
    v ∘ pencil P a b = localForm e a b t := by
  funext i
  change v.comp P.p.toRingHom (C (a i) + X none * C (b i) + X none ^ 2 * X (some i)) = _
  rw [hv]
  simp only [map_add, map_mul, map_pow, eval₂Hom_C, eval₂Hom_X']
  rfl

/-- The punctured chart uses exactly the same coefficient vector. -/
theorem localForm_star (v : P.star.U.H.Pt)
    (hv : P.coords v = eval₂Hom (e t.1) (splice t.2.1 t.2.2)) :
    v.toRingHom ∘ P.star.loc.ψ ∘ pencil P a b = localForm e a b t :=
  localForm_ambient P a b (v.toRingHom.comp P.star.loc.ψ) hv

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
