import SectionConjecture.LogBound.PlaneAnchor.FaceLocation

/-!
# The location map on a chosen punctured window

For C2.12–16 of trperiod, Lemma `lem:gen`, the disc and the exterior
product have already been chosen. Use exactly their parameter set for
the projective slices and the marked turns.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneChart

open MvPolynomial
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open OAI.AlgebraicGeometry.ZilberPink.Transport (splice)

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι τ : Type}
    {H : AffineChart E} {z : ι → H.A} {F : MvPolynomial (Option τ) H.A}
    {B : Type} [TopologicalSpace B] (P : PlaneChart H z F) (e : B → H.H.Pt)
    {U : Set (B × (τ → ℂ) × ℂ)}

/-- Lift over the entire window, without shrinking it again. The same
coordinate test recovers every marked representative. -/
theorem locations (he : Continuous fun t : U => e t.val.1)
    (ok : ∀ t : U, eval₂ (e t.val.1).toRingHom (splice t.val.2.1 t.val.2.2) F ≠ 0) :
    ∃ v : C({t // t ∈ U ∧ t.2.2 ≠ 0}, P.star.U.H.Pt), ∀ t,
      P.coords (v t) = eval₂Hom (e t.val.1).toRingHom (splice t.val.2.1 t.val.2.2) := by
  let V := {t // t ∈ U ∧ t.2.2 ≠ 0}
  let g (t : V) := eval₂Hom (e t.val.1).toRingHom (splice t.val.2.1 t.val.2.2)
  have lift (t : V) : ∃ y, P.coords y = g t := by
    refine FaceLocation.exists_coords P (g t) (fun r => ?_) (ok ⟨t.val, t.property.1⟩) ?_
    · exact (eval₂Hom_C _ _ _).trans ((e t.val.1).commutes' r)
    · exact (eval₂Hom_X' _ _ _).trans_ne t.property.2
  choose v hv using lift
  refine ⟨⟨v, P.coords_continuous v (fun f => ?_)⟩, hv⟩
  simp only [hv]
  refine FaceLocation.continuous_eval (S := H) (b := fun t : V => e t.val.1)
    (v := fun t : V => splice t.val.2.1 t.val.2.2)
    (he.comp (continuous_subtype_val.subtype_mk (fun t : V => t.property.1))) (fun i => ?_) f
  cases i with
  | none => exact continuous_subtype_val.snd.snd
  | some j => exact (continuous_apply j).comp continuous_subtype_val.snd.fst

end SectionConjecture.LogBound.PlaneAnchor.PlaneChart
