import SectionConjecture.LogBound.PlaneAnchor.PlaneChart
import Mathlib.RingTheory.Etale.Field

/-!
# Étale coordinates on a cover with enlarged constants

The map on polynomial rings induced by the inclusion of constant fields
is étale by base change. Cancelling it from the coordinate map gives the
same coordinates over the new constant field.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi MvPolynomial

private lemma etale_right {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    {u : R →+* S} {v : S →+* T} (hu : u.Etale) (h : (v.comp u).Etale) : v.Etale := by
  let := v.toAlgebra
  have hf : u.FiniteType := RingHom.FiniteType.of_finitePresentation hu.toAlgebra.finitePresentation
  exact ⟨RingHom.FormallyEtale.of_comp hu.formallyUnramified h.toAlgebra.formallyEtale,
    RingHom.FinitePresentation.of_comp_finiteType u h.toAlgebra.finitePresentation hf⟩

attribute [local instance] algebraMvPolynomial in
/-- Pull back étale coordinates along an étale pass, allowing the constant field to grow. -/
theorem charted_pass {ι : Type} {J H : Hall} {z : ι → J.A}
    (f : Pass H J) (hf : f.ψ.Etale) (hz : Charted J.E z) :
    Charted H.E (f.ψ ∘ z) := by
  let : Algebra J.E H.E := (IntermediateField.inclusion f.le).toRingHom.toAlgebra
  have : FiniteDimensional J.E H.E := .of_restrictScalars_finite ℚ _ _
  have he : (algebraMap J.E H.E).Etale := RingHom.etale_algebraMap.mpr
    ⟨Algebra.FormallyEtale.of_isSeparable _ _, Algebra.FinitePresentation.of_finiteType.mp
      inferInstance⟩
  have he' := RingHom.Etale.isStableUnderBaseChange J.E H.E (MvPolynomial ι J.E)
    (MvPolynomial ι H.E) he
  unfold Charted
  apply etale_right he'
  have eq : (aeval (R := H.E) (f.ψ ∘ z)).toRingHom.comp
      (algebraMap (MvPolynomial ι J.E) (MvPolynomial ι H.E)) =
      f.ψ.comp (aeval (R := J.E) z).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · change aeval (R := H.E) (f.ψ ∘ z) (map (algebraMap J.E H.E) (C a)) =
        f.ψ (aeval (R := J.E) z (C a))
      rw [map_C, algHom_C, algHom_C]
      exact (f.comm a).symm
    · change aeval (R := H.E) (f.ψ ∘ z) (map (algebraMap J.E H.E) (X i)) =
        f.ψ (aeval (R := J.E) z (X i))
      rw [map_X, aeval_X, aeval_X]
      rfl
  rw [eq]
  exact RingHom.Etale.stableUnderComposition _ _ hz hf

open OAI.AlgebraicGeometry.ZilberPink.Transport

/-- View a marked affine base as a chart over its own field of constants. -/
abbrev asAffine (H : Hall) : AffineChart H.E where
  A := H.A
  geometric := H.geometric
  a := H.a

/-- The localization polynomial remains a unit on the entire face after base change. -/
theorem unit_face_map {A B τ : Type} [CommRing A] [CommRing B]
    (φ : A →+* B) (F : MvPolynomial (Option τ) A)
    (hF : IsUnit (aeval (R := A) (splice (X (σ := τ) (R := A)) 0) F)) :
    IsUnit (aeval (R := B) (splice (X (σ := τ) (R := B)) 0) (MvPolynomial.map φ F)) := by
  have e : (aeval (R := B) (splice (X (σ := τ) (R := B)) 0)).toRingHom.comp
      (MvPolynomial.map φ) = (MvPolynomial.map φ).comp
        (aeval (R := A) (splice (X (σ := τ) (R := A)) 0)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · simp
    · cases i <;> simp [splice]
  have he := RingHom.congr_fun e F
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at he
  rw [he]
  exact hF.map _

/-- Reconstruct the plane chart over an étale cover with the original free variables,
time, and localization polynomial pulled back coefficient by coefficient. -/
theorem exists_rechart {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} {H : Hall} (S : AffineChart E) (z : ι → S.A) [Finite ι] [Finite τ]
    (F : MvPolynomial (Option τ) S.A)
    (hF : IsUnit (aeval (R := S.A) (splice (X (σ := τ) (R := S.A)) 0) F))
    (f : Pass H S.H) (hf : f.ψ.Etale) (hz : Charted E z) :
    Nonempty (PlaneChart (asAffine H) (f.ψ ∘ z) (MvPolynomial.map f.ψ F)) :=
  exists_planeChart _ _ _ (charted_pass f hf hz) (unit_face_map f.ψ F hF)

end SectionConjecture.LogBound.PlaneAnchor
