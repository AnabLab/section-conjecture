import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Multiplying the smooth parameter by a free unit

On the product with the multiplicative group, use the parameter
`t * δ`. Given a square-zero thickening lift δ first, then lift
the old chart with parameter divided by this unit.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.CurveAnchor

open Polynomial

variable {A B : Type} [CommRing A] [CommRing B]

private lemma rat_ext {f g : ℚ[X] →+* B} (h : f X = g X) : f = g :=
  Polynomial.ringHom_ext (fun r => RingHom.congr_fun (RingHom.ext_rat (f.comp C) (g.comp C)) r) h

variable [Algebra ℚ A] {t : A}

private lemma lift_at (hs : (eval₂RingHom (algebraMap ℚ A) t).Smooth)
    (u : ℚ →+* B) (I : Ideal B) (hI : I ^ 2 = ⊥)
    (f : A →+* B ⧸ I) (x : B) (hx : f t = Ideal.Quotient.mk I x) :
    ∃ g : A →+* B, g t = x ∧ (Ideal.Quotient.mk I).comp g = f := by
  let h := eval₂RingHom (algebraMap ℚ A) t
  let k := eval₂RingHom u x
  let := h.toAlgebra
  let := k.toAlgebra
  have : Algebra.Smooth ℚ[X] A := hs
  have comm : f.comp h = (Ideal.Quotient.mk I).comp k := by
    apply rat_ext
    simp [h, k, hx]
  let F : A →ₐ[ℚ[X]] B ⧸ I := { f with commutes' := RingHom.congr_fun comm }
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.comp_surjective ℚ[X] A I hI F
  refine ⟨g.toRingHom, ?_, congrArg AlgHom.toRingHom hg⟩
  have a : g (h X) = k X := g.commutes X
  simpa [k, h] using a

/-- An algebra obtained by adjoining one invertible variable.
The mapping property lets us apply the smoothness argument to
arbitrary choices of affine chart and principal open. -/
structure FreeUnit (i : A →+* B) (δ : B) : Prop where
  unit : IsUnit δ
  finite : i.FiniteType
  lift {R : Type} [CommRing R] (g : A →+* R) (x : R) (hx : IsUnit x) :
    ∃ f : B →+* R, f.comp i = g ∧ f δ = x
  ext {R : Type} [CommRing R] (f g : B →+* R) :
    f.comp i = g.comp i → f δ = g δ → f = g

namespace FreeUnit

variable {i : A →+* B} {δ : B} (h : FreeUnit i δ)
include h

/-- The product coordinate is again smooth. -/
theorem smooth [Algebra ℚ B] (hs : (eval₂RingHom (algebraMap ℚ A) t).Smooth) :
    (eval₂RingHom (algebraMap ℚ B) (i t * δ)).Smooth := by
  let d := eval₂RingHom (algebraMap ℚ B) (i t * δ)
  let := d.toAlgebra
  change Algebra.Smooth ℚ[X] B
  constructor
  · refine Algebra.FormallySmooth.iff_comp_surjective.mpr ?_
    intro R _ _ I hI f
    let p := Ideal.Quotient.mk I
    let v := algebraMap ℚ[X] R
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (f δ)
    have hu : IsUnit b := (IsNilpotent.isUnit_quotient_mk_iff (I := I) ⟨2,hI⟩).mp
      (hb.symm ▸ h.unit.map f)
    have ht : f (i t) * f δ = p (v X) := by
      have he : f (d X) = p (v X) := f.commutes X
      simpa [d] using he
    obtain ⟨g, gt, hg⟩ := lift_at hs (v.comp C) I hI (f.toRingHom.comp i)
      (v X * ↑hu.unit⁻¹) (by
        change f (i t) = p _
        rw [map_mul, ← ht, ← hb, mul_assoc]
        rw [show p = Ideal.Quotient.mk I from rfl, ← map_mul, hu.mul_val_inv, map_one, mul_one])
    obtain ⟨F, hi, he⟩ := h.lift g b hu
    have hv : F.comp d = v := by
      apply rat_ext
      rw [RingHom.comp_apply, show d X = i t * δ by simp [d], map_mul, he,
        show F (i t) = g t from RingHom.congr_fun hi _, gt, mul_assoc, hu.val_inv_mul, mul_one]
    refine ⟨{F with commutes' := RingHom.congr_fun hv}, ?_⟩
    apply AlgHom.ext
    suffices p.comp F = f.toRingHom from RingHom.congr_fun this
    apply h.ext
    · rw [RingHom.comp_assoc, hi, hg]
    rw [RingHom.comp_apply, he]
    exact hb
  · apply Algebra.FinitePresentation.of_finiteType.mp
    apply RingHom.finiteType_algebraMap.mp
    apply RingHom.FiniteType.of_comp_finiteType (f := C)
    have f : (eval₂RingHom (algebraMap ℚ A) t).FiniteType := by
      let := (eval₂RingHom (algebraMap ℚ A) t).toAlgebra
      have : Algebra.Smooth ℚ[X] A := hs
      exact RingHom.finiteType_algebraMap.mpr (by infer_instance : Algebra.FiniteType ℚ[X] A)
    rw [RingHom.ext_rat ((algebraMap ℚ[X] B).comp C) ((i.comp (eval₂RingHom (algebraMap ℚ A) t)).comp C)]
    exact (h.finite.comp f).comp (RingHom.finiteType_algebraMap.mpr (by infer_instance : Algebra.FiniteType ℚ ℚ[X]))

omit h [Algebra ℚ A] in
/-- The principal open where the new variable is invertible has
the required mapping property. -/
theorem away (f : A[X] →+* B) (hf : letI := f.toAlgebra; IsLocalization.Away (X : A[X]) B) :
    FreeUnit (f.comp C) (f X) := by
  let := f.toAlgebra
  have : IsLocalization.Away (X : A[X]) B := hf
  refine ⟨IsLocalization.Away.algebraMap_isUnit (X : A[X]), ?_, ?_, ?_⟩
  · have hf' : f.Smooth := Algebra.Smooth.of_isLocalization_Away (X : A[X])
    exact (RingHom.FiniteType.of_finitePresentation hf'.finitePresentation).comp
      (RingHom.finiteType_algebraMap.mpr (by infer_instance : Algebra.FiniteType A A[X]))
  · intro R _ g x hx
    have ux : IsUnit (eval₂RingHom g x X) := by simpa using hx
    let F : B →+* R := IsLocalization.Away.lift X ux
    have hF : F.comp f = eval₂RingHom g x := IsLocalization.Away.lift_comp X ux
    refine ⟨F, ?_, ?_⟩
    · rw [← RingHom.comp_assoc, hF]
      ext a
      simp
    rw [← RingHom.comp_apply, hF]
    simp
  intro R _ g k e x
  exact IsLocalization.ringHom_ext (Submonoid.powers (X : A[X]))
    (Polynomial.ringHom_ext (fun a => RingHom.congr_fun e a) x)

end FreeUnit
end SectionConjecture.LogBound.CurveAnchor
