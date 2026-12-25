/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import TauCeti.NumberTheory.ClassFieldTheory.MuNRep

/-!
# `μₙ` as trivial coefficients, in every degree

Ported from `TauCeti/NumberTheory/ClassFieldTheory/MuNRep.lean` at TauCeti revision
`42c232351753f8efa24db70069ad189c0c6b22a0`: the coefficient isomorphism `μₙ ≅ ℤ/n` of a primitive
root and its transport in every degree, which the pinned version of that file lacks. Upstream
`muNRep` is built from `TauCeti.galRepOfModule`; here the dictionary `galRepOfModuleEquiv` of
upstream is the pinned `TauCeti.ClassFieldTheory.kummerCoeffEquivMuNRep`.

A primitive `n`th root of unity `ζ ∈ F` identifies `μₙ` with the trivial coefficients `ℤ/n`,
sending `ζ ^ i` to the class of `i` (`muNRepEquivTrivialFp`). This is an isomorphism of
coefficient objects `muNRepIsoTrivialFp`, whose image under `H^d(G_F, -)` is
`muNRepCohomologyEquivTrivialFp`.
-/

noncomputable section

namespace TauCeti.ClassFieldTheory

open CategoryTheory ContCohomology _root_.ContinuousCohomology

universe u

variable (n : ℕ) (F : Type u) [Field F] [NeZero n]

attribute [local instance] TopRep.distribMulAction continuousSMul_trivialFp

/-- **The coefficient identification `μₙ ≃ ℤ/n` of a primitive root**: a primitive `n`th root of
unity `ζ ∈ F` identifies `μₙ` with the trivial coefficients `ℤ/n`, sending `ζ ^ i` to the class
of `i` (`coe_kummerCoeffEquivMuNRep_symm_muNRepEquivTrivialFp_symm_natCast`). -/
def muNRepEquivTrivialFp {ζ : F} (hζ : IsPrimitiveRoot ζ n) :
    (muNRep n F).V ≃+ (trivialFp n (Field.absoluteGaloisGroup F)).V :=
  have hζu : IsPrimitiveRoot
      (Units.map (algebraMap F (SeparableClosure F)).toMonoidHom
        (Units.mk0 ζ (hζ.ne_zero (NeZero.ne n)))) n :=
    (IsPrimitiveRoot.coe_units_iff.mp hζ).map_of_injective
      (Units.map_injective (algebraMap F (SeparableClosure F)).injective)
  (kummerCoeffEquivMuNRep n F).symm.trans <|
    hζu.zmodEquivRootsOfUnity.symm.trans (trivialFpEquiv n _).symm.toAddEquiv

/-- The coefficient identification of a primitive root `ζ` sends `ζ ^ i` to the class of `i`:
read back in `μₙ(Fˢ)`, the class of `i` is the image of `ζ ^ i`. -/
theorem coe_kummerCoeffEquivMuNRep_symm_muNRepEquivTrivialFp_symm_natCast {ζ : F}
    (hζ : IsPrimitiveRoot ζ n) (i : ℕ) :
    ((((kummerCoeffEquivMuNRep n F).symm ((muNRepEquivTrivialFp n F hζ).symm
        ((trivialFpEquiv n _).symm (i : ZMod n)))).toMul : (SeparableClosure F)ˣ) :
        SeparableClosure F) = algebraMap F (SeparableClosure F) ζ ^ i := by
  simp [muNRepEquivTrivialFp]

variable {n F} in
/-- The additive coordinate on `μₙ` selected by the primitive root `ζ`, sending `ζ` to `1`. -/
def muNRepEquivZMod (ζ : F) (hζ : IsPrimitiveRoot ζ n) : (muNRep n F).V ≃+ ZMod n :=
  (muNRepEquivTrivialFp n F hζ).trans (trivialFpEquiv n _).toAddEquiv

variable {n F} in
/-- The chosen-root coordinate is the trivial-coefficient identification, read in `ZMod n`. -/
theorem muNRepEquivZMod_apply (ζ : F) (hζ : IsPrimitiveRoot ζ n) (x : (muNRep n F).V) :
    muNRepEquivZMod ζ hζ x = trivialFpEquiv n _ (muNRepEquivTrivialFp n F hζ x) :=
  (rfl)

variable {n F} in
/-- The inverse chosen-root coordinate is the inverse trivial-coefficient identification. -/
theorem muNRepEquivZMod_symm_apply (ζ : F) (hζ : IsPrimitiveRoot ζ n) (c : ZMod n) :
    (muNRepEquivZMod ζ hζ).symm c =
      (muNRepEquivTrivialFp n F hζ).symm ((trivialFpEquiv n _).symm c) :=
  (rfl)

/-- **The coefficient isomorphism `μₙ ≅ ℤ/n` of a primitive root** as coefficient objects: the
identification `muNRepEquivTrivialFp` packaged as an isomorphism of topological representations,
continuous because both sides are discrete and equivariant because `G_F` acts trivially on both
(`muNRep_ρ_apply_eq_self`). -/
def muNRepIsoTrivialFp {ζ : F} (hζ : IsPrimitiveRoot ζ n) :
    muNRep n F ≅ trivialFp n (Field.absoluteGaloisGroup F) where
  hom := ConcreteCategory.ofHom
    ⟨⟨(muNRepEquivTrivialFp n F hζ).toAddMonoidHom.toZModLinearMap n,
      continuous_of_discreteTopology⟩, fun g ↦ ContinuousLinearMap.ext fun x ↦ by
        simp [muNRep_ρ_apply_eq_self hζ, trivialFp_ρ_apply_apply]⟩
  inv := ConcreteCategory.ofHom
    ⟨⟨(muNRepEquivTrivialFp n F hζ).symm.toAddMonoidHom.toZModLinearMap n,
      continuous_of_discreteTopology⟩, fun g ↦ ContinuousLinearMap.ext fun x ↦ by
        simp [muNRep_ρ_apply_eq_self hζ, trivialFp_ρ_apply_apply]⟩
  hom_inv_id := by ext x; exact (muNRepEquivTrivialFp n F hζ).symm_apply_apply x
  inv_hom_id := by ext x; exact (muNRepEquivTrivialFp n F hζ).apply_symm_apply x

/-- The coefficient isomorphism of a primitive root acts on elements as the coefficient
identification `muNRepEquivTrivialFp`. -/
@[simp]
theorem muNRepIsoTrivialFp_hom_apply {ζ : F} (hζ : IsPrimitiveRoot ζ n) (x : (muNRep n F).V) :
    (muNRepIsoTrivialFp n F hζ).hom x = muNRepEquivTrivialFp n F hζ x :=
  (rfl)

/-- **The coefficient transport from `μₙ` to trivial `ℤ/n` coefficients in every degree**: the
image of the coefficient isomorphism `muNRepIsoTrivialFp` of the chosen primitive root under
`H^d(G_F, -)`. The chosen root is identified with `1 : ZMod n`. -/
def muNRepCohomologyEquivTrivialFp {ζ : F} (hζ : IsPrimitiveRoot ζ n) (d : ℕ) :
    continuousCohomology d (muNRep n F) ≃ₗ[ZMod n] cohomFp n (Field.absoluteGaloisGroup F) d :=
  ((ContinuousCohomology.continuousCohomologyFunctor (ZMod n) _ d).mapIso
    (muNRepIsoTrivialFp n F hζ)).toContinuousLinearEquiv.toLinearEquiv

/-- The coefficient transport is the coefficient map of the coefficient isomorphism
`muNRepIsoTrivialFp`, its image under `continuousCohomologyFunctor`. -/
theorem muNRepCohomologyEquivTrivialFp_apply {ζ : F} (hζ : IsPrimitiveRoot ζ n) (d : ℕ)
    (x : continuousCohomology d (muNRep n F)) :
    muNRepCohomologyEquivTrivialFp n F hζ d x =
      (ContinuousCohomology.continuousCohomologyFunctor _ _ d).map
        (muNRepIsoTrivialFp n F hζ).hom x :=
  (rfl)

end TauCeti.ClassFieldTheory
