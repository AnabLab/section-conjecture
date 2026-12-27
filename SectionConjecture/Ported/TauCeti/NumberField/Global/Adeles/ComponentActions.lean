/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.GaloisAction

/-!
# Galois actions on the components of an adèle

Ported from the TauCetiProject/TauCeti repository at
`e4721ea70b3301070d39323ed3a4791b423c9e3b`, file
`TauCeti/NumberTheory/NumberField/Global/Adeles/GaloisAction.lean`.
Only the infinite and finite component actions and their evaluation formulas are included.
-/

public section

open NumberField IsDedekindDomain

namespace TauCeti.GlobalNumberFields

variable (K L : Type*) [Field K] [Field L]

section InfiniteGalois

variable [Algebra K L]

/-- The action of the field automorphism group on infinite adeles, by ring automorphisms. It is
the infinite component of `adeleGaloisAction` (`adeleGaloisAction_fst`). -/
noncomputable def infiniteAdeleGaloisAction :
    (L ≃ₐ[K] L) →* (InfiniteAdeleRing L ≃+* InfiniteAdeleRing L) where
  toFun σ := infiniteAdeleEquiv L L σ.toRingEquiv
  map_one' := infiniteAdeleEquiv_refl L
  map_mul' σ τ := by
    ext a : 1
    exact (RingEquiv.congr_fun
      (infiniteAdeleEquiv_trans L L L τ.toRingEquiv σ.toRingEquiv) a).symm

/-- Evaluation of the Galois action on infinite adeles uses transport along the underlying field
automorphism. -/
theorem infiniteAdeleGaloisAction_apply (σ : L ≃ₐ[K] L) (a : InfiniteAdeleRing L) :
    infiniteAdeleGaloisAction K L σ a = infiniteAdeleEquiv L L σ.toRingEquiv a :=
  (rfl)

/-- The Galois action on infinite adeles extends the action on the diagonally embedded number
field. -/
@[simp]
theorem infiniteAdeleGaloisAction_algebraMap (σ : L ≃ₐ[K] L) (x : L) :
    infiniteAdeleGaloisAction K L σ (algebraMap L _ x) = algebraMap L _ (σ x) :=
  infiniteAdeleEquiv_algebraMap L L σ.toRingEquiv x

end InfiniteGalois

variable [NumberField K] [NumberField L]

section Galois

variable [Algebra K L]

omit [NumberField K] in
/-- The action of the field automorphism group on finite adeles, by ring automorphisms. It is
the finite component of `adeleGaloisAction` (`adeleGaloisAction_snd`). -/
noncomputable def finiteAdeleGaloisAction :
    (L ≃ₐ[K] L) →* (FiniteAdeleRing (𝓞 L) L ≃+* FiniteAdeleRing (𝓞 L) L) where
  toFun σ := finiteAdeleEquiv L L σ.toRingEquiv
  map_one' := finiteAdeleEquiv_refl L
  map_mul' σ τ := by
    ext a : 1
    exact (RingEquiv.congr_fun
      (finiteAdeleEquiv_trans L L L τ.toRingEquiv σ.toRingEquiv) a).symm

omit [NumberField K] in
/-- Evaluation of the Galois action on finite adeles uses transport along the underlying field
automorphism. -/
theorem finiteAdeleGaloisAction_apply (σ : L ≃ₐ[K] L) (a : FiniteAdeleRing (𝓞 L) L) :
    finiteAdeleGaloisAction K L σ a = finiteAdeleEquiv L L σ.toRingEquiv a :=
  (rfl)

omit [NumberField K] in
/-- The Galois action on finite adeles extends the action on the diagonally embedded number
field. -/
@[simp]
theorem finiteAdeleGaloisAction_algebraMap (σ : L ≃ₐ[K] L) (x : L) :
    finiteAdeleGaloisAction K L σ (algebraMap L _ x) = algebraMap L _ (σ x) :=
  finiteAdeleEquiv_algebraMap L L σ.toRingEquiv x

omit [NumberField K] in
/-- The finite component of the Galois action on full adeles is the Galois action on finite
adeles. -/
@[simp]
theorem adeleGaloisAction_snd (σ : L ≃ₐ[K] L) (a : AdeleRing (𝓞 L) L) :
    (adeleGaloisAction K L σ a).2 = finiteAdeleGaloisAction K L σ a.2 :=
  by rw [adeleGaloisAction_apply, adeleEquiv_snd, finiteAdeleGaloisAction_apply]

omit [NumberField K] in
/-- The infinite component of the Galois action on full adeles is the Galois action on infinite
adeles. -/
@[simp]
theorem adeleGaloisAction_fst (σ : L ≃ₐ[K] L) (a : AdeleRing (𝓞 L) L) :
    (adeleGaloisAction K L σ a).1 = infiniteAdeleGaloisAction K L σ a.1 :=
  by rw [adeleGaloisAction_apply, adeleEquiv_fst, infiniteAdeleGaloisAction_apply]

end Galois

end TauCeti.GlobalNumberFields
