/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic

/-!
# Idèles from their local coordinates

Ported from the TauCetiProject/TauCeti repository at
`e4721ea70b3301070d39323ed3a4791b423c9e3b`, file
`TauCeti/NumberTheory/NumberField/Global/Ideles/Basic.lean`.
Includes assembly, its two coordinate formulas and coordinate extensionality.
The latter is called `ext_coords` here because the pin defines a different `ext` theorem.
-/

public noncomputable section

open IsDedekindDomain NumberField NumberField.InfinitePlace

variable {K : Type*} [Field K]
variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]

/-- **Ideles are determined by their coordinates**: two ideles with the same coordinate at every
infinite and finite place are equal. -/
theorem NumberField.IdeleGroup.ext_coords {x y : IdeleGroup R K}
    (hinf : ∀ w : InfinitePlace K, w.ideleInfiniteCoord x = w.ideleInfiniteCoord y)
    (hfin : ∀ v : HeightOneSpectrum R, v.ideleFiniteCoord x = v.ideleFiniteCoord y) : x = y := by
  refine Units.ext (Prod.ext (funext fun w ↦ ?_) (FiniteAdeleRing.ext K fun v ↦ ?_))
  · have h := congrArg Units.val (hinf w)
    rwa [InfinitePlace.coe_ideleInfiniteCoord, InfinitePlace.coe_ideleInfiniteCoord] at h
  · have h := congrArg Units.val (hfin v)
    rwa [HeightOneSpectrum.coe_ideleFiniteCoord, HeightOneSpectrum.coe_ideleFiniteCoord] at h

namespace TauCeti.GlobalNumberFields

/-- Assemble an idele from local units that are integral units at almost every finite place. -/
def ideleOfUnits (zi : ∀ w : InfinitePlace K, w.Completionˣ)
    (z : ∀ v : HeightOneSpectrum R, (v.adicCompletion K)ˣ)
    (hz : ∀ᶠ v in Filter.cofinite, z v ∈ (v.adicCompletionIntegers K).units) :
    IdeleGroup R K :=
  MulEquiv.prodUnits.symm (MulEquiv.piUnits.symm zi, RestrictedProduct.mkUnit z hz)

/-- The finite coordinates of the idele assembled from local units are the prescribed units. -/
@[simp]
theorem ideleFiniteCoord_ideleOfUnits (zi : ∀ w : InfinitePlace K, w.Completionˣ)
    (z : ∀ v : HeightOneSpectrum R, (v.adicCompletion K)ˣ)
    (hz : ∀ᶠ v in Filter.cofinite, z v ∈ (v.adicCompletionIntegers K).units)
    (v : HeightOneSpectrum R) : v.ideleFiniteCoord (ideleOfUnits zi z hz) = z v := by
  apply Units.ext
  rw [HeightOneSpectrum.coe_ideleFiniteCoord]
  rfl

/-- The infinite coordinates of the idele assembled from local units are the prescribed units. -/
@[simp]
theorem ideleInfiniteCoord_ideleOfUnits (zi : ∀ w : InfinitePlace K, w.Completionˣ)
    (z : ∀ v : HeightOneSpectrum R, (v.adicCompletion K)ˣ)
    (hz : ∀ᶠ v in Filter.cofinite, z v ∈ (v.adicCompletionIntegers K).units)
    (w : InfinitePlace K) : w.ideleInfiniteCoord (ideleOfUnits zi z hz) = zi w := by
  apply Units.ext
  rw [InfinitePlace.coe_ideleInfiniteCoord]
  rfl

end TauCeti.GlobalNumberFields
