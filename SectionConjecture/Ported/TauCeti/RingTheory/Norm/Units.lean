/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pi.Units
public import TauCeti.RingTheory.Norm.Units
public import TauCeti.RingTheory.NormTrace.Pi
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Norm equations in products of algebras

Ported from the TauCetiProject/TauCeti repository at
`e4721ea70b3301070d39323ed3a4791b423c9e3b`, file
`TauCeti/RingTheory/Norm/Units.lean`.
Includes the powers by the rank and the product formula on units from
`TauCeti/RingTheory/NormTrace/Pi.lean` at the same commit.
-/

public noncomputable section

namespace TauCeti

variable (R : Type*) [CommRing R] {S : Type*} [Ring S] [Algebra R S]

/-- **The norm of a scalar.** In a free `R`-algebra `S`, the norm of a unit `a` of `R`, viewed in
`S`, is `a ^ finrank R S`. -/
@[simp]
theorem Algebra.normUnits_unitsMap_algebraMap [Module.Free R S] (a : Rˣ) :
    Algebra.normUnits R (Units.map (algebraMap R S : R →* S) a) = a ^ Module.finrank R S :=
  Units.ext <| by simp

/-- **Powers by the rank are norms.** In a free `R`-algebra `S` the norm of `a ∈ R` is
`a ^ finrank R S`, so that power of a unit of `R` is the norm of a unit of `S`. -/
theorem Algebra.pow_finrank_mem_range_normUnits [Module.Free R S] (a : Rˣ) :
    a ^ Module.finrank R S ∈ (Algebra.normUnits R : Sˣ →* Rˣ).range :=
  ⟨Units.map (algebraMap R S : R →* S) a, Algebra.normUnits_unitsMap_algebraMap R a⟩

section

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

variable {K} in
/-- **Powers to the degree are norms.** The norm of `a ∈ K` from `L` is `a ^ [L : K]`, so
`a ^ [L : K]` lies in the norm group `N_{L/K}(Lˣ)`. -/
theorem pow_finrank_mem_normGroup [Module.Finite K L] (a : Kˣ) :
    a ^ Module.finrank K L ∈ normGroup K L :=
  mem_normGroup_iff.2 ⟨Units.map (algebraMap K L).toMonoidHom a, by simp [Algebra.norm_algebraMap]⟩

end

variable {K : Type*} [CommRing K]
variable {ι : Type*} [Finite ι] {S : Type*} [Ring S] [Algebra K S]
  {T : ι → Type*} [∀ i, Ring (T i)] [∀ i, Algebra K (T i)]
  [∀ i, Module.Free K (T i)] [∀ i, Module.Finite K (T i)]

/-- Transporting a norm on units to a finite product gives the product of the component norms. -/
theorem Algebra.normUnits_eq_finprod_of_algEquiv (e : S ≃ₐ[K] ∀ i, T i) (u : Sˣ) :
    Algebra.normUnits K u =
      ∏ᶠ i, Algebra.normUnits K (MulEquiv.piUnits (Units.map e.toMonoidHom u) i) := by
  let := Fintype.ofFinite ι
  apply Units.ext
  rw [Algebra.coe_normUnits, ← Algebra.norm_eq_of_algEquiv e,
    Algebra.norm_pi, finprod_eq_prod_of_fintype]
  simp

/-- A unit lies in the norm range of an algebra equivalent to a finite product exactly when it
is a product of norms of units of the factors. -/
theorem Algebra.mem_range_normUnits_iff_of_algEquiv (e : S ≃ₐ[K] ∀ i, T i) (a : Kˣ) :
    a ∈ (Algebra.normUnits K (S := S)).range ↔
      ∃ u : ∀ i, (T i)ˣ, (∏ᶠ i, Algebra.normUnits K (u i)) = a := by
  let eu := (Units.mapEquiv e.toMulEquiv).trans MulEquiv.piUnits
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨eu u, (Algebra.normUnits_eq_finprod_of_algEquiv e u).symm⟩
  · rintro ⟨u, hu⟩
    refine ⟨eu.symm u, ?_⟩
    rw [Algebra.normUnits_eq_finprod_of_algEquiv e]
    exact (congrArg (fun z ↦ ∏ᶠ i, Algebra.normUnits K (z i))
      (eu.apply_symm_apply u)).trans hu

end TauCeti
