/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat
public import Mathlib.Algebra.Homology.ConcreteCategory

/-!
# Cycles and homology of homological complexes of modules

Ported from the TauCetiProject/TauCeti repository at
`e4721ea70b3301070d39323ed3a4791b423c9e3b`, file
`TauCeti/Algebra/Homology/ModuleCat/Basic.lean`.
The pinned `TauCeti.Algebra.Homology.ModuleCat` supplies the cycle constructor,
its computation rule, and the injectivity and surjectivity lemmas.
Only `Hom.comm_apply` and the lifting
lemma for a union of subcomplexes are ported here.
-/

public section

open CategoryTheory

namespace HomologicalComplex

/-- A chain map of complexes of modules commutes with the differentials, on elements. -/
theorem Hom.comm_apply {R : Type*} [Ring R] {ι : Type*} {c : ComplexShape ι}
    {K L : HomologicalComplex (ModuleCat R) c} (φ : K ⟶ L) (i j : ι) (x : K.X i) :
    L.d i j (φ.f i x) = φ.f j (K.d i j x) := by
  rw [← ModuleCat.comp_apply, φ.comm, ModuleCat.comp_apply]

variable {R : Type*} [Ring R] {ι : Type*} {c : ComplexShape ι}
  (K : HomologicalComplex (ModuleCat R) c) (n : ι)

variable {K} in
/-- **Homology classes of a union of subcomplexes.** Let `φ i : L i ⟶ K` be chain maps of
complexes of modules that are injective in degree `c.next n`, and suppose every element of `K.X n`
comes from some `L i`. Then every degree-`n` homology class of `K` comes from some `L i`. -/
theorem exists_homologyMap_eq_of_injective {κ : Type*}
    {L : κ → HomologicalComplex (ModuleCat R) c} (φ : ∀ i, L i ⟶ K)
    (hφ : ∀ i, Function.Injective ((φ i).f (c.next n)))
    (h : ∀ x : K.X n, ∃ i y, (φ i).f n y = x) (z : K.homology n) :
    ∃ i y, homologyMap (φ i) n y = z := by
  obtain ⟨z, rfl⟩ := K.moduleCat_homologyπ_surjective n z
  obtain ⟨i, y, hy⟩ := h (K.iCycles n z)
  -- the lift `y` of the cycle is again a cycle, since its differential maps to zero injectively
  have hdy : (L i).d n (c.next n) y = 0 := hφ i <| by
    rw [← Hom.comm_apply, hy, map_zero, ← ModuleCat.comp_apply, K.iCycles_d]
    simp only [ModuleCat.hom_zero, LinearMap.zero_apply]
  refine ⟨i, (L i).homologyπ n ((L i).moduleCatCyclesMk y _ rfl hdy), ?_⟩
  rw [← ModuleCat.comp_apply, homologyπ_naturality, ModuleCat.comp_apply]
  congr 1
  apply K.moduleCat_iCycles_injective
  rw [← ModuleCat.comp_apply, cyclesMap_i, ModuleCat.comp_apply, iCycles_moduleCatCyclesMk, hy]

end HomologicalComplex
