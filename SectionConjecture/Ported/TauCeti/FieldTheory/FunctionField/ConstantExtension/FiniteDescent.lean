/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors

Ported for the chain rule from TauCeti revision f74e4de5aba4abe3e6b27b7cc6db2fdef6c49c56.
Source: TauCeti/FieldTheory/FunctionField/ConstantExtension/FiniteDescent.lean
-/
module

public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Algebraic

/-!
# Finite descent of constants

Each element of a compositum with an algebraic extension of the constants is already
defined over a finite extension of the constants.
-/

public section

open scoped IntermediateField

namespace TauCeti

universe u u' v v'

variable {k : Type u} {k' : Type u'} {F : Type v} {F' : Type v'}
variable [Field k] [Field k'] [Field F] [Field F']
variable [Algebra k k'] [Algebra k F] [Algebra k F'] [Algebra k' F'] [Algebra F F']
variable [IsScalarTower k k' F'] [IsScalarTower k F F']

omit [Algebra k F] [Algebra k F'] [IsScalarTower k k' F'] [IsScalarTower k F F'] in
/-- Enlarging an intermediate field of constants enlarges its compositum with `F`. -/
theorem constantCompositum_mono {L M : IntermediateField k k'} (h : L ≤ M) :
    constantCompositum F L F' ≤ constantCompositum F M F' := by
  rw [constantCompositum_def, constantCompositum_def]
  apply IntermediateField.adjoin.mono
  rintro _ ⟨c, rfl⟩
  exact ⟨⟨c, h c.2⟩, rfl⟩

omit [Algebra k F] [Algebra k F'] [IsScalarTower k k' F'] [IsScalarTower k F F'] in
/-- **A constant compositum is the directed union of its finitely generated constant
subextensions.**  No algebraicity hypothesis is needed for this lattice identity. -/
theorem constantCompositum_eq_iSup_adjoin_finset :
    constantCompositum F k' F' =
      ⨆ S : Finset k', constantCompositum F (IntermediateField.adjoin k (S : Set k')) F' := by
  apply le_antisymm
  · rw [constantCompositum_def]
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨c, rfl⟩
    apply (le_iSup (fun S : Finset k' ↦
      constantCompositum F (IntermediateField.adjoin k (S : Set k')) F') {c})
    rw [constantCompositum_def]
    let d : IntermediateField.adjoin k (({c} : Finset k') : Set k') :=
      ⟨c, IntermediateField.subset_adjoin k (({c} : Finset k') : Set k') (by simp)⟩
    apply IntermediateField.subset_adjoin F _
    refine ⟨d, ?_⟩
    rw [IsScalarTower.algebraMap_apply
      (IntermediateField.adjoin k (({c} : Finset k') : Set k')) k' F' d,
      IntermediateField.algebraMap_apply]
  · refine iSup_le fun S ↦ ?_
    rw [constantCompositum_def, constantCompositum_def]
    apply IntermediateField.adjoin.mono
    rintro _ ⟨c, rfl⟩
    exact ⟨c.1, by
      rw [IsScalarTower.algebraMap_apply
        (IntermediateField.adjoin k (S : Set k')) k' F' c,
        IntermediateField.algebraMap_apply]⟩

omit [Algebra k F] [Algebra k F'] [IsScalarTower k k' F'] [IsScalarTower k F F'] in
/-- **An element of a constant compositum uses only finitely many constants.**  If `x` belongs to
`F · k'`, there is a finite set `S ⊆ k'` such that `x` already belongs to `F · k(S)`. -/
theorem exists_finset_of_mem_constantCompositum {x : F'}
    (hx : x ∈ constantCompositum F k' F') :
    ∃ S : Finset k',
      x ∈ constantCompositum F (IntermediateField.adjoin k (S : Set k')) F' := by
  classical
  rw [constantCompositum_def] at hx
  obtain ⟨T, hT, hxT⟩ := IntermediateField.exists_finset_of_mem_adjoin hx
  let C : Set k' := algebraMap k' F' ⁻¹' (T : Set F')
  have hC : C.Finite :=
    Set.Finite.preimage (algebraMap k' F').injective.injOn T.finite_toSet
  let S : Finset k' := hC.toFinset
  refine ⟨S, mem_of_le_of_mem ?_ hxT⟩
  rw [IntermediateField.adjoin_le_iff]
  intro y hy
  obtain ⟨c, rfl⟩ := hT hy
  rw [constantCompositum_def]
  apply IntermediateField.subset_adjoin
  have hcC : c ∈ C := by
    simpa only [C, Set.mem_preimage] using hy
  have hcS : c ∈ S := by
    simpa only [S, Set.Finite.mem_toFinset] using hcC
  let d : IntermediateField.adjoin k (S : Set k') :=
    ⟨c, IntermediateField.subset_adjoin k (S : Set k') hcS⟩
  refine ⟨d, ?_⟩
  rw [IsScalarTower.algebraMap_apply
    (IntermediateField.adjoin k (S : Set k')) k' F' d,
    IntermediateField.algebraMap_apply]

omit [Algebra k F] [Algebra k F'] [IsScalarTower k k' F'] [IsScalarTower k F F'] in
/-- **One element in an algebraic constant compositum descends to a finite constant
subextension.** -/
theorem exists_finiteDimensional_constantSubfield_of_mem_constantCompositum
    [Algebra.IsAlgebraic k k'] {x : F'} (hx : x ∈ constantCompositum F k' F') :
    ∃ L : IntermediateField k k',
      FiniteDimensional k L ∧ x ∈ constantCompositum F L F' := by
  obtain ⟨S, hxS⟩ := exists_finset_of_mem_constantCompositum
    (k := k) (k' := k') (F := F) (F' := F') hx
  let L := IntermediateField.adjoin k (S : Set k')
  let _ : Finite (S : Set k') := Set.toFinite _
  let _ : FiniteDimensional k L :=
    IntermediateField.finiteDimensional_adjoin fun c _ ↦
      Algebra.IsIntegral.isIntegral c
  exact ⟨L, inferInstance, hxS⟩

end TauCeti
