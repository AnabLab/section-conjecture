/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.NumberTheory.Cyclotomic.Adjoin

/-!
# Subfields of `F(μ_m)` are cut out by their rational cyclotomic part

Ported from the TauCetiProject/TauCeti repository at
`e4721ea70b3301070d39323ed3a4791b423c9e3b`, file
`TauCeti/NumberTheory/Cyclotomic/AbsoluteGaloisGroup.lean`.
Includes the version of the cyclotomic extension lemma with all roots from
`TauCeti/NumberTheory/Cyclotomic/Adjoin.lean`.
Includes the fixed-field intersection criterion from
`TauCeti/FieldTheory/Galois/FixedField.lean`.
Uses the pinned primitive root name.

Let `F` be a field of characteristic zero and `M` a subfield of `F(μ_m)` inside the algebraic
closure `AlgebraicClosure F`. The number field `ℚ(μ_m) ∩ M` already determines `M`
Galois-theoretically: an element of the absolute Galois group `G_F` fixing `ℚ(μ_m) ∩ M` fixes
`M`, so `ℚ(μ_m) ∩ M` generates `M` over `F`. This lets a statement about a subfield of a local
cyclotomic extension `ℚ_p(μ_m)` be proved on a number field, as in the cyclotomic normalization of
the local Artin map.

The proof is Galois theory in the finite Galois extension `ℚ(μ_m) / ℚ`
(`IntermediateField.apply_eq_self_of_forall_mem_inf`), followed by the infinite Galois
correspondence for `AlgebraicClosure F / F`.

## Main results

* `TauCeti.apply_eq_self_of_forall_mem_adjoin_pow_eq_one`: an element of `G_F` fixing
  `ℚ(μ_m) ∩ M` fixes `M`.
* `TauCeti.le_adjoin_inf_of_le_adjoin_pow_eq_one`: `ℚ(μ_m) ∩ M` generates `M` over `F`.
-/

public section

open IntermediateField in
/-- **`K(μ_m)` is an `m`-th cyclotomic extension of `K`** inside any extension of `K` containing a
primitive `m`-th root of unity. -/
theorem IsPrimitiveRoot.isCyclotomicExtension_adjoin_nth_roots {K M : Type*} [Field K] [Field M]
    [Algebra K M] {m : ℕ} [NeZero m] {ζ : M} (hζ : IsPrimitiveRoot ζ m) :
    IsCyclotomicExtension {m} K (adjoin K {b : M | b ^ m = 1}) :=
  hζ.adjoin_singleton_eq_adjoin_nth_roots (K := K) ▸ hζ.isCyclotomicExtension_adjoin_singleton

namespace IntermediateField

variable {k L Ω : Type*} [Field k] [Field L] [Field Ω] [Algebra k L] [Algebra k Ω]
  [Algebra L Ω] [IsScalarTower k L Ω]

/-- **Fixing a subfield of a compositum through its intersection with a finite normal factor.**
Let `Ω / L` be Galois, let `E / k` be a finite normal subextension of `Ω` over a smaller base `k`,
and let `F ≤ L(E)`. An automorphism of `Ω / L` that fixes every element of `E ∩ F` fixes `F`. -/
theorem apply_eq_self_of_forall_mem_inf (E : IntermediateField k Ω) [FiniteDimensional k E]
    [Normal k E] [IsGalois L Ω] {F : IntermediateField L Ω} (hF : F ≤ adjoin L (E : Set Ω))
    (σ : Ω ≃ₐ[L] Ω) (hσ : ∀ x ∈ E, x ∈ F → σ x = x) {x : Ω} (hx : x ∈ F) : σ x = x := by
  -- Galois theory supplies a fixer of `F` whose restriction to `E` agrees with `σ`; the two
  -- automorphisms then agree on `L(E)`.
  let r : (Ω ≃ₐ[L] Ω) →* (E ≃ₐ[k] E) :=
    (AlgEquiv.restrictNormalHom E).comp (AlgEquiv.restrictScalarsHom k)
  have hr (τ : Ω ≃ₐ[L] Ω) (e : E) : ((r τ e : E) : Ω) = τ e :=
    AlgEquiv.restrictNormal_commutes (τ.restrictScalars k) E e
  -- The restriction of `σ` fixes the field cut out in `E` by the restricted fixers of `F`.
  have hmem : r σ ∈ F.fixingSubgroup.map r := by
    rw [← fixingSubgroup_fixedField (F.fixingSubgroup.map r)]
    rintro ⟨e, he⟩
    apply Subtype.ext
    rw [AlgEquiv.smul_def, hr]
    refine hσ e e.2 ?_
    rw [← InfiniteGalois.fixedField_fixingSubgroup F]
    rintro ⟨τ, hτ⟩
    simpa [hr] using congrArg Subtype.val (he ⟨r τ, Subgroup.mem_map_of_mem r hτ⟩)
  obtain ⟨τ, hτ, hστ⟩ := hmem
  have hagree : τ.toAlgHom.comp (adjoin L (E : Set Ω)).val =
      σ.toAlgHom.comp (adjoin L (E : Set Ω)).val := by
    apply adjoin_algHom_ext L
    intro z hz
    simpa [hr] using congrArg Subtype.val (DFunLike.congr_fun hστ ⟨z, hz⟩)
  have hxστ : τ x = σ x := DFunLike.congr_fun hagree ⟨x, hF hx⟩
  rw [← hxστ]
  exact hτ ⟨x, hx⟩

end IntermediateField

namespace TauCeti

/-- **Reduction to `ℚ(μ_m)`.** Let `F` be a field of characteristic zero and `M` a subfield of
`F(μ_m)` inside `AlgebraicClosure F`. An element `σ ∈ G_F` that fixes `ℚ(μ_m) ∩ M` fixes `M`. -/
theorem apply_eq_self_of_forall_mem_adjoin_pow_eq_one {F : Type*} [Field F] [CharZero F] (m : ℕ)
    [NeZero m] {M : IntermediateField F (AlgebraicClosure F)}
    (hM : M ≤ IntermediateField.adjoin F {z : AlgebraicClosure F | z ^ m = 1})
    (σ : Field.absoluteGaloisGroup F)
    (hσ : ∀ x ∈ IntermediateField.adjoin ℚ {z : AlgebraicClosure F | z ^ m = 1}, x ∈ M →
      σ.toRingEquiv x = x)
    (x : M) : σ.toRingEquiv (x : AlgebraicClosure F) = x := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure F) m
  have := hζ.isCyclotomicExtension_adjoin_nth_roots (K := ℚ)
  have := IsCyclotomicExtension.finiteDimensional {m} ℚ
    (IntermediateField.adjoin ℚ {z : AlgebraicClosure F | z ^ m = 1})
  have := IsCyclotomicExtension.isGalois {m} ℚ
    (IntermediateField.adjoin ℚ {z : AlgebraicClosure F | z ^ m = 1})
  exact IntermediateField.apply_eq_self_of_forall_mem_inf _
    (hM.trans (IntermediateField.adjoin.mono _ _ _ (IntermediateField.subset_adjoin ℚ _)))
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) hσ x.2

/-- **`ℚ(μ_m) ∩ M` generates `M` over `F`**, for `F` a field of characteristic zero and `M` a
subfield of `F(μ_m)` inside `AlgebraicClosure F`: whatever in `G_F` fixes `ℚ(μ_m) ∩ M` fixes `M`. -/
theorem le_adjoin_inf_of_le_adjoin_pow_eq_one {F : Type*} [Field F] [CharZero F] (m : ℕ)
    [NeZero m] {M : IntermediateField F (AlgebraicClosure F)}
    (hM : M ≤ IntermediateField.adjoin F {z : AlgebraicClosure F | z ^ m = 1}) :
    M ≤ IntermediateField.adjoin F
      ((IntermediateField.adjoin ℚ {z : AlgebraicClosure F | z ^ m = 1} ⊓
        M.restrictScalars ℚ : IntermediateField ℚ (AlgebraicClosure F)) :
          Set (AlgebraicClosure F)) := by
  intro z hz
  rw [← InfiniteGalois.fixedField_fixingSubgroup (IntermediateField.adjoin F _)]
  rintro ⟨τ, hτ⟩
  rw [IntermediateField.mem_fixingSubgroup_iff] at hτ
  exact apply_eq_self_of_forall_mem_adjoin_pow_eq_one m hM τ
    (fun w hwE hwM ↦ hτ w (IntermediateField.subset_adjoin _ _ ⟨hwE, hwM⟩)) ⟨z, hz⟩

end TauCeti
