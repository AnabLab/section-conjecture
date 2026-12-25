/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import TauCeti.NumberTheory.LocalField.Unramified.Existence
import TauCeti.NumberTheory.LocalField.InertiaDegree
import Mathlib.FieldTheory.Finite.Basic

/-!
# Unramified extensions along embeddings and ground field extensions

Ported from `TauCeti/NumberTheory/LocalField/Unramified/Existence.lean` and
`TauCeti/NumberTheory/LocalField/InertiaDegree.lean` at TauCeti revision
`42c232351753f8efa24db70069ad189c0c6b22a0`: results of those files that their pinned versions
lack.

An embedding of extensions of `K` carries the unramified extension of degree `f` into the
unramified extension of degree `f` of the target (`TauCeti.map_unramifiedExtension_le`), and for
an extension `L/K` of nonarchimedean local fields the unramified extension of degree `f` of `K`
lies in that of `L` (`TauCeti.unramifiedExtension_le_restrictScalars_unramifiedExtension`).
-/

noncomputable section

open ValuativeRel IsLocalRing Polynomial IntermediateField

namespace TauCeti

private theorem pow_pow_eq_self_of_pow_eq_self {M : Type*} [Monoid M] {a : M} {q : ℕ}
    (ha : a ^ q = a) (k : ℕ) : a ^ q ^ k = a := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, ih, ha]

section InertiaDegree

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]

/-- A root of `X^{q^g} − X` is a root of `X^{(q^f)^g} − X`, where `q` and `q^f` are the
cardinalities of the residue fields of `K` and `L`. -/
theorem pow_natCard_residueField_pow_eq_self {R : Type*} [Monoid R] {z : R} {g : ℕ}
    (hz : z ^ Nat.card 𝓀[K] ^ g = z) : z ^ Nat.card 𝓀[L] ^ g = z := by
  rw [natCard_residueField K L, ← pow_mul, mul_comm, pow_mul]
  exact pow_pow_eq_self_of_pow_eq_self hz _

end InertiaDegree

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (Ω : Type*) [Field Ω] [Algebra K Ω]

private theorem mem_rootSet_X_pow_sub_X {K Ω : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field Ω] [Algebra K Ω] {f : ℕ} {x : Ω} :
    x ∈ (X ^ Nat.card 𝓀[K] ^ f - X : K[X]).rootSet Ω ↔
      (X ^ Nat.card 𝓀[K] ^ f - X : K[X]) ≠ 0 ∧ x ^ Nat.card 𝓀[K] ^ f = x := by
  simp [Polynomial.mem_rootSet, sub_eq_zero]

variable {K Ω} in
/-- Every root of `X^{q^f} − X` (`f ≠ 0`) in `Ω` lies in `unramifiedExtension K Ω f`. -/
theorem mem_unramifiedExtension_of_pow_natCard_pow_eq_self {f : ℕ} (hf : f ≠ 0) {x : Ω}
    (hx : x ^ Nat.card 𝓀[K] ^ f = x) : x ∈ unramifiedExtension K Ω f :=
  rootSet_subset_unramifiedExtension K Ω f <|
    mem_rootSet_X_pow_sub_X.mpr
      ⟨FiniteField.X_pow_card_pow_sub_X_ne_zero K hf Finite.one_lt_card, hx⟩

variable {K Ω} in
/-- An embedding of extensions of `K` carries the unramified extension of degree `f` into the
unramified extension of degree `f` in the target. Equality need not hold, since the target may
contain roots of `X ^ q ^ f - X` that are absent from the source. -/
theorem map_unramifiedExtension_le {E : Type*} [Field E] [Algebra K E] (f : ℕ)
    (ι : Ω →ₐ[K] E) :
    (unramifiedExtension K Ω f).map ι ≤ unramifiedExtension K E f := by
  rw [unramifiedExtension_def, unramifiedExtension_def, adjoin_map, adjoin_le_iff]
  rintro _ ⟨x, hx, rfl⟩
  exact subset_adjoin K _ (Polynomial.rootSet_mapsTo ι hx)

variable {K Ω} in
/-- **Unramified extensions grow with the ground field.** For an extension `L/K` of
nonarchimedean local fields inside `Ω`, the unramified extension of degree `f` of `K` lies in that
of `L`: a root of `X^{q^f} − X` is a root of `X^{q'^f} − X`, where `q' = q^{f(L/K)}` is the
cardinality of the residue field of `L`. -/
theorem unramifiedExtension_le_restrictScalars_unramifiedExtension (L : Type*) [Field L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
    [ValuativeExtension K L] [Algebra L Ω] [IsScalarTower K L Ω] (f : ℕ) :
    unramifiedExtension K Ω f ≤ (unramifiedExtension L Ω f).restrictScalars K := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  refine unramifiedExtension_le_iff.2 fun x hx ↦
    mem_unramifiedExtension_of_pow_natCard_pow_eq_self (K := L) hf ?_
  exact pow_natCard_residueField_pow_eq_self (K := K) (L := L) (mem_rootSet_X_pow_sub_X.mp hx).2

end TauCeti
