import Mathlib.Algebra.Central.Defs
import Mathlib.NumberTheory.Padics.LocalField
import TauCeti.NumberTheory.LocalField.Norm.Unramified
import TauCeti.NumberTheory.LocalField.ResidueCorrespondence
import TauCeti.NumberTheory.LocalField.Unramified.Existence
import SectionConjecture.Standard.CyclicAlgebra

/-!
# Cyclic division algebras over nonarchimedean local fields

Let `L/K` be a cyclic extension of degree `n` and `a ∈ Kˣ`. The cyclic algebra `(L/K, σ, a)` is
`⊕_{i<n} L uⁱ` with `uⁿ = a` and `u x u⁻¹ = σ(x)`; by Wedderburn's norm criterion it is a central
division algebra of dimension `n²` when no `aⁱ` with `0 < i < n` is a norm from `L`.

Over a nonarchimedean local field `K`, take `L` the unramified extension of degree `n` and `a = π`
a uniformizer. The norms from `L` are the elements whose valuation is divisible by `n`, so no
`πⁱ` with `0 < i < n` is a norm. This gives a central division algebra of every degree
(J.-P. Serre, *Local Fields*, Chapter XII, §1; J. S. Milne, *Class Field Theory*, Chapter IV,
Example 4.2 and Remark 4.4).
-/

namespace SectionConjecture.Standard

open Module

universe u

/-- **Standard result.** Wedderburn's norm criterion: let `L/K` be a finite cyclic Galois
extension of degree `n` and `a ∈ K` such that no power `aⁱ` with `0 < i < n` is a norm from `L`.
Then the cyclic algebra `(L/K, σ, a) = ⊕_{i<n} L uⁱ`, with `uⁿ = a` and `u x u⁻¹ = σ(x)` for a
generator `σ` of `Gal(L/K)`, is a central division `K`-algebra of dimension `n²`.
R. S. Pierce, *Associative Algebras*, GTM 88, §15.1 (Wedderburn's norm criterion);
A. A. Albert, *On the Wedderburn norm condition for cyclic algebras*, Bull. Amer. Math. Soc. 37
(1931); equivalently, the period of `(L/K, σ, a)` is the order of `a` in `Kˣ / N(Lˣ)`
(P. Gille and T. Szamuely, *Central Simple Algebras and Galois Cohomology*, 2006, §4.7) and the
period divides the index (op. cit., §4.5).

Searched Mathlib, openai/math and TauCeti: TauCeti has crossed products with their central
simplicity and Brauer classes (`TauCeti.CrossedProduct`), but they do not compile against the
Mathlib pinned here, and nothing relates the norm group to division algebras. -/
theorem exists_centralDivisionAlgebra_of_forall_ne_norm (K L : Type u) [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)] (a : K)
    (ha : ∀ i : ℕ, 0 < i → i < finrank K L → ∀ x : L, Algebra.norm K x ≠ a ^ i) :
    ∃ (D : Type u) (_ : DivisionRing D) (_ : Algebra K D), Algebra.IsCentral K D ∧
      FiniteDimensional K D ∧ finrank K D = finrank K L ^ 2 := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, finrank K L = m + 1 := Nat.exists_eq_succ_of_ne_zero finrank_pos.ne'
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := L ≃ₐ[K] L)
  have hord : orderOf σ = m + 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hσ, IsGalois.card_aut_eq_finrank, hm]
  have hσn : σ ^ (m + 1) = 1 := hord ▸ pow_orderOf_eq_one σ
  have ha' : ∀ i : ℕ, 0 < i → i < m + 1 → ∀ x : L, Algebra.norm K x ≠ a ^ i := hm ▸ ha
  let := DivisionRing.ofIsUnitOrEqZero (R := CyclicAlgebra.cyclicAlgebra σ m a)
    (CyclicAlgebra.isUnit_or_eq_zero hσ hord ha')
  refine ⟨CyclicAlgebra.cyclicAlgebra σ m a, this, inferInstance,
    CyclicAlgebra.isCentral hσ hord, CyclicAlgebra.finiteDimensional_cyclicAlgebra hσn, ?_⟩
  rw [CyclicAlgebra.finrank_cyclicAlgebra hσn, hm, sq]

open TauCeti ValuativeRel

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- In an unramified extension `L/K` of degree `n`, no power `πⁱ` of a uniformizer with
`0 < i < n` is a norm from `L`. -/
theorem norm_ne_uniformizer_pow (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [FiniteDimensional K L] [IsUnramified K L] {π : Kˣ} (hπ : IsUniformizer (K := K) π)
    {i : ℕ} (hi : 0 < i) (hin : i < finrank K L) (x : L) :
    Algebra.norm K x ≠ (π : K) ^ i := by
  intro hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [Algebra.norm_zero] at hx
    exact pow_ne_zero i π.ne_zero hx.symm
  have hmem : π ^ i ∈ normGroup K L :=
    mem_normGroup_iff.2 ⟨Units.mk0 x hx0, by simpa using hx⟩
  rw [mem_normGroup_iff_dvd_normalizedValuation, IsUnramified.inertiaDegree_eq_finrank,
    map_pow, (isUniformizer_def π).1 hπ, ← ofAdd_nsmul, toAdd_ofAdd, nsmul_one] at hmem
  exact absurd (Int.le_of_dvd (by exact_mod_cast hi) hmem) (by exact_mod_cast hin.not_ge)

/-- A nonarchimedean local field has a central division algebra of dimension `n²` for every
`n ≥ 1`: the cyclic algebra of its unramified extension of degree `n` and a uniformizer. -/
theorem exists_centralDivisionAlgebra_finrank_eq_sq_of_isNonarchimedeanLocalField {n : ℕ}
    (hn : 0 < n) :
    ∃ (D : Type) (_ : DivisionRing D) (_ : Algebra K D), Algebra.IsCentral K D ∧
      FiniteDimensional K D ∧ finrank K D = n ^ 2 := by
  let E := unramifiedExtension K (AlgebraicClosure K) n
  let := finiteIntermediateFieldValuativeRel K (AlgebraicClosure K) E
  let := finiteIntermediateFieldTopology K (AlgebraicClosure K) E
  have := finiteIntermediateField_isNonarchimedeanLocalField K (AlgebraicClosure K) E
  have := finiteIntermediateField_valuativeExtension K (AlgebraicClosure K) E
  have : IsUnramified K E := isUnramified_unramifiedExtension hn.ne'
  have hE : finrank K E = n := finrank_unramifiedExtension hn.ne'
  obtain ⟨π, hπ⟩ := exists_isUniformizer (K := K)
  rw [← hE]
  exact exists_centralDivisionAlgebra_of_forall_ne_norm K E (π : K)
    fun i hi hin x ↦ norm_ne_uniformizer_pow K E hπ hi hin x

end SectionConjecture.Standard
