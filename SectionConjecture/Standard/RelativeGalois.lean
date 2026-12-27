import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.Analysis.Normed.Module.FiniteDimension
import SectionConjecture.Standard.PolynomialTransfer
import OAI.NumberTheory.Transcendence.Arith.Galois
import SectionConjecture.Standard.AlgebraicRoots
import SectionConjecture.Standard.PadicGalois
import SectionConjecture.Standard.PadicGenerator
import SectionConjecture.Standard.PadicModelComplete

/-!
# Elementary extensions detected by Galois restriction

We derive Koenigsmann, arXiv:math/0305226v1, Fact 2.2 (p. 9), for the use of
Proposition 2.4(2) in §7 of *The p-adic section conjecture* (6 October 2026).
Bijective restriction is a topological isomorphism, so Fact 2.1 (4) ⇒ (3)
(p. 8) gives a finite extension `L` of `ℚ_[p]` elementarily equivalent to `E`.
Surjectivity of restriction implies that `k` and `L` agree on which rational
polynomials have roots. Testing the defining polynomials from `PadicGenerator`
gives embeddings both ways and hence an isomorphism. By model completeness
(Derakhshan–Macintyre, *Confluentes Math.* 15 (2023), Theorem 1.1), the given
inclusion of `k` into `E` is elementary.
-/

namespace SectionConjecture.Standard

open FirstOrder Polynomial
open OAI.NumberTheory.Transcendence (continuous_krull_iff eventually_krull_apply_eq)
open scoped FirstOrder

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- The field comparison in Koenigsmann, Fact 2.2. Test the rational defining
polynomial from the Krasner approximation (`trperiod.tex`, lines 768–774)
in the target field to obtain an embedding over `ℚ_[p]`. -/
private theorem nonempty_algHom_of_rat_roots (p : ℕ) [Fact p.Prime]
    (K L : Type) [Field K] [Field L] [CharZero K] [CharZero L]
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] K]
    (h : ∀ g : ℚ[X], (∃ x : K, aeval x g = 0) → ∃ y : L, aeval y g = 0) :
    Nonempty (K →ₐ[ℚ_[p] ] L) := by
  obtain ⟨x, g, hx, hg⟩ := exists_rat_minpoly p K
  have hxg : aeval x g = 0 := by
    rw [← aeval_map_algebraMap ℚ_[p] x g, ← hg, minpoly.aeval]
  obtain ⟨y, hy⟩ := h g ⟨x, hxg⟩
  have : Algebra.IsIntegral ℚ_[p] K := .of_finite ℚ_[p] K
  refine ⟨(PowerBasis.ofAdjoinSimpleEqTop (Algebra.IsIntegral.isIntegral x) hx).lift y ?_⟩
  rw [PowerBasis.ofAdjoinSimpleEqTop_gen, hg, aeval_map_algebraMap, hy]

/-- **Standard result.** The relative Galois characterization of p-adically
closed fields, J. Koenigsmann, *On the ‘section conjecture’ in anabelian
geometry*, arXiv:math/0305226v1, Fact 2.2 (p. 9), for finite extensions
of the p-adic numbers. If restriction of absolute Galois groups is
bijective, the inclusion is elementary in the language of rings.

Searched Mathlib, openai/math and the other pinned dependencies for
the relative Galois characterization, p-adically closed fields,
Koenigsmann and Prestel–Roquette. -/
theorem elementary_of_bijective_restriction
    (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Algebra ℚ_[p] k]
    [FiniteDimensional ℚ_[p] k] (E M : Type) [Field E] [Field M]
    [Algebra k E] [Algebra E M] [Algebra k M] [IsScalarTower k E M]
    [IsAlgClosed M] [Algebra.IsAlgebraic E M]
    (h : Function.Bijective (fun σ : Gal(M/E) ↦
      AlgEquiv.restrictNormalHom (algebraicClosure k M) (σ.restrictScalars k))) :
    ∃ f : k ↪ₑ[Language.ring] E, ∀ a, f a = algebraMap k E a := by
  let : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  let : IsAlgClosure E M := ⟨inferInstance, inferInstance⟩
  let : IsAlgClosed (algebraicClosure k M) := IsAlgClosure.isAlgClosed k
  let : T2Space Gal(algebraicClosure k M / k) := krullTopology_t2
  let r : Gal(M/E) →* Gal(algebraicClosure k M / k) :=
    (AlgEquiv.restrictNormalHom (algebraicClosure k M)).comp (AlgEquiv.restrictScalarsHom k)
  let e := MulEquiv.ofBijective r h
  have he : Continuous e := by
    refine continuous_krull_iff.mpr fun x _ σ ↦ ?_
    filter_upwards [eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic (x : M)) σ]
      with τ hτ
    apply Subtype.ext
    exact (AlgEquiv.restrictNormalHom_apply _ (τ.restrictScalars k) x).trans
      (hτ.trans (AlgEquiv.restrictNormalHom_apply _ (σ.restrictScalars k) x).symm)
  have he' : Continuous e.symm :=
    (e.toEquiv.toHomeomorphOfContinuousClosed he he.isClosedMap).continuous_symm
  obtain ⟨L, _, _, hL, hEL⟩ :=
    exists_padic_model_of_galois_equiv p k (algebraicClosure k M) E M e he he'
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ_[p] L).injective
  have hroots := exists_rat_root_iff_of_surjective_restriction k E M h.surjective L hEL
  obtain ⟨u⟩ := nonempty_algHom_of_rat_roots p k L fun g ↦ (hroots g).mp
  obtain ⟨v⟩ := nonempty_algHom_of_rat_roots p L k fun g ↦ (hroots g).mpr
  have : Module.IsTorsionFree ℚ_[p] k :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (algebraMap ℚ_[p] k).injective
  let i := AlgEquiv.ofBijective u (Algebra.IsAlgebraic.algHom_bijective₂ u v).1
  have hkL : k ≅[Language.ring] L :=
    Language.StrongHomClass.elementarilyEquivalent
      (FirstOrder.Ring.languageEquivEquivRingEquiv.symm i.toRingEquiv)
  exact padic_model_complete p L k E hkL hEL (algebraMap k E)

/-- For an extension as in Fact 2.2, every finitely generated subalgebra
admits specialization to the base field. -/
theorem exists_specialization_of_bijective_restriction
    (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Algebra ℚ_[p] k]
    [FiniteDimensional ℚ_[p] k] (E M : Type) [Field E] [Field M]
    [Algebra k E] [Algebra E M] [Algebra k M] [IsScalarTower k E M]
    [IsAlgClosed M] [Algebra.IsAlgebraic E M]
    (h : Function.Bijective (fun σ : Gal(M/E) ↦
      AlgEquiv.restrictNormalHom (algebraicClosure k M) (σ.restrictScalars k)))
    (S : Finset E) :
    Nonempty (Algebra.adjoin k (↑S : Set E) →ₐ[k] k) := by
  obtain ⟨f, hf⟩ := elementary_of_bijective_restriction p k E M h
  exact nonempty_adjoin_algHom_of_polynomial_transfer
    (exists_polynomial_solution_of_elementary f hf) S

end SectionConjecture.Standard
