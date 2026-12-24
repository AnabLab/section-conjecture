import Mathlib.FieldTheory.Perfect
import Mathlib.ModelTheory.Algebra.Ring.Basic
import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Model completeness of finitely ramified Henselian fields valued in a `ℤ`-group
-/

namespace SectionConjecture.Standard

open FirstOrder
open scoped FirstOrder

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- A `ℤ`-group, written multiplicatively: an ordered abelian group with a least element
`ϖ > 1` such that every element is `ϖ ^ k` times an `n`-th power for some `k < n`. These are
the ordered abelian groups elementarily equivalent to `ℤ` (Presburger's axioms). -/
def IsPresburgerGroup (Γ : Type*) [CommGroup Γ] [LinearOrder Γ] : Prop :=
  ∃ ϖ : Γ, 1 < ϖ ∧ (∀ γ : Γ, 1 < γ → ϖ ≤ γ) ∧
    ∀ n : ℕ, 0 < n → ∀ γ : Γ, ∃ k < n, ∃ δ : Γ, γ = ϖ ^ k * δ ^ n

/-- **Standard result.** J. Derakhshan and A. Macintyre, *Model completeness for finitely
ramified Henselian fields valued in a `Z`-group and for pseudo-algebraically closed fields*,
Confluentes Math. 15 (2023), 137–147, Theorem 1.1, doi:10.5802/cml.96. Let `K` be a Henselian
valued field of characteristic zero with perfect residue field of characteristic `p`, finitely
ramified (finitely many values in `[|p|, 1)`), with value group a `ℤ`-group. If the theory of the
residue field is model complete in the language of rings, so is the theory of `K`: every ring
homomorphism between fields elementarily equivalent to `K` is elementary.

Searched Mathlib, openai/math and the other pinned dependencies for model completeness,
Ax–Kochen–Ershov, Derakhshan–Macintyre and Prestel–Roquette. This needs further
decomposition. -/
theorem modelComplete_of_henselian (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharZero K]
    (V : ValuationSubring K) [HenselianLocalRing V]
    [PerfectField (IsLocalRing.ResidueField V)]
    (hp : V.valuation (p : K) < 1)
    (hram : {γ : V.ValueGroup | V.valuation (p : K) ≤ γ ∧ γ < 1}.Finite)
    (hZ : IsPresburgerGroup V.ValueGroupˣ)
    (hres : ∀ (A B : Type) [Field A] [Field B],
      (A ≅[Language.ring] IsLocalRing.ResidueField V) →
      (B ≅[Language.ring] IsLocalRing.ResidueField V) →
      ∀ i : A →+* B, ∃ f : A ↪ₑ[Language.ring] B, ∀ a, f a = i a)
    (A B : Type) [Field A] [Field B] (hA : A ≅[Language.ring] K) (hB : B ≅[Language.ring] K)
    (i : A →+* B) : ∃ f : A ↪ₑ[Language.ring] B, ∀ a, f a = i a := by
  sorry

end SectionConjecture.Standard
