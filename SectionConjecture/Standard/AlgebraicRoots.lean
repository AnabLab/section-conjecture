import Mathlib.FieldTheory.Galois.Infinite
import SectionConjecture.Standard.PolynomialTransfer

/-!
# Rational polynomial roots and Galois restriction

These are the root comparisons used in passing from Fact 2.1 to Fact 2.2 of
Koenigsmann, arXiv:math/0305226v1, pp. 8–9, for the birational section argument
in §7 of the October 6 p-adic section preprint.
-/

namespace SectionConjecture.Standard

open FirstOrder FirstOrder.Language FirstOrder.Ring Polynomial
open scoped FirstOrder

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- Elementarily equivalent fields of characteristic zero agree on the existence of
roots of rational polynomials. Clearing denominators gives a single ring sentence
without parameters, as needed for the comparison in Koenigsmann, Fact 2.2. -/
theorem exists_rat_root_iff_of_elementarilyEquivalent {E L : Type}
    [Field E] [CharZero E] [Field L] [CharZero L] (h : E ≅[Language.ring] L)
    (g : ℚ[X]) : (∃ x : E, aeval x g = 0) ↔ ∃ y : L, aeval y g = 0 := by
  let p := IsLocalization.integerNormalization (nonZeroDivisors ℤ) g
  obtain ⟨d, hd, hp⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) g
  -- The only variable in the term is bound by the existential quantifier.
  let T := FreeCommRing.of (Sum.inr 0 : Empty ⊕ Fin 1)
  let φ : Language.ring.Sentence := ∃' (termOfFreeCommRing (aeval T p) =' 0)
  have hφ (F : Type) [Field F] [CharZero F] : F ⊨ φ ↔ ∃ x : F, aeval x g = 0 := by
    have ht (v : Empty ⊕ Fin 1 → F) : FreeCommRing.lift v (aeval T p) = aeval (v (.inr 0)) p := by
      rw [← RingHom.toIntAlgHom_apply, ← aeval_algHom_apply, RingHom.toIntAlgHom_apply,
        FreeCommRing.lift_of]
    simp only [φ, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
      BoundedFormula.realize_bdEqual, realize_termOfFreeCommRing, ht, realize_zero, Sum.elim_inr]
    refine exists_congr fun x ↦ ?_
    change aeval x p = 0 ↔ _
    rw [← aeval_map_algebraMap ℚ x p, hp, map_zsmul]
    exact smul_eq_zero_iff_right (nonZeroDivisors.ne_zero hd)
  exact (hφ E).symm.trans ((h.realize_sentence φ).trans (hφ L))

variable (k : Type) [Field k] [CharZero k] (E M : Type) [Field E] [Field M]
  [Algebra k E] [Algebra E M] [Algebra k M] [IsScalarTower k E M]
  [IsAlgClosed M]
  (h : Function.Surjective (fun σ : Gal(M/E) ↦
    AlgEquiv.restrictNormalHom (algebraicClosure k M) (σ.restrictScalars k)))

include h

/-- Surjectivity of restriction in Koenigsmann, Fact 2.2, implies that every
element of `E` algebraic over `k` comes from `k`. -/
theorem mem_range_of_isAlgebraic_of_surjective_restriction {x : E} (hx : IsAlgebraic k x) :
    x ∈ Set.range (algebraMap k E) := by
  let z : algebraicClosure k M := ⟨algebraMap E M x, mem_algebraicClosure_iff.mpr hx.algebraMap⟩
  have hz : z ∈ Set.range (algebraMap k (algebraicClosure k M)) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed z).mpr
    intro τ
    obtain ⟨σ, rfl⟩ := h τ
    apply Subtype.ext
    exact (AlgEquiv.restrictNormalHom_apply _ (σ.restrictScalars k) z).trans (σ.commutes x)
  obtain ⟨a, ha⟩ := hz
  refine ⟨a, (algebraMap E M).injective ?_⟩
  rw [← IsScalarTower.algebraMap_apply k E M]
  exact congrArg Subtype.val ha

/-- The comparison of rational roots in Koenigsmann, Fact 2.2. If restriction
is surjective and `E` is elementarily equivalent to `L`, then `k` and `L` have
roots of exactly the same polynomials over ℚ. -/
theorem exists_rat_root_iff_of_surjective_restriction (L : Type) [Field L] [CharZero L]
    (hEL : E ≅[Language.ring] L) (g : ℚ[X]) :
    (∃ x : k, aeval x g = 0) ↔ ∃ y : L, aeval y g = 0 := by
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  refine Iff.trans ?_ (exists_rat_root_iff_of_elementarilyEquivalent hEL g)
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨algebraMap k E x, (aeval_algebraMap_eq_zero_iff E x g).mpr hx⟩
  · rintro ⟨x, hx⟩
    obtain rfl | hg := eq_or_ne g 0
    · exact ⟨0, map_zero _⟩
    have hax : IsAlgebraic ℚ x := ⟨g, hg, hx⟩
    obtain ⟨a, rfl⟩ := mem_range_of_isAlgebraic_of_surjective_restriction k E M h
      (hax.tower_top k)
    exact ⟨a, (aeval_algebraMap_eq_zero_iff E a g).mp hx⟩

end SectionConjecture.Standard
