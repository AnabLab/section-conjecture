import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import SectionConjecture.Standard.BrauerReciprocity.LocalSplitting

/-! # Cyclic cyclotomic splitting of Brauer classes over number fields -/

open TauCeti.ClassFieldTheory

namespace SectionConjecture.Standard

/-- **Standard result.** Every Brauer class over a number field splits over a
cyclic cyclotomic extension. Equivalently, the class comes by inflation from that
extension. Here cyclotomic means embeddable in a field obtained by adjoining roots
of unity.

J. S. Milne, *Class Field Theory*, ch. VII, Proposition 7.2, pp. 220–221. Searched
Mathlib, openai/math, TauCeti and ClassFieldTheory. TauCeti's `exists_relBrInfl_eq`
gives a finite normal splitting extension, without the cyclic cyclotomic conclusion.
Kronecker–Weber alone requires an abelian extension to start with. This needs further
decomposition. -/
theorem exists_cyclic_cyclotomic_splitting (K : Type) [Field K] [NumberField K] (x : Br K) :
    ∃ (E : IntermediateField K (SeparableClosure K)) (_ : FiniteDimensional K E)
      (_ : IsGalois K E), IsCyclic (E ≃ₐ[K] E) ∧
      (∃ (N : ℕ) (_ : NeZero N), Nonempty (E →ₐ[K] CyclotomicField N K)) ∧
      x ∈ (relBrInfl K E E.val).range := by
  obtain ⟨m, hm, hmx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp
    (TauCeti.ContinuousCohomology.isAddTorsion_continuousCohomology (X := unitsRep K) 1 x)
  -- The finitely many finite places where `x` is locally nontrivial.
  let S := (finite_setOf_brBaseChange_adicCompletion_ne_zero K x).toFinset
  obtain ⟨L, _, _, _, _, hcyc, ⟨N, hN, ⟨ι⟩⟩, _, hdeg⟩ :=
    exists_isCyclic_cyclotomic_dvd_finrank_adicCompletion K S hm.ne'
  have hL : brBaseChange K L x = 0 :=
    brBaseChange_eq_zero_of_dvd_finrank_adicCompletion K L hmx
      (fun v w _ hv ↦ hdeg v w (by simpa [S] using hv))
      (fun σ ↦ ((isEmpty_ringHom_real_of_isTotallyComplex L).false σ).elim)
  let σ : L →ₐ[K] SeparableClosure K := IsSepClosed.lift
  have : FiniteDimensional K σ.fieldRange := σ.equivFieldRange.toLinearEquiv.finiteDimensional
  have : Normal K σ.fieldRange := Normal.of_algEquiv σ.equivFieldRange
  have : IsGalois K σ.fieldRange := IsGalois.of_algEquiv σ.equivFieldRange
  refine ⟨σ.fieldRange, inferInstance, inferInstance, ?_,
    ⟨N, hN, ⟨ι.comp σ.equivFieldRange.symm.toAlgHom⟩⟩, ?_⟩
  · exact isCyclic_of_surjective (AlgEquiv.autCongr σ.equivFieldRange).toMonoidHom
      (AlgEquiv.autCongr σ.equivFieldRange).surjective
  · rw [← range_relBrInfl_fieldRange K L σ]
    exact (mem_range_relBrInfl_iff_brBaseChange_eq_zero K L σ x).2 hL

end SectionConjecture.Standard
