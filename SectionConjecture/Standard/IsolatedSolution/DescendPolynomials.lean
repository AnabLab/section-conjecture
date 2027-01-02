import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Descending polynomial equations and a tuple to a valuation subring

A finite list of coordinates and equations over a valuation subring of `L`
descends to the induced valuation subring of any intermediate field containing
the coordinates and the nonzero coefficients.
-/

set_option autoImplicit false

namespace SectionConjecture.Standard.IsolatedSolution

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- An integral element comes from the restricted valuation subring exactly
when its underlying field element belongs to the intermediate field. -/
theorem mem_range_valuation_restrict_iff (U : ValuationSubring L)
    (E : IntermediateField K L) (x : U) :
    x ∈ Set.range ((algebraMap E L).restrict (U.comap (algebraMap E L)) U fun _ ↦ id) ↔
      (x : L) ∈ E := by
  constructor
  · rintro ⟨y, rfl⟩
    exact (y : E).property
  · intro hx
    exact ⟨⟨⟨(x : L), hx⟩, x.property⟩, rfl⟩

variable (K) {ι κ : Type*} [Finite ι] [Finite κ]

/-- One finite subset of `L` suffices for simultaneous descent of the
coordinates and the entire polynomial system, even after enlarging the field. -/
theorem exists_finite_set_for_valuation_polynomials (U : ValuationSubring L)
    (c : ι → U) (F : κ → MvPolynomial ι U) :
    ∃ s : Set L, s.Finite ∧ ∀ E : IntermediateField K L, s ⊆ (E : Set L) →
      let O := U.comap (algebraMap E L)
      let φ := (algebraMap E L).restrict O U fun _ ↦ id
      (∀ i, c i ∈ Set.range φ) ∧ ∀ j, F j ∈ Set.range (MvPolynomial.map φ) := by
  let t : Set U := Set.range c ∪ ⋃ j, ((F j).coeffs : Set U)
  have ht : t.Finite := (Set.finite_range c).union
    (Set.finite_iUnion fun j ↦ (F j).coeffs.finite_toSet)
  refine ⟨U.subtype '' t, ht.image U.subtype, fun E hE ↦ ?_⟩
  have h (x : U) (hx : x ∈ t) :=
    (mem_range_valuation_restrict_iff U E x).mpr (hE ⟨x, hx, rfl⟩)
  refine ⟨fun i ↦ h (c i) (Or.inl ⟨i, rfl⟩), fun j ↦ ?_⟩
  exact MvPolynomial.mem_range_map_iff_coeffs_subset.mpr fun x hx ↦
    h x (Or.inr (Set.mem_iUnion.mpr ⟨j, hx⟩))

/-- Choose the entire tuple and family of polynomials over the smaller ring. -/
theorem exists_descended_valuation_polynomials (U : ValuationSubring L)
    (c : ι → U) (F : κ → MvPolynomial ι U) :
    ∃ s : Set L, s.Finite ∧ ∀ E : IntermediateField K L, s ⊆ (E : Set L) →
      let O := U.comap (algebraMap E L)
      let φ := (algebraMap E L).restrict O U fun _ ↦ id
      ∃ (c₀ : ι → O) (F₀ : κ → MvPolynomial ι O),
        (∀ i, φ (c₀ i) = c i) ∧ ∀ j, MvPolynomial.map φ (F₀ j) = F j := by
  obtain ⟨s, hs, h⟩ := exists_finite_set_for_valuation_polynomials K U c F
  refine ⟨s, hs, fun E hE ↦ ?_⟩
  obtain ⟨hc, hF⟩ := h E hE
  exact ⟨fun i ↦ Exists.choose (hc i), fun j ↦ Exists.choose (hF j),
    fun i ↦ Exists.choose_spec (hc i), fun j ↦ Exists.choose_spec (hF j)⟩

end SectionConjecture.Standard.IsolatedSolution
