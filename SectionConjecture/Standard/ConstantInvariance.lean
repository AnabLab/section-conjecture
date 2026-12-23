import SectionConjecture.PartI.GeometricBaseChange

/-!
# Valuation invariance under constant automorphisms

For the rational-place step in Koenigsmann's Proposition 2.4(2)
(arXiv:math/0305226v1), uniqueness of the constant prolongation gives its
invariance under automorphisms fixing the original field.
-/

namespace SectionConjecture.GeometricBaseChange

variable {k E M : Type} [Field k] [Field E] [Field M]
  [Algebra k E] [Algebra k M] [Algebra E M] [IsScalarTower k E M]

/-- An automorphism fixing the original field and preserving the enlarged constants
preserves a prolongation of a rational valuation that is trivial on those constants. -/
theorem mem_iff_mem_of_constant_auto (C : IntermediateField k M)
    (hgen : (algebraMap E M).fieldRange ⊔ C.toSubfield = ⊤)
    (V : ValuationSubring M) (hC : ∀ c : C, (c : M) ∈ V)
    (hres : ∀ x : E, algebraMap E M x ∈ V →
      ∃ a : k, algebraMap E M x - algebraMap k M a ∈ V.nonunits)
    (σ : M ≃ₐ[E] M) (hσ : ∀ c : C, σ (c : M) ∈ C) :
    ∀ x : M, σ x ∈ V ↔ x ∈ V := by
  let e := algebraMap E M
  let W := V.comap e
  have hW : (V.valuation.comap e).valuationSubring = W := by
    ext x
    exact V.valuation_le_one_iff (e x)
  have hres' (x : E) (hx : x ∈ W) :
      ∃ a : k, W.valuation (x - algebraMap k E a) < 1 := by
    obtain ⟨a, ha⟩ := hres x hx
    refine ⟨a, ?_⟩
    rw [← hW]
    apply (Valuation.isEquiv_valuation_valuationSubring (V.valuation.comap e)).lt_one_iff_lt_one.mp
    change V.valuation (e (x - algebraMap k E a)) < 1
    rw [map_sub, ← IsScalarTower.algebraMap_apply k E M]
    exact V.mem_nonunits_iff.mp ha
  have hi : (algebraMap C M).comp (algebraMap k C) = e.comp (algebraMap k E) := by
    rw [← IsScalarTower.algebraMap_eq k C M, show e = algebraMap E M from rfl,
      ← IsScalarTower.algebraMap_eq k E M]
  have hσC (c : C) : algebraMap C M c ∈ V.comap σ.toRingHom :=
    hC ⟨σ (c : M), hσ c⟩
  have hσE (a : E) (_ : a ∈ (⊤ : Subfield E)) : e a ∈ V.comap σ.toRingHom ↔ a ∈ W := by
    change σ (algebraMap E M a) ∈ V ↔ algebraMap E M a ∈ V
    rw [σ.commutes]
  have hrange : (algebraMap C M).fieldRange = C.toSubfield := by
    change (C.val : C →+* M).fieldRange = C.toSubfield
    rw [← AlgHom.fieldRange_toSubfield, IntermediateField.fieldRange_val]
  intro x
  have hx : x ∈ (⊤ : Subfield E).map e ⊔ (algebraMap C M).fieldRange := by
    rw [← RingHom.fieldRange_eq_map, hrange]
    change x ∈ (algebraMap E M).fieldRange ⊔ C.toSubfield
    rw [hgen]
    exact Subfield.mem_top _
  exact mem_iff_mem_of_mem_sup (algebraMap k C) hi (fun a ↦ Subfield.mem_top (algebraMap k E a))
    hres' hσC hC hσE (fun _ _ ↦ Iff.rfl) hx

/-- Express the invariance criterion using generation by adjoining the constants. -/
theorem comap_eq_of_adjoin_constants (C : IntermediateField k M)
    (hgen : IntermediateField.adjoin E (C : Set M) = ⊤)
    (V : ValuationSubring M) (hC : ∀ c : C, (c : M) ∈ V)
    (hres : ∀ x : E, algebraMap E M x ∈ V →
      ∃ a : k, algebraMap E M x - algebraMap k M a ∈ V.nonunits)
    (σ : M ≃ₐ[E] M) (hσ : ∀ c : C, σ (c : M) ∈ C) :
    V.comap σ.toRingHom = V := by
  have hsup : (algebraMap E M).fieldRange ⊔ C.toSubfield = ⊤ := by
    have h := congrArg IntermediateField.toSubfield hgen
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_union,
      ← RingHom.coe_fieldRange, ← IntermediateField.coe_toSubfield, Subfield.closure_eq,
      Subfield.closure_eq] at h
    exact h
  ext x
  exact mem_iff_mem_of_constant_auto C hsup V hC hres σ hσ x

end SectionConjecture.GeometricBaseChange
