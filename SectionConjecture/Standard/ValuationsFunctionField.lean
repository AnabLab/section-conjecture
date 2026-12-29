import SectionConjecture.Standard.ValuationsFunctionFieldDensity
import SectionConjecture.Standard.ValuationsFunctionFieldResidue

/-!
# Restricting valuations to the function field over a strictly henselian subfield

Let `E` be a finite extension of `ℚ_p` in `ℂ_p`, `T ⊇ E` a strictly henselian, discretely valued
algebraic extension with the values of `E`, and `F_E ⊆ F_T ⊆ F` fields over `E ⊆ T ⊆ ℂ_p` such
that `F_E` and `T` generate `F_T`, and `F_T` generates `F` over `ℂ_p`. For valuations `w` of `F`
over `𝒪_{ℂ_p}` defined over `E` (`IsDefinedOver`), this file deduces from
`ValuationsFunctionFieldDensity.lean` that

* the values of `w` on `F_T` are values of `T` (`exists_valuation_comap_eq`), and
* `w` is determined by its restriction to `F_T` (`eq_of_comap_eq`).

They are parts of `SectionConjecture.Standard.valuations_functionField` (#2498); the residue
fields are treated in `ValuationsFunctionFieldResidue.lean`.
-/

noncomputable section

open IsLocalRing SectionConjecture.CpExt

namespace SectionConjecture.Standard.ValuationsFunctionField

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k ℂ_[p]]
  {E : IntermediateField k ℂ_[p]} {F : Type} [Field F] [Algebra ℂ_[p] F]
  {FE : Type} [Field FE] [Algebra E FE] [Algebra FE F] [IsScalarTower E FE F]
  (T : IntermediateField k ℂ_[p]) [Algebra E T] [IsScalarTower E T ℂ_[p]]
  [IsDiscreteValuationRing (intSubring p T)]
  {FT : Type} [Field FT] [Algebra T FT] [Algebra FT F] [IsScalarTower T FT F]
  (hF : Algebra.trdeg ℂ_[p] F = 1)
  (hFT : Set.range (algebraMap FT F) =
    (Subfield.closure (Set.range (algebraMap FE F) ∪ Set.range (algebraMap T F)) : Set F))
  {w : ValuationSubring F} (hw : w.comap (algebraMap ℂ_[p] F) = PadicComplexInt p)
  (hκ : letI := residueAlgebra hw
    TauCeti.IsFunctionField (ResidueField (PadicComplexInt p)) (ResidueField w))
  (hE : ∀ x : FE, x ≠ 0 → ∃ c : E,
    w.valuation (algebraMap FE F x) = w.valuation (algebraMap E F c))

omit [IsDiscreteValuationRing (intSubring p T)] in
include T in
/-- `E ⊆ T` inside `ℂ_p`. -/
theorem coe_mem_of_isScalarTower (c : E) : (c : ℂ_[p]) ∈ T := by
  have h : ((algebraMap E T c : T) : ℂ_[p]) = c :=
    (IsScalarTower.algebraMap_apply E T ℂ_[p] c).symm
  exact h ▸ (algebraMap E T c).2

include hF hFT hw hκ hE in
/-- **No new ramification**: the values of `w` on `F_T` are values of `T`. -/
theorem exists_valuation_comap_eq {x : FT} (hx : x ≠ 0) :
    ∃ c : T, (w.comap (algebraMap FT F)).valuation x =
      (w.comap (algebraMap FT F)).valuation (algebraMap T FT c) := by
  have h₁ (y : F) (hy : y ∈ (algebraMap FE F).fieldRange) (hy0 : y ≠ 0) :
      ∃ c ∈ T, algebraMap ℂ_[p] F c ∈ (algebraMap FE F).fieldRange ∧
        w.valuation y = w.valuation (algebraMap ℂ_[p] F c) := by
    obtain ⟨y, rfl⟩ := hy
    obtain ⟨c, hc⟩ := hE y (by rintro rfl; simp at hy0)
    exact ⟨c, coe_mem_of_isScalarTower T c,
      ⟨algebraMap E FE c, (IsScalarTower.algebraMap_apply E FE F c).symm⟩, hc⟩
  have h₂ : algebraMap FT F x ∈ Subfield.closure
      (((algebraMap FE F).fieldRange : Set F) ∪ T.toSubfield.map (algebraMap ℂ_[p] F)) := by
    have h : algebraMap FT F x ∈ (Subfield.closure
        (Set.range (algebraMap FE F) ∪ Set.range (algebraMap T F)) : Set F) := hFT ▸ ⟨x, rfl⟩
    refine Subfield.closure_mono (Set.union_subset_union ?_ ?_) h
    · rintro _ ⟨y, rfl⟩
      exact ⟨y, rfl⟩
    · rintro _ ⟨t, rfl⟩
      exact ⟨t, t.2, rfl⟩
  obtain ⟨c, hc, h⟩ := exists_valuation_eq T hF hw hκ _ h₁ h₂ (by simpa using hx)
  refine ⟨⟨c, hc⟩, (valuation_comap_eq_iff w _).mpr ?_⟩
  rw [h, ← IsScalarTower.algebraMap_apply T FT F]
  rfl

variable [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [IsScalarTower ℚ_[p] k ℂ_[p]]
  [FiniteDimensional k E] [HenselianLocalRing (intSubring p T)]
  (hsc : IsSepClosed (ResidueField (intSubring p T)))
  (hun : ∀ t : T, t ≠ 0 → ∃ c : E,
    (intSubring p T).valuation t = (intSubring p T).valuation (algebraMap E T c))
  (hgenT : IntermediateField.adjoin ℂ_[p] (Set.range (algebraMap FT F)) = ⊤)
  {w' : ValuationSubring F} (hw' : w'.comap (algebraMap ℂ_[p] F) = PadicComplexInt p)
  (hκ' : letI := residueAlgebra hw'
    TauCeti.IsFunctionField (ResidueField (PadicComplexInt p)) (ResidueField w'))

include hF hFT hw hκ hE hsc hun hgenT hw' hκ' in
/-- **`w` is determined by its restriction to `F_T`.** -/
theorem eq_of_comap_eq (h : w.comap (algebraMap FT F) = w'.comap (algebraMap FT F)) :
    w = w' := by
  have hTF (t : T) : algebraMap ℂ_[p] F t ∈ (algebraMap FT F).fieldRange :=
    ⟨algebraMap T FT t, (IsScalarTower.algebraMap_apply T FT F t).symm⟩
  have hET (c : E) : (c : ℂ_[p]) ∈ T := coe_mem_of_isScalarTower T c
  have : FiniteDimensional ℚ_[p] E := Module.Finite.trans k E
  let E₀ : IntermediateField ℚ_[p] ℂ_[p] := E.restrictScalars ℚ_[p]
  have : FiniteDimensional ℚ_[p] E₀ := this
  refine eq_of_restrict_eq hF hw hκ hw' (K := (algebraMap FT F).fieldRange) (E₀ := E₀)
    ?_ (fun z hz ↦ ?_) (fun c hc ↦ hTF ⟨c, hET ⟨c, hc⟩⟩) (fun x hx hx0 ↦ ?_) hκ' fun f ↦ ?_
  · rintro _ ⟨x, rfl⟩
    exact Iff.of_eq (congrArg (x ∈ ·) h)
  · exact hTF ⟨z, primeToPRootsOfUnity_subset T (exists_residue_eq T hsc) hz⟩
  · obtain ⟨x, rfl⟩ := hx
    have hx0' : x ≠ 0 := by rintro rfl; simp at hx0
    obtain ⟨t, ht⟩ := exists_valuation_comap_eq T hF hFT hw hκ hE hx0'
    rw [valuation_comap_eq_iff, ← IsScalarTower.algebraMap_apply T FT F] at ht
    have ht0 : t ≠ 0 := by
      rintro rfl
      rw [map_zero (algebraMap T F), map_zero, w.valuation.zero_iff] at ht
      exact hx0 ht
    obtain ⟨c, hc⟩ := hun t ht0
    refine ⟨c, c.2, ht.trans ?_⟩
    have hc' := (valuation_comap_eq_iff (PadicComplexInt p) (T.val : T →+* ℂ_[p])).mp hc
    have hc'' : ((algebraMap E T c : T) : ℂ_[p]) = c :=
      (IsScalarTower.algebraMap_apply E T ℂ_[p] c).symm
    change (PadicComplexInt p).valuation (t : ℂ_[p]) =
      (PadicComplexInt p).valuation ((algebraMap E T c : T) : ℂ_[p]) at hc'
    rw [hc'', ← hw, valuation_comap_eq_iff] at hc'
    exact hc'
  · have hf : f ∈ IntermediateField.adjoin ℂ_[p] (Set.range (algebraMap FT F)) :=
      hgenT ▸ IntermediateField.mem_top
    obtain ⟨y, hy, z, hz, hyz⟩ := IntermediateField.mem_adjoin_iff_div.mp hf
    have hle (y : F) (hy : y ∈ Algebra.adjoin ℂ_[p] (Set.range (algebraMap FT F))) :
        y ∈ Subring.closure (((algebraMap FT F).fieldRange : Set F) ∪
          Set.range (algebraMap ℂ_[p] F)) := by
      rw [← Subalgebra.mem_toSubring, Algebra.adjoin_eq_ring_closure] at hy
      rwa [RingHom.coe_fieldRange, Set.union_comm]
    exact ⟨y, hle y hy, z, hle z hz, hyz⟩

end SectionConjecture.Standard.ValuationsFunctionField
