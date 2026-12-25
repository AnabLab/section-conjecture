import SectionConjecture.AbelianVarieties.GoodModelBaseChangeExtension
import SectionConjecture.Standard.PicardZeroReduction
import SectionConjecture.Standard.UnramifiedInertiaField

/-!
# Good reduction descends along unramified extensions

Let `O_E` be a discrete valuation ring of a field `E`, `T` an algebraic extension of `E` and `O_T`
a discrete valuation ring of `T` over `O_E` that is unramified: every value on `T^×` is a value on
`E^×`, and the residue extension is separable. An abelian variety over `E` with good reduction over
`O_T` has good reduction over `O_E` (`Standard.hasGoodReduction_of_unramified`). `O_E` need not be
henselian.
-/

noncomputable section

namespace SectionConjecture.Standard

open IsLocalRing TauCeti.AlgebraicGeometry

/-- **Good reduction descends along unramified extensions.** Let `O_E` be a discrete valuation
ring of `E`, `T` an algebraic extension of `E` and `O_T` a discrete valuation ring of `T` over
`O_E` that is unramified: every value on `T^×` is a value on `E^×`, and the residue extension is
separable. If `A_T` has good reduction over `O_T`, then `A` has good reduction over `O_E`.

Embed `T` into an algebraic closure `Ω` of `E`, with image `L`, and let `W` be a valuation ring
of `Ω` over `O_T`. The inertia group of `W` over `E` fixes `L`
(`fieldRange_le_fixedField_inertia_of_unramified`), so good reduction descends from `L`
(`hasGoodReduction_of_baseChange_le_fixedField`). -/
theorem hasGoodReduction_of_unramified {E T : Type} [Field E] [Field T] [Algebra E T]
    [Algebra.IsAlgebraic E T] {OE : ValuationSubring E} {OT : ValuationSubring T}
    [IsDiscreteValuationRing OE] [IsDiscreteValuationRing OT]
    (hT : OT.comap (algebraMap E T) = OE)
    (hun : ∀ t : T, t ≠ 0 → ∃ c : E, OT.valuation t = OT.valuation (algebraMap E T c))
    (hsep : letI := FundamentalInequality.residueAlgebra hT
      Algebra.IsSeparable (ResidueField OE) (ResidueField OT))
    {A : AbelianVariety E} (h : (ofTC (A.baseChange T)).HasGoodReduction OT) :
    (ofTC A).HasGoodReduction OE := by
  obtain ⟨𝒜T⟩ := h
  have : IsAlgClosure E (AlgebraicClosure T) := IsAlgClosure.ofAlgebraic E T _
  obtain ⟨W, hW⟩ := OAI.RingTheory.LogValuation.exists_subring_extension OT
    (algebraMap T (AlgebraicClosure T))
  have hWE : W.comap (algebraMap E (AlgebraicClosure T)) = OE := by
    rw [IsScalarTower.algebraMap_eq E T (AlgebraicClosure T), ← ValuationSubring.comap_comap, hW,
      hT]
  -- The image `L` of `T` in `Ω` is fixed by inertia.
  obtain ⟨L, ψ, hψ, hL⟩ : ∃ (L : IntermediateField E (AlgebraicClosure T)) (ψ : T ≃ₐ[E] L),
      (∀ x, (ψ x : AlgebraicClosure T) = algebraMap T (AlgebraicClosure T) x) ∧
        L ≤ IntermediateField.fixedField
          ((W.inertiaSubgroup E).map (W.decompositionSubgroup E).subtype) :=
    ⟨_, (IsScalarTower.toAlgHom E T (AlgebraicClosure T)).equivFieldRange, fun _ => rfl,
      fieldRange_le_fixedField_inertia_of_unramified hT hun hsep W hW⟩
  let _ : Algebra T L := (ψ : T →+* L).toAlgebra
  have : IsScalarTower E T L := IsScalarTower.of_algebraMap_eq fun x => (ψ.commutes x).symm
  -- `W ∩ L` is `ψ(O_T)`.
  have hOL : (W.comap (algebraMap L (AlgebraicClosure T))).comap (algebraMap T L) = OT := by
    rw [ValuationSubring.comap_comap, ← hW]
    exact congrArg W.comap (RingHom.ext hψ)
  have hmem (x : T) : x ∈ OT ↔ ψ x ∈ W.comap (algebraMap L (AlgebraicClosure T)) :=
    (congrArg (x ∈ ·) hOL.symm).to_iff
  let eO : OT ≃+* W.comap (algebraMap L (AlgebraicClosure T)) :=
    { toFun := fun x => ⟨ψ x, (hmem x).1 x.2⟩
      invFun := fun y => ⟨ψ.symm y, (hmem _).2 (by rw [ψ.apply_symm_apply]; exact y.2)⟩
      left_inv := fun x => Subtype.ext (ψ.symm_apply_apply x)
      right_inv := fun y => Subtype.ext (ψ.apply_symm_apply y)
      map_mul' := fun x y => Subtype.ext (map_mul ψ (x : T) y)
      map_add' := fun x y => Subtype.ext (map_add ψ (x : T) y) }
  have := IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing eO
  exact hasGoodReduction_of_baseChange_le_fixedField OE W hWE hL (ofTC A)
    ⟨(SAVGoodModel.baseChange 𝒜T (algebraMap T L) hOL _
      (SAVGoodModel.ofTCBaseChangeIso (A.baseChange T) L)).ofTCIso (avTowerIso T L A)⟩

end SectionConjecture.Standard
