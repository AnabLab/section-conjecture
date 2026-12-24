import SectionConjecture.PartI.SplitNear.ReductionFunctoriality
import SectionConjecture.PartI.SplitNear.ModelComparison
import SectionConjecture.Foundations.IntSubringDVR
import SectionConjecture.Standard.SplitPlace

/-!
# Comparing reduction kernels over a common extension

Draft §4, `splitlocal.tex`, lines 344–356. Compare the two embeddings of the field
of definition in a common discretely valued extension. Transport the point along
one embedding and compute its reduction using a model obtained along the other.
-/

noncomputable section

namespace SectionConjecture.SplitLocal

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open CpExt

/-- Compare the original model and any good model of the same abelian variety
over the larger field. This uses the extension property in both directions. -/
theorem reductionMod_tower {k E L Ω : Type} [Field k] [Field E] [Field L] [Field Ω]
    [Algebra k E] [Algebra k L] [Algebra k Ω] [Algebra E L] [Algebra E Ω] [Algebra L Ω]
    [IsScalarTower k E L] [IsScalarTower k E Ω] [IsScalarTower E L Ω] [IsScalarTower k L Ω]
    {O : ValuationSubring E} {V : ValuationSubring L} {W : ValuationSubring Ω}
    [IsDiscreteValuationRing V] (B : SAV.AbVar k) (𝒜 : (B.baseChange E).GoodModel O)
    (hV : V.comap (algebraMap E L) = O) (hW : W.comap (algebraMap L Ω) = V)
    (hO : W.comap (algebraMap E Ω) = O) :
    Nonempty ((B.baseChange L).GoodModel V) ∧
    ∀ (ℬ : (B.baseChange L).GoodModel V) (I : Ideal W) (x : B.Point Ω),
      ℬ.reductionMod hW I ((AV.baseChangePointEquiv (k := L) B Ω).symm x) = 0 ↔
      𝒜.reductionMod hO I ((AV.baseChangePointEquiv (k := E) B Ω).symm x) = 0 := by
  obtain ⟨e, he, heP⟩ := exists_towerIso_point B E L Ω
  obtain ⟨ℭ, hℭ⟩ := exists_goodModel_baseChange_reductionMod_eq_zero_iff 𝒜 hV hW hO
  let ℬ₀ : (B.baseChange L).GoodModel V :=
    { sch := ℭ.sch
      generic := ℭ.generic ≪≫ e
      isMonHom_generic := show IsMonHom (ℭ.generic.hom ≫ e.hom) from inferInstance }
  refine ⟨⟨ℬ₀⟩, ?_⟩
  intro ℬ I x
  let y := (AV.baseChangePointEquiv (k := E) B Ω).symm x
  have hexy := heP y
  dsimp only [y] at hexy
  rw [AddEquiv.apply_symm_apply] at hexy
  rw [← hℭ]
  refine ⟨reductionMod_eq_zero_of_hom ℬ ℭ hW I e.inv _ _ ?_,
    reductionMod_eq_zero_of_hom ℭ ℬ hW I e.hom _ _ hexy⟩
  rw [← hexy, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Transport a point to a larger field of definition, allowing the embedding of the
coefficient field to change. The two maps from `E` to `Ω'` must agree. -/
theorem reductionMod_transfer {k E L Ω Ω' : Type} [Field k] [Field E] [Field L]
    [Field Ω] [Field Ω'] [Algebra k E] [Algebra k L] [Algebra k Ω] [Algebra k Ω']
    [Algebra E Ω] [Algebra L Ω'] [IsScalarTower k E Ω] [IsScalarTower k L Ω']
    {O : ValuationSubring E} {V : ValuationSubring L} {W : ValuationSubring Ω}
    {W' : ValuationSubring Ω'} [IsDiscreteValuationRing V]
    (B : SAV.AbVar k) (𝒜 : (B.baseChange E).GoodModel O) (ℬ : (B.baseChange L).GoodModel V)
    (hO : W.comap (algebraMap E Ω) = O) (hV : W'.comap (algebraMap L Ω') = V)
    (j : E →ₐ[k] L) (σ : Ω →ₐ[k] Ω') (hσ : ∀ x, σ x ∈ W' ↔ x ∈ W)
    (hj : ∀ x, algebraMap L Ω' (j x) = σ (algebraMap E Ω x)) (p n : ℕ)
    (x : (B.baseChange E).Point Ω)
    (hx : 𝒜.reductionMod hO (Ideal.span {(p : W) ^ n}) x = 0) :
    ℬ.reductionMod hV (Ideal.span {(p : W') ^ n})
      ((AV.baseChangePointEquiv (k := L) B Ω').symm
        (B.map σ (AV.baseChangePointEquiv B Ω x))) = 0 := by
  let : Algebra E L := j.toAlgebra
  let : Algebra E Ω' := ((algebraMap L Ω').comp j.toRingHom).toAlgebra
  have : IsScalarTower k E L := IsScalarTower.of_algebraMap_eq fun t => (j.commutes t).symm
  have : IsScalarTower E L Ω' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k E Ω' := IsScalarTower.of_algebraMap_eq fun t => by
    rw [IsScalarTower.algebraMap_apply E L Ω', ← IsScalarTower.algebraMap_apply k E L,
      ← IsScalarTower.algebraMap_apply k L Ω']
  let τ : Ω →ₐ[E] Ω' := { σ.toRingHom with commutes' := fun t => (hj t).symm }
  have hO' : W'.comap (algebraMap E Ω') = O := by
    rw [← hO]
    ext t
    change algebraMap L Ω' (j t) ∈ W' ↔ algebraMap E Ω t ∈ W
    rw [hj, hσ]
  have hVO : V.comap (algebraMap E L) = O := by
    rw [← hV]
    exact hO'
  have ht := reductionMod_eq_zero_of_map 𝒜 hO hO' p n τ (fun z hz => (hσ z).2 hz) x hx
  have h := (reductionMod_tower B 𝒜 hVO hV hO').2 ℬ (Ideal.span {(p : W') ^ n})
    (AV.baseChangePointEquiv (k := E) B Ω' ((B.baseChange E).map τ x))
  rw [AddEquiv.symm_apply_apply, AV.baseChangePointEquiv_map] at h
  exact h.mpr ht

/-- The compositum of `E` and its conjugate has a discrete valuation ring and
receives both embeddings of `E` (draft §4, lines 344–356). -/
theorem exists_conjugate_overfield (p : ℕ) [Fact p.Prime] {k : Type} [Field k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [Algebra k ℂ_[p]] [IsScalarTower ℚ_[p] k ℂ_[p]]
    (E : IntermediateField k ℂ_[p]) (hE : FiniteDimensional k E) (σ : ℂ_[p] ≃ₐ[k] ℂ_[p]) :
    ∃ L : IntermediateField k ℂ_[p], IsDiscreteValuationRing (intSubring p L) ∧ E ≤ L ∧
      ∃ j : E →ₐ[k] L, ∀ x : E, (j x : ℂ_[p]) = σ (x : ℂ_[p]) := by
  let L := E ⊔ E.map σ.toAlgHom
  have hj : E.map σ.toAlgHom ≤ L := le_sup_right
  refine ⟨L, ?_, le_sup_left, (IntermediateField.inclusion hj).comp
    (E.equivMap σ.toAlgHom).toAlgHom, fun _ => rfl⟩
  have hL : FiniteDimensional ℚ_[p] L := Module.Finite.trans k L
  have : FiniteDimensional ℚ_[p] (L.restrictScalars ℚ_[p]) := hL
  apply isDiscreteValuationRing_intSubring (p := p) _ (L.restrictScalars ℚ_[p])
  intro x hx
  rw [Standard.norm_algebraMap_padic]
  exact ⟨_, Padic.norm_eq_zpow_neg_valuation hx⟩

end SectionConjecture.SplitLocal
