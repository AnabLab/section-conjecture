import Mathlib.GroupTheory.Coset.Card
import TauCeti.RepresentationTheory.Homological.ContCohomology.FiniteQuotient.AllDegreeColimit

/-! # Descending a vanishing test through a finite quotient -/

namespace SectionConjecture.Standard

open CategoryTheory TauCeti TauCeti.ContCohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M] [Finite M]

/-- Every class admits a finite quotient at which it can be tested for vanishing. If the
quotient map factors through a group whose cohomology in that degree vanishes for finite
coefficients of order dividing the original coefficient order, the class vanishes. -/
theorem exists_openNormalSubgroup_eq_zero_of_factor_through (n : ℕ)
    (x : continuousCohomology n (ofDiscreteModule ℤ G M)) :
    ∃ U : OpenNormalSubgroup G,
      ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
        (φ : G →ₜ* H) (ψ : H →ₜ* G ⧸ U.toSubgroup),
        (∀ g, ψ (φ g) = QuotientGroup.mk g) →
        (∀ (A : Type) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
          [DistribMulAction H A] [ContinuousSMul H A] [Finite A],
          Nat.card A ∣ Nat.card M → Subsingleton (continuousCohomology n
            (ofDiscreteModule ℤ H A))) →
        x = 0 := by
  obtain ⟨U, y, hy⟩ := exists_continuousFiniteQuotientComparisonApp_eq x
  refine ⟨U, ?_⟩
  intro H _ _ _ φ ψ h hvanish
  let Q := G ⧸ U.toSubgroup
  let B := FixedPoints.addSubgroup U.toSubgroup M
  let Y := ofDiscreteModule ℤ Q B
  let W := TopRep.res (ψ : H →* Q) Y
  let : DiscreteTopology W.V := inferInstanceAs (DiscreteTopology B)
  let : Finite W.V := inferInstanceAs (Finite B)
  let : DistribMulAction H W.V := TopRep.distribMulAction W
  have hW : IsSmoothDiscrete ℤ W :=
    IsSmoothDiscrete.res ψ.continuous (ofDiscreteModule_isSmoothDiscrete ℤ Q B)
  let : ContinuousSMul H W.V := hW.continuousSMul
  have : Subsingleton (continuousCohomology n W) := by
    rw [← ofDiscreteModule_eq_self W]
    exact hvanish W.V B.card_addSubgroup_dvd_card
  let q := ContinuousMonoidHom.quotientMk U.toSubgroup
  have hq : ψ.comp φ = q := ContinuousMonoidHom.ext h
  let b := ofDiscreteModulePair (q : G →* Q) B.subtype.toIntLinearMap
    (fun g m ↦ subtype_quotientMk_smul G M U.toSubgroup g m)
  let e : TopRep.res (φ : G →* H) W = TopRep.res (q : G →* Q) Y :=
    congrArg (fun t : G →ₜ* Q ↦ TopRep.res (t : G →* Q) Y) hq
  let f : TopRep.res (φ : G →* H) W ⟶ ofDiscreteModule ℤ G M := eqToHom e ≫ b
  have hcomp : ContinuousCohomology.map ψ (𝟙 W) n ≫ ContinuousCohomology.map φ f n =
      continuousFiniteQuotientComparisonApp G M U n := by
    have hid : (TopRep.resFunctor (φ : G →* H)).map (𝟙 W) ≫ f = f := by
      rw [(TopRep.resFunctor (φ : G →* H)).map_id, Category.id_comp]
    calc
      _ = ContinuousCohomology.map (ψ.comp φ)
          ((TopRep.resFunctor (φ : G →* H)).map (𝟙 W) ≫ f) n :=
        (ContinuousCohomology.map_comp ψ φ (𝟙 W) f n).symm
      _ = ContinuousCohomology.map (ψ.comp φ) f n :=
        congrArg (fun a : TopRep.res (φ : G →* H) W ⟶ ofDiscreteModule ℤ G M ↦
          ContinuousCohomology.map (ψ.comp φ) a n) hid
      _ = _ := by
        rw [continuousFiniteQuotientComparisonApp_eq_map]
        have hfb : HEq f b := eqToHom_comp_heq b e
        exact TauCeti.ContinuousCohomology.map_congr (X := Y)
          (Y := ofDiscreteModule ℤ G M) hq hfb n
  have he := ConcreteCategory.congr_hom hcomp y
  simp only [ConcreteCategory.comp_apply] at he
  rw [← hy, ← he]
  have hz : (ContinuousCohomology.map ψ (𝟙 W) n).hom y = 0 := Subsingleton.elim _ _
  rw [hz, map_zero]

end SectionConjecture.Standard
