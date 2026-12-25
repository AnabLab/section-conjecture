import SectionConjecture.Foundations.CohomologicalDimensionExtension
import SectionConjecture.Foundations.HochschildSerreEdge
import SectionConjecture.Standard.HochschildSerreCup
import TauCeti.RepresentationTheory.Homological.ContCohomology.ConnectingMapComparison
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Comparison
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.ConnectingMap
import TauCeti.RepresentationTheory.Homological.ContCohomology.DeltaNaturality

/-!
# Cup products of edge classes, by dimension shifting

Helpers for `SectionConjecture.Standard.cup_edge_eq_zero_of_cup_eq_zero`
(`Standard/HochschildSerreCupEdge.lean`).
-/

namespace SectionConjecture.Standard.HochschildSerreCupEdgeShift

open CategoryTheory TauCeti TauCeti.ContCohomology Foundations.HochschildSerre
  Standard.HochschildSerreCup

section DeltaCupRight

open _root_.ContinuousCohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {X A₁ B₁ C₁ A₂ B₂ C₂ : Type}
  [AddCommGroup X] [TopologicalSpace X] [DiscreteTopology X] [DistribMulAction G X]
  [AddCommGroup A₁] [TopologicalSpace A₁] [DiscreteTopology A₁] [DistribMulAction G A₁]
  [AddCommGroup B₁] [TopologicalSpace B₁] [DiscreteTopology B₁] [DistribMulAction G B₁]
  [ContinuousSMul G B₁]
  [AddCommGroup C₁] [TopologicalSpace C₁] [DiscreteTopology C₁] [DistribMulAction G C₁]
  [AddCommGroup A₂] [TopologicalSpace A₂] [DiscreteTopology A₂] [DistribMulAction G A₂]
  [AddCommGroup B₂] [TopologicalSpace B₂] [DiscreteTopology B₂] [DistribMulAction G B₂]
  [ContinuousSMul G B₂]
  [AddCommGroup C₂] [TopologicalSpace C₂] [DiscreteTopology C₂] [DistribMulAction G C₂]
  (S₁ : DiscreteShortExact G A₁ B₁ C₁) (S₂ : DiscreteShortExact G A₂ B₂ C₂)
  (PA : TopPairing (ofDiscreteModule ℤ G X) (ofDiscreteModule ℤ G A₁) (ofDiscreteModule ℤ G A₂))
  (PB : TopPairing (ofDiscreteModule ℤ G X) (ofDiscreteModule ℤ G B₁) (ofDiscreteModule ℤ G B₂))
  (PC : TopPairing (ofDiscreteModule ℤ G X) (ofDiscreteModule ℤ G C₁) (ofDiscreteModule ℤ G C₂))

/-- **Connecting maps and cup products in the second variable** (NSW (1.4.3)), in bidegree
`(1, 1)`. Let `0 → A₁ → B₁ → C₁ → 0` and `0 → A₂ → B₂ → C₂ → 0` be short exact sequences of
discrete `G`-modules, with pairings `X × A₁ → A₂`, `X × B₁ → B₂` and `X × C₁ → C₂` compatible
with the maps of the sequences. Then `δ (x ⌣ y) = -(x ⌣ δ y)` for `x ∈ H¹(G, X)` and
`y ∈ H¹(G, C₁)`. On cochains: lift a cocycle `z` representing `y` to `ℓ`; then `u ⌣ ℓ` lifts
`u ⌣ z`, and `d (u ⌣ ℓ) = -(u ⌣ d ℓ)` by the Leibniz rule. -/
theorem delta_cup_one_one_right (hincl : ∀ x a, S₂.incl (PA.bil x a) = PB.bil x (S₁.incl a))
    (hproj : ∀ x b, S₂.proj (PB.bil x b) = PC.bil x (S₁.proj b))
    (x : continuousCohomology 1 (ofDiscreteModule ℤ G X))
    (y : continuousCohomology 1 (ofDiscreteModule ℤ G C₁)) :
    S₂.delta 2 (PC.cup 1 1 x y) = -PA.cup 1 2 x (S₁.delta 1 y) := by
  obtain ⟨u, rfl⟩ := (TopRep.homogeneousCochains (ofDiscreteModule ℤ G X)).homologyπ_surjective 1 x
  obtain ⟨z, rfl⟩ :=
    (TopRep.homogeneousCochains (ofDiscreteModule ℤ G C₁)).homologyπ_surjective 1 y
  -- lift `z` to a `B₁`-valued cochain `ℓ`
  obtain ⟨ℓ, hℓ⟩ := S₁.continuousCochainsShortExact_g_surjective 1
    ((TopRep.homogeneousCochains (ofDiscreteModule ℤ G C₁)).iCycles 1 z)
  -- `d ℓ` comes from an `A₁`-valued cocycle `a`
  have hgd : (S₁.continuousCochainsShortExact.g.f 2).hom
      ((S₁.continuousCochainsShortExact.X₂.d 1 2).hom ℓ) = 0 := by
    have h := ConcreteCategory.congr_hom (S₁.continuousCochainsShortExact.g.comm 1 2) ℓ
    simp only [ConcreteCategory.comp_apply] at h
    rw [← h, hℓ]
    exact (TopRep.homogeneousCochains (ofDiscreteModule ℤ G C₁)).d_iCycles_apply 2 z
  obtain ⟨a, ha⟩ := (S₁.continuousCochainsShortExact_exact 2 _).1 hgd
  have hda : (S₁.continuousCochainsShortExact.X₁.d 2 3).hom a = 0 := by
    apply S₁.continuousCochainsShortExact_f_injective 3
    have h := ConcreteCategory.congr_hom (S₁.continuousCochainsShortExact.f.comm 2 3) a
    simp only [ConcreteCategory.comp_apply] at h
    rw [map_zero, ← h, ha]
    have h2 := ConcreteCategory.congr_hom (S₁.continuousCochainsShortExact.X₂.d_comp_d 1 2 3) ℓ
    simpa only [ConcreteCategory.comp_apply, TopModuleCat.hom_zero_apply] using h2
  let zA : cocycles (ofDiscreteModule ℤ G A₁) 2 :=
    (TopRep.homogeneousCochains (ofDiscreteModule ℤ G A₁)).cyclesMkOfEq a 3
      (CochainComplex.next ℕ 2) hda
  have hzA : (TopRep.homogeneousCochains (ofDiscreteModule ℤ G A₁)).iCycles 2 zA = a :=
    HomologicalComplex.iCycles_cyclesMkOfEq _ _ _ _ _
  have hδ₁ : S₁.delta 1 (π (ofDiscreteModule ℤ G C₁) 1 z) = π (ofDiscreteModule ℤ G A₁) 2 zA :=
    S₁.delta_apply 1 z ℓ hℓ zA (by rw [hzA]; exact ha)
  have hid (v : (TopRep.homogeneousCochains (ofDiscreteModule ℤ G X)).X 1) :
      ((cochainsMap (ContinuousMonoidHom.id G) (𝟙 (ofDiscreteModule ℤ G X))).f 1).hom v = v := by
    rw [cochainsMap_id]; rfl
  set uc := (TopRep.homogeneousCochains (ofDiscreteModule ℤ G X)).iCycles 1 u with huc
  -- the connecting map of `S₂` on `u ⌣ z`, lifted to `u ⌣ ℓ`
  have hx₂ : (S₂.continuousCochainsShortExact.g.f 2).hom (PB.cupCochain 1 1 uc ℓ) =
      (TopRep.homogeneousCochains (ofDiscreteModule ℤ G C₂)).iCycles (1 + 1)
        (PC.cupCocycles 1 1 u z) := by
    rw [TopPairing.iCycles_cupCocycles]
    have := PB.cupCochain_cochainsMap PC (ContinuousMonoidHom.id G) (𝟙 _)
      S₁.toShortComplex.g S₂.toShortComplex.g hproj 1 1 uc ℓ
    exact this.trans (congrArg₂
      (fun (v : (TopRep.homogeneousCochains (ofDiscreteModule ℤ G X)).X 1)
        (w : (TopRep.homogeneousCochains (ofDiscreteModule ℤ G C₁)).X 1) ↦ PC.cupCochain 1 1 v w)
      (hid _) hℓ)
  have hx₁ : (S₂.continuousCochainsShortExact.f.f (2 + 1)).hom
      ((TopRep.homogeneousCochains (ofDiscreteModule ℤ G A₂)).iCycles (1 + 2)
        (-PA.cupCocycles 1 2 u zA)) =
      (S₂.continuousCochainsShortExact.X₂.d 2 (2 + 1)).hom (PB.cupCochain 1 1 uc ℓ) := by
    rw [map_neg]
    erw [map_neg]
    rw [TopPairing.iCycles_cupCocycles, hzA]
    have := PA.cupCochain_cochainsMap PB (ContinuousMonoidHom.id G) (𝟙 _)
      S₁.toShortComplex.f S₂.toShortComplex.f hincl 1 2 uc a
    have hl := PB.cupCochain_leibniz 1 1 uc
      (@id ((TopRep.homogeneousCochains (ofDiscreteModule ℤ G B₁)).X 1) ℓ)
    rw [huc, (TopRep.homogeneousCochains (ofDiscreteModule ℤ G X)).d_iCycles_apply,
      map_zero, LinearMap.zero_apply, map_zero, zero_add, pow_one, neg_one_smul] at hl
    refine Eq.trans (congrArg Neg.neg this) (Eq.trans ?_ hl.symm)
    refine congrArg Neg.neg ?_
    exact congrArg₂
      (fun (v : (TopRep.homogeneousCochains (ofDiscreteModule ℤ G X)).X 1)
        (w : (TopRep.homogeneousCochains (ofDiscreteModule ℤ G B₁)).X 2) ↦ PB.cupCochain 1 2 v w)
      (hid _) ha
  rw [TopPairing.cup_π, hδ₁, TopPairing.cup_π, ← map_neg]
  exact S₂.delta_apply 2 (PC.cupCocycles 1 1 u z) _ hx₂ (-PA.cupCocycles 1 2 u zA) hx₁

end DeltaCupRight

section RightPairings

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {X Y Z : Type} [AddCommGroup X] [TopologicalSpace X] [DiscreteTopology X]
  [DistribMulAction G X] [ContinuousSMul G X]
  [AddCommGroup Y] [TopologicalSpace Y] [DiscreteTopology Y] [DistribMulAction G Y]
  [ContinuousSMul G Y]
  [AddCommGroup Z] [TopologicalSpace Z] [DiscreteTopology Z] [DistribMulAction G Z]
  [ContinuousSMul G Z]
  (P : TopPairing (ofDiscreteModule ℤ G X) (ofDiscreteModule ℤ G Y) (ofDiscreteModule ℤ G Z))

/-- The pairing `X × Coind_1^G Y → Coind_1^G Z`, `(x, f) ↦ (g ↦ P (g • x) (f g))`: the
coinduced pairing in the second variable. -/
def rightCoindPairing : TopPairing (ofDiscreteModule ℤ G X)
    (ofDiscreteModule ℤ G (DiscreteCoind G ⊥ Y)) (ofDiscreteModule ℤ G (DiscreteCoind G ⊥ Z)) :=
  ofDiscreteModulePairing (coindPairingHom P.flip).flip fun g x f ↦
    coindPairingHom_smul P.flip g f x

/-- The pairing `X × (Coind_1^G Y ⧸ Y) → Coind_1^G Z ⧸ Z` induced by `rightCoindPairing`. -/
def rightQuotPairing : TopPairing (ofDiscreteModule ℤ G X)
    (ofDiscreteModule ℤ G (CoindQuotient G ⊥ Y)) (ofDiscreteModule ℤ G (CoindQuotient G ⊥ Z)) :=
  ofDiscreteModulePairing (quotPairingHom P.flip).flip fun g x f ↦
    quotPairingHom_smul P.flip g f x

/-- `rightCoindPairing P` extends `P` along the embeddings into `Coind_1^G`. -/
theorem rightCoindPairing_unit (x : X) (y : Y) :
    DiscreteCoind.unit G ⊥ Z (P.bil x y) =
      (rightCoindPairing P).bil x (DiscreteCoind.unit G ⊥ Y y) :=
  (coindPairingHom_unit P.flip y x).symm

/-- `rightQuotPairing P` is induced by `rightCoindPairing P`. -/
theorem rightQuotPairing_mk (x : X) (f : DiscreteCoind G ⊥ Y) :
    CoindQuotient.mk G ⊥ Z ((rightCoindPairing P).bil x f) =
      (rightQuotPairing P).bil x (CoindQuotient.mk G ⊥ Y f) :=
  rfl

end RightPairings

section DoubleShift

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {A B C : Type} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
  [DistribMulAction G A] [ContinuousSMul G A]
  [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
  [ContinuousSMul G B]
  [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
  [ContinuousSMul G C]
  (μ : TopPairing (ofDiscreteModule ℤ G A) (ofDiscreteModule ℤ G B) (ofDiscreteModule ℤ G C))

/-- The pairing `A' × B' → C''` of the twice shifted modules, `A' = Coind_1^G A ⧸ A`,
`B' = Coind_1^G B ⧸ B`, `C' = Coind_1^G C ⧸ C` and `C'' = Coind_1^G C' ⧸ C'`. -/
def shiftPairing : TopPairing (ofDiscreteModule ℤ G (CoindQuotient G ⊥ A))
    (ofDiscreteModule ℤ G (CoindQuotient G ⊥ B))
    (ofDiscreteModule ℤ G (CoindQuotient G ⊥ (CoindQuotient G ⊥ C))) :=
  rightQuotPairing (quotPairing μ)

/-- **The cup product of two shifted classes.** For `x' ∈ H¹(G, A')` and `y' ∈ H¹(G, B')`,
`δ x' ⌣ δ y' = -δ (δ (x' ⌣ y'))` in `H⁴(G, C)`. -/
theorem cup_delta_delta (x' : continuousCohomology 1 (ofDiscreteModule ℤ G (CoindQuotient G ⊥ A)))
    (y' : continuousCohomology 1 (ofDiscreteModule ℤ G (CoindQuotient G ⊥ B))) :
    μ.cup 2 2 ((coindShortExact G ⊥ A).delta 1 x') ((coindShortExact G ⊥ B).delta 1 y') =
      -(coindShortExact G ⊥ C).delta 3
        ((coindShortExact G ⊥ (CoindQuotient G ⊥ C)).delta 2
          ((shiftPairing μ).cup 1 1 x' y')) := by
  rw [← delta_cup_one_two (coindShortExact G ⊥ A) (coindShortExact G ⊥ C) μ
    (coindPairing μ) (quotPairing μ) (fun a y ↦ (coindPairingHom_unit μ a y).symm)
    (fun _ _ ↦ rfl)]
  rw [delta_cup_one_one_right (coindShortExact G ⊥ B) (coindShortExact G ⊥ (CoindQuotient G ⊥ C))
    (quotPairing μ) (rightCoindPairing (quotPairing μ)) (shiftPairing μ)
    (rightCoindPairing_unit (quotPairing μ)) (rightQuotPairing_mk (quotPairing μ)), map_neg,
    neg_neg]

end DoubleShift

end SectionConjecture.Standard.HochschildSerreCupEdgeShift
