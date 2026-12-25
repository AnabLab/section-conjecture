import SectionConjecture.Foundations.CohomologicalDimensionExtension
import SectionConjecture.Foundations.HochschildSerreEdge
import SectionConjecture.Standard.HochschildSerreCup
import TauCeti.RepresentationTheory.Homological.ContCohomology.ConnectingMapComparison
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Comparison
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.ConnectingMap
import TauCeti.RepresentationTheory.Homological.ContCohomology.DeltaNaturality

/-!
# Cup products of edge classes, by dimension shifting

This file proves `SectionConjecture.Standard.cup_edge_eq_zero_of_cup_eq_zero`
(`Standard/HochschildSerreCupEdge.lean`) without the Hochschild–Serre spectral sequence, as
`cup_edge_eq_zero`. Let `N` be a closed normal subgroup of a profinite group `G`, let
`μ : M × M' → M''` be a pairing of discrete `G`-modules, and let `x ∈ H²(G, M)`,
`y ∈ H²(G, M')` restrict to `0` on `N`. Write `M₁ = Coind_1^G M ⧸ M`, and so on.

* `x = δ x'` with `x' ∈ H¹(G, M₁)`; as `Coind_1^G M` is acyclic for `N`, `x'` restricts to `0`
  on `N`, so `x' = inf x₀` with `x₀ ∈ H¹(G ⧸ N, M₁ ^ N)`. The same holds for `y`.
* On cocycles, the edge class of `δ (inf x₀)` is the image of `x₀` under the connecting map
  `κ : M₁ ^ N → H¹(N, M)` (`edge_delta_inflation`).
* The pairing extends to `M₁ × M₁' → M''₂`, `M''₂ = Coind_1^G M''₁ ⧸ M''₁`, and
  `δ x' ⌣ δ y' = -δ δ (x' ⌣ y')` (`cup_delta_delta`, from `delta_cup_one_two` and its analogue
  in the second variable, `delta_cup_one_one_right`). Over `N`, `κ a ⌣ κ b = δ δ (a ⌣ b)`
  (`cup_delta_zero`).
* So `x ⌣ y = 0` gives `inf (x₀ ⌣ y₀) = 0` in `H²(G, M''₂)`, hence `x₀ ⌣ y₀` is a transgression
  from `H¹(N, M''₂) ≅ H³(N, M'') = 0`, and `x₀ ⌣ y₀ = 0`. The cup product of the edge classes is
  the image of `x₀ ⌣ y₀` under `τ ∘ δ δ`, which is equivariant (`doubleDelta_smul`).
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

/-- The pairing `A' × B' → C''` of the shifted modules, `A' = Coind_1^G A ⧸ A`,
`B' = Coind_1^G B ⧸ B`, `C' = Coind_1^G C ⧸ C` and `C'' = Coind_1^G C' ⧸ C'`. -/
def shiftPairingHom : CoindQuotient G ⊥ A →+ CoindQuotient G ⊥ B →+
    CoindQuotient G ⊥ (CoindQuotient G ⊥ C) :=
  (quotPairingHom (quotPairing μ).flip).flip

/-- `shiftPairingHom μ` is equivariant. -/
theorem shiftPairingHom_smul (g : G) (a : CoindQuotient G ⊥ A) (b : CoindQuotient G ⊥ B) :
    shiftPairingHom μ (g • a) (g • b) = g • shiftPairingHom μ a b :=
  quotPairingHom_smul (quotPairing μ).flip g b a

/-- `shiftPairingHom μ` as a coefficient pairing; it is `rightQuotPairing (quotPairing μ)`. -/
def shiftPairing : TopPairing (ofDiscreteModule ℤ G (CoindQuotient G ⊥ A))
    (ofDiscreteModule ℤ G (CoindQuotient G ⊥ B))
    (ofDiscreteModule ℤ G (CoindQuotient G ⊥ (CoindQuotient G ⊥ C))) :=
  ofDiscreteModulePairing (shiftPairingHom μ) (shiftPairingHom_smul μ)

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

section Comparison

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {A B C : Type} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
  [DistribMulAction G A] [ContinuousSMul G A]
  [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
  [ContinuousSMul G B]
  [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
  [ContinuousSMul G C]

/-- The canonical connecting map `H¹ → H²` is the explicit one, under the additive
comparisons. -/
theorem delta_one_explicit (S : DiscreteShortExact G A B C) (x : H1 G C) :
    S.delta 1 (explicitH1AddEquivContinuousCohomology G C x) =
      explicitH2AddEquivContinuousCohomology G A (S.explicitDelta1 x) := by
  have h := S.explicitIso_delta1 ((discreteH1Equiv G C).symm x)
  rw [explicitH1IsoContinuousCohomology_hom_apply, explicitH2IsoContinuousCohomology_hom_apply,
    AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply] at h
  exact h

end Comparison

section Edge

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {N : Subgroup G} [N.Normal]

variable (C : EdgeCoefficients G N)

/-- The connecting map `(Coind_1^G M ⧸ M) ^ N → H¹(N, M) ≃ V` of the dimension-shifting
sequence restricted to `N`. -/
noncomputable def edgeShift : FixedPoints.addSubgroup N (CoindQuotient G ⊥ C.M) →+ C.V :=
  C.e.toAddMonoidHom.comp ((explicitH1AddEquivContinuousCohomology N C.M).toAddMonoidHom.comp
    ((coindShortExact G ⊥ C.M).restrict N).explicitDelta0)

/-- The value of `edgeShift`. -/
theorem edgeShift_apply (m : FixedPoints.addSubgroup N (CoindQuotient G ⊥ C.M)) :
    edgeShift C m = C.e (explicitH1AddEquivContinuousCohomology N C.M
      (((coindShortExact G ⊥ C.M).restrict N).explicitDelta0 m)) := rfl

/-- `edgeShift` is equivariant: the connecting map commutes with conjugation. -/
theorem edgeShift_smul (g : G) (m : FixedPoints.addSubgroup N (CoindQuotient G ⊥ C.M)) :
    edgeShift C (g • m) = (g : G ⧸ N) • edgeShift C m := by
  set S := (coindShortExact G ⊥ C.M).restrict N
  have h := S.explicitDelta0_naturality S (N.inverseConjugationHom g)
    (DistribSMul.toAddMonoidHom C.M g) (DistribSMul.toAddMonoidHom _ g)
    (DistribSMul.toAddMonoidHom _ g) (inverseConjugationHom_smul N g)
    (inverseConjugationHom_smul N g)
    (fun a ↦ ((coindShortExact G ⊥ C.M).incl_equivariant g a).symm)
    (fun b ↦ ((coindShortExact G ⊥ C.M).proj_equivariant g b).symm) m (g • m) rfl
  rw [edgeShift_apply, edgeShift_apply, ← C.e_conj, conj_apply]
  exact congrArg (fun z ↦ C.e (explicitH1AddEquivContinuousCohomology N C.M z)) h.symm

/-- `edgeShift` as a map of `G ⧸ N`-modules. -/
noncomputable def edgeShiftHom :
    FixedPoints.addSubgroup N (CoindQuotient G ⊥ C.M) →+[G ⧸ N] C.V :=
  { edgeShift C with
    map_smul' := fun q m ↦ QuotientGroup.induction_on q fun g ↦ edgeShift_smul C g m }

/-- The coefficient map of `edgeShiftHom`. -/
noncomputable abbrev edgeShiftMap :
    ofDiscreteModule ℤ (G ⧸ N) (FixedPoints.addSubgroup N (CoindQuotient G ⊥ C.M)) ⟶
      ofDiscreteModule ℤ (G ⧸ N) C.V :=
  ofDiscreteModuleMap (edgeShiftHom C).toAddMonoidHom.toIntLinearMap
    fun q m ↦ map_smul (edgeShiftHom C) q m

/-- **The edge class of a shifted inflated class.** For `x₀ ∈ H¹(G ⧸ N, (Coind_1^G M ⧸ M) ^ N)`,
the edge class of `δ (inf x₀) ∈ H²(G, M)` is the image of `x₀` under `edgeShift`. On cocycles:
with a lift `L` of `Coind_1^G M ⧸ M` to `Coind_1^G M` with `L 0 = 0`, the cocycle `d (L ∘ x₀)`
is normalized along `N`, and its fiber cocycle at `g` is `n ↦ n • L (x₀ g) - L (x₀ g)`, which
represents `δ (x₀ g)`. -/
theorem edge_delta_inflation
    (x₀ : continuousCohomology 1
      (ofDiscreteModule ℤ (G ⧸ N) (FixedPoints.addSubgroup N (CoindQuotient G ⊥ C.M)))) :
    edge C ((coindShortExact G ⊥ C.M).delta 1 (inflation G (CoindQuotient G ⊥ C.M) N 1 x₀)) =
      ContinuousCohomology.coeffMap (edgeShiftMap C) 1 x₀ := by
  classical
  set S := coindShortExact G ⊥ C.M
  obtain ⟨φ, rfl⟩ := (explicitH1AddEquivContinuousCohomology _ _).surjective x₀
  induction φ using QuotientAddGroup.induction_on with
  | H φ =>
  rw [inflation_one_apply, explicitInfl1_mk, delta_one_explicit]
  set ψ := cocyclesMap1 (G ⧸ N) (FixedPoints.addSubgroup N (CoindQuotient G ⊥ C.M)) G
    (CoindQuotient G ⊥ C.M) (ContinuousMonoidHom.quotientMk N)
    (FixedPoints.addSubgroup N (CoindQuotient G ⊥ C.M)).subtype
    (continuous_fixedPoints_addSubgroup_subtype G (CoindQuotient G ⊥ C.M) N)
    (subtype_quotientMk_smul G (CoindQuotient G ⊥ C.M) N) φ with hψ_def
  have hψ (g : G) : (ψ : G → CoindQuotient G ⊥ C.M) g =
      ((φ : G ⧸ N → FixedPoints.addSubgroup N (CoindQuotient G ⊥ C.M)) g :
        CoindQuotient G ⊥ C.M) := rfl
  -- a lift `L` with `L 0 = 0`
  let L : CoindQuotient G ⊥ C.M → DiscreteCoind G ⊥ C.M := fun m ↦
    if m = 0 then 0 else Function.surjInv S.proj_surjective m
  have hL (m : CoindQuotient G ⊥ C.M) : S.proj (L m) = m := by
    by_cases hm : m = 0
    · simp [L, hm]
    · simp only [L, hm, ite_false]
      exact Function.surjInv_eq S.proj_surjective m
  have hL0 : L 0 = 0 := by simp [L]
  let e : G → DiscreteCoind G ⊥ C.M := fun g ↦ L ((ψ : G → CoindQuotient G ⊥ C.M) g)
  have hecont : Continuous e :=
    (continuous_of_discreteTopology (f := L)).comp (mem_Z1_iff.1 ψ.2).1
  have he (g : G) : S.proj (e g) = (ψ : G → CoindQuotient G ⊥ C.M) g := hL _
  obtain ⟨a, -, hai⟩ := S.exists_continuous_incl_comp_eq (X := G × G)
    (continuous_d1_apply hecont) (DiscreteShortExact.proj_d1_eq_zero he (mem_Z1_iff.1 ψ.2).2)
  have hai' (g h : G) : S.incl (a (g, h)) = g • e h - e (g * h) + e g := by
    rw [hai (g, h), d1_apply]
  have ha : a ∈ Z2 G C.M := S.mem_Z2_of_incl_comp_eq_d1 hecont hai'
  have hδ := S.explicitDelta1_apply ψ hecont he ha hai'
  simp only [QuotientAddGroup.mk'_apply] at hδ
  rw [hδ]
  -- `e` vanishes on `N` and is constant on the cosets of `N`
  have heN (n : N) : e n = 0 := by
    have h1 : ((n : G) : G ⧸ N) = 1 := (QuotientGroup.eq_one_iff _).2 n.2
    simp only [e, hψ, h1, map_one_of_mem_Z1 φ.2, ZeroMemClass.coe_zero, hL0]
  have hemul (g : G) (n : N) : e (g * n) = e g := by
    simp only [e, hψ, QuotientGroup.mk_mul_of_mem g n.2]
  have hemul' (n : N) (g : G) : e (n * g) = e g := by
    have h1 : ((n : G) : G ⧸ N) = 1 := (QuotientGroup.eq_one_iff _).2 n.2
    simp only [e, hψ, QuotientGroup.mk_mul, h1, one_mul]
  have h0 : IsNormalized N a := fun g n ↦ S.incl_injective (by
    rw [hai', heN, hemul, smul_zero, zero_sub, neg_add_cancel, map_zero])
  rw [show (⟨a, ha⟩ : Z2 G C.M) = ⟨a, ha⟩ from rfl]
  erw [edge_apply ⟨a, ha⟩ h0]
  rw [explicitH1AddEquivContinuousCohomology_coeffMap, explicitCoeff1_mk]
  congr 2
  refine Subtype.ext (funext fun q ↦ ?_)
  induction q using QuotientGroup.induction_on with
  | H g =>
  rw [edgeCocycle_apply]
  change C.e _ = edgeShift C ((φ : G ⧸ N → FixedPoints.addSubgroup N (CoindQuotient G ⊥ C.M)) g)
  rw [edgeShift_apply]
  congr 2
  rw [(S.restrict N).explicitDelta0_apply
    ((φ : G ⧸ N → FixedPoints.addSubgroup N (CoindQuotient G ⊥ C.M)) g) (b := e g) (he g)
    (fiberCocycle ha h0 g).2 fun n ↦ ?_]
  · rfl
  · change S.incl (a (n, g)) = (n : G) • e g - e g
    rw [hai', heN, hemul', add_zero]

end Edge

section Fiber

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  (N : Subgroup G) [N.Normal] [CompactSpace N]
  {A B C : Type} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
  [DistribMulAction G A] [ContinuousSMul G A]
  [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
  [ContinuousSMul G B]
  [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
  [ContinuousSMul G C]

variable (C) in
/-- The composite of the two connecting maps `(C'' ) ^ N → H¹(N, C') → H²(N, C)` of the
dimension-shifting sequences restricted to `N`, with `C' = Coind_1^G C ⧸ C` and
`C'' = Coind_1^G C' ⧸ C'`. -/
noncomputable def doubleDelta :
    FixedPoints.addSubgroup N (CoindQuotient G ⊥ (CoindQuotient G ⊥ C)) →+
      continuousCohomology 2 (ofDiscreteModule ℤ N C) :=
  (explicitH2AddEquivContinuousCohomology N C).toAddMonoidHom.comp
    ((((coindShortExact G ⊥ C).restrict N).explicitDelta1).comp
      ((coindShortExact G ⊥ (CoindQuotient G ⊥ C)).restrict N).explicitDelta0)

/-- `doubleDelta` commutes with conjugation. -/
theorem doubleDelta_smul (g : G)
    (z : FixedPoints.addSubgroup N (CoindQuotient G ⊥ (CoindQuotient G ⊥ C))) :
    doubleDelta N C (g • z) =
      _root_.ContinuousCohomology.map (N.inverseConjugationHom g)
        (ofDiscreteModulePair ((N.inverseConjugationHom g : N →ₜ* N) : N →* N)
          (DistribSMul.toAddMonoidHom C g).toIntLinearMap
          fun n m ↦ inverseConjugationHom_smul N g n m) 2 (doubleDelta N C z) := by
  set S₀ := (coindShortExact G ⊥ C).restrict N
  set S₁ := (coindShortExact G ⊥ (CoindQuotient G ⊥ C)).restrict N
  have h₁ := S₁.explicitDelta0_naturality S₁ (N.inverseConjugationHom g)
    (DistribSMul.toAddMonoidHom _ g) (DistribSMul.toAddMonoidHom _ g)
    (DistribSMul.toAddMonoidHom _ g) (inverseConjugationHom_smul N g)
    (inverseConjugationHom_smul N g)
    (fun a ↦ ((coindShortExact G ⊥ (CoindQuotient G ⊥ C)).incl_equivariant g a).symm)
    (fun b ↦ ((coindShortExact G ⊥ (CoindQuotient G ⊥ C)).proj_equivariant g b).symm) z
    (g • z) rfl
  have h₀ := S₀.explicitDelta1_naturality S₀ (N.inverseConjugationHom g)
    (DistribSMul.toAddMonoidHom _ g) (DistribSMul.toAddMonoidHom _ g)
    (DistribSMul.toAddMonoidHom _ g) (inverseConjugationHom_smul N g)
    (inverseConjugationHom_smul N g) (inverseConjugationHom_smul N g)
    (fun a ↦ ((coindShortExact G ⊥ C).incl_equivariant g a).symm)
    (fun b ↦ ((coindShortExact G ⊥ C).proj_equivariant g b).symm) (S₁.explicitDelta0 z)
  change explicitH2AddEquivContinuousCohomology N C (S₀.explicitDelta1 (S₁.explicitDelta0 (g • z)))
    = _root_.ContinuousCohomology.map (N.inverseConjugationHom g) _ 2
      (explicitH2AddEquivContinuousCohomology N C (S₀.explicitDelta1 (S₁.explicitDelta0 z)))
  rw [explicitH2AddEquivContinuousCohomology_map, h₀, h₁]

variable (μ : TopPairing (ofDiscreteModule ℤ G A) (ofDiscreteModule ℤ G B)
  (ofDiscreteModule ℤ G C))

omit [N.Normal] in
/-- **Cup products of two connecting maps over `N`.** For `a ∈ A' ^ N` and `b ∈ B' ^ N`,
`δ a ⌣ δ b = δ (δ (a ⌣ b))` in `H²(N, C)`, by the compatibility of the explicit connecting maps
with the explicit cup products in the first and in the second variable. -/
theorem cup_delta_zero (a : FixedPoints.addSubgroup N (CoindQuotient G ⊥ A))
    (b : FixedPoints.addSubgroup N (CoindQuotient G ⊥ B)) :
    (μ.res N.subtype).cup 1 1
        (explicitH1AddEquivContinuousCohomology N A
          (((coindShortExact G ⊥ A).restrict N).explicitDelta0 a))
        (explicitH1AddEquivContinuousCohomology N B
          (((coindShortExact G ⊥ B).restrict N).explicitDelta0 b)) =
      doubleDelta N C (fixedPointsPairing N (shiftPairingHom μ)
        (fun n ↦ shiftPairingHom_smul μ n) a b) := by
  refine (explicitAddEquiv_cup11 N A B C (pairingHom μ)
    (fun (n : N) a b ↦ pairingHom_smul μ (n : G) a b) _ _).trans ?_
  rw [← explicitDelta1_explicitCup01_left ((coindShortExact G ⊥ A).restrict N)
    ((coindShortExact G ⊥ C).restrict N) (coindPairingHom μ) (pairingHom μ) (quotPairingHom μ)
    continuous_of_discreteTopology continuous_of_discreteTopology continuous_of_discreteTopology
    (fun n ↦ coindPairingHom_smul μ n) (fun n ↦ pairingHom_smul μ n)
    (fun n ↦ quotPairingHom_smul μ n) (fun a b ↦ coindPairingHom_unit μ a b)
    (fun _ _ ↦ rfl)]
  rw [← explicitDelta0_explicitCup00_right ((coindShortExact G ⊥ B).restrict N)
    ((coindShortExact G ⊥ (CoindQuotient G ⊥ C)).restrict N)
    (coindPairingHom (quotPairing μ).flip).flip (quotPairingHom μ) (shiftPairingHom μ)
    continuous_of_discreteTopology
    (fun n a f ↦ coindPairingHom_smul (quotPairing μ).flip n f a)
    (fun n ↦ quotPairingHom_smul μ n) (fun n ↦ shiftPairingHom_smul μ n)
    (fun a b ↦ coindPairingHom_unit (quotPairing μ).flip b a) (fun _ _ ↦ rfl)]
  rfl

end Fiber

section Vanishing

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]

omit [TotallyDisconnectedSpace G] in
/-- The connecting map of the dimension-shifting sequence is injective in positive degrees. -/
theorem coindShortExact_delta_injective (M : Type) [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction G M] [ContinuousSMul G M] (i : ℕ) (hi : 0 < i) :
    Function.Injective ((coindShortExact G ⊥ M).delta i) := by
  intro a b h
  have h' := congrArg (dimensionShiftIso G M i hi).hom h
  rwa [← dimensionShiftIso_inv G M i hi, Iso.inv_hom_id_apply, Iso.inv_hom_id_apply] at h'

variable {N : Subgroup G} [N.Normal]

/-- **The theorem of `Standard/HochschildSerreCupEdge.lean`**, with the action of `G` on
`H²(N, M'')` written out. See `SectionConjecture.Standard.cup_edge_eq_zero_of_cup_eq_zero`. -/
theorem cup_edge_eq_zero (hN : IsClosed (N : Set G)) (p : ℕ)
    (hcd : CohomologicalDimensionLE.{0} p N 2) (C C' : EdgeCoefficients G N) {M'' : Type}
    [AddCommGroup M''] [TopologicalSpace M''] [DiscreteTopology M''] [DistribMulAction G M'']
    [ContinuousSMul G M''] (hM'' : IsPPrimaryTorsion p M'')
    (μ : TopPairing (ofDiscreteModule ℤ G C.M) (ofDiscreteModule ℤ G C'.M)
      (ofDiscreteModule ℤ G M''))
    {W : Type} [AddCommGroup W] [TopologicalSpace W] [DiscreteTopology W]
    [DistribMulAction (G ⧸ N) W] [ContinuousSMul (G ⧸ N) W]
    (τ : continuousCohomology 2 (ofDiscreteModule ℤ N M'') →+ W)
    (hτ : ∀ (g : G) z, τ (_root_.ContinuousCohomology.map (N.inverseConjugationHom g)
      (ofDiscreteModulePair ((N.inverseConjugationHom g : N →ₜ* N) : N →* N)
        (DistribSMul.toAddMonoidHom M'' g).toIntLinearMap
        fun n m ↦ inverseConjugationHom_smul N g n m) 2 z) = (g : G ⧸ N) • τ z)
    (β : TopPairing (ofDiscreteModule ℤ (G ⧸ N) C.V) (ofDiscreteModule ℤ (G ⧸ N) C'.V)
      (ofDiscreteModule ℤ (G ⧸ N) W))
    (hβ : ∀ a b, β.bil (C.e a) (C'.e b) = τ ((μ.res N.subtype).cup 1 1 a b))
    {x : continuousCohomology 2 (ofDiscreteModule ℤ G C.M)}
    {y : continuousCohomology 2 (ofDiscreteModule ℤ G C'.M)}
    (hx : restriction G C.M N 2 x = 0) (hy : restriction G C'.M N 2 y = 0)
    (hxy : μ.cup 2 2 x y = 0) :
    β.cup 1 1 (edge C x) (edge C' y) = 0 := by
  have : CompactSpace N := isCompact_iff_compactSpace.mp hN.isCompact
  -- shift `x` and `y`: `x = δ x'`, `y = δ y'`, with `x' = inf x₀` and `y' = inf y₀`
  obtain ⟨x', rfl⟩ :=
    ((coindShortExact G ⊥ C.M).longExact_exact₁ 1 x).1 (Subsingleton.elim _ _)
  obtain ⟨y', rfl⟩ :=
    ((coindShortExact G ⊥ C'.M).longExact_exact₁ 1 y).1 (Subsingleton.elim _ _)
  obtain ⟨x₀, rfl⟩ := (restriction_one_eq_zero_iff G _ N x').1
    (restriction_eq_zero_of_restriction_delta_eq_zero N hN x' hx)
  obtain ⟨y₀, rfl⟩ := (restriction_one_eq_zero_iff G _ N y').1
    (restriction_eq_zero_of_restriction_delta_eq_zero N hN y' hy)
  -- the cup product `x₀ ⌣ y₀` vanishes
  set P := fixedPairing N (shiftPairingHom μ) (shiftPairingHom_smul μ)
  have hz : P.cup 1 1 x₀ y₀ = 0 := by
    rw [cup_delta_delta, neg_eq_zero] at hxy
    have hinf := cup_inflation N (shiftPairingHom μ) (shiftPairingHom_smul μ) 1 1 x₀ y₀
    change (shiftPairing μ).cup 1 1 _ _ = _ at hinf
    rw [hinf] at hxy
    have h0 := coindShortExact_delta_injective _ 2 (by norm_num)
      (coindShortExact_delta_injective _ 3 (by norm_num) (hxy.trans (map_zero _).symm) |>.trans
        (map_zero _).symm)
    obtain ⟨t, ht⟩ := (inflation_two_eq_zero_iff G _ N hN _).1 h0
    -- `H¹(N, C'') = 0`, as `H³(N, M'') = 0`
    have h3 : Subsingleton (continuousCohomology (1 + 2) (ofDiscreteModule ℤ N M'')) :=
      hcd M'' hM'' 3 (by norm_num)
    have h2 : Subsingleton (continuousCohomology (0 + 2)
        (ofDiscreteModule ℤ N (CoindQuotient G ⊥ M''))) :=
      Foundations.subsingleton_restrict_coindQuotient N hN 1
    have h1 : Subsingleton (continuousCohomology (0 + 1)
        (ofDiscreteModule ℤ N (CoindQuotient G ⊥ (CoindQuotient G ⊥ M'')))) :=
      Foundations.subsingleton_restrict_coindQuotient N hN 0
    have ht0 : t = 0 := Subtype.ext (Subsingleton.elim (α := continuousCohomology (0 + 1)
      (ofDiscreteModule ℤ N (CoindQuotient G ⊥ (CoindQuotient G ⊥ M'')))) _ _)
    rw [← ht, ht0, map_zero]
  -- the coefficient map `θ = τ ∘ δ ∘ δ`
  let θ : FixedPoints.addSubgroup N (CoindQuotient G ⊥ (CoindQuotient G ⊥ M'')) →+[G ⧸ N] W :=
    { τ.comp (doubleDelta N M'') with
      map_smul' := fun q z ↦ QuotientGroup.induction_on q fun g ↦ by
        change τ (doubleDelta N M'' (g • z)) = (g : G ⧸ N) • τ (doubleDelta N M'' z)
        rw [doubleDelta_smul, hτ] }
  rw [edge_delta_inflation, edge_delta_inflation,
    ← TopPairing.cup_coeffMap P β (edgeShiftMap C) (edgeShiftMap C')
      (ofDiscreteModuleMap θ.toAddMonoidHom.toIntLinearMap fun q z ↦ map_smul θ q z)
      (fun a b ↦ ?_) 1 1 x₀ y₀, hz, map_zero]
  change τ (doubleDelta N M'' (fixedPointsPairing N (shiftPairingHom μ)
    (fun n ↦ shiftPairingHom_smul μ n) a b)) =
    β.bil (edgeShift C a) (edgeShift C' b)
  exact ((hβ _ _).trans (congrArg τ (cup_delta_zero N μ a b))).symm

end Vanishing

end SectionConjecture.Standard.HochschildSerreCupEdgeShift
