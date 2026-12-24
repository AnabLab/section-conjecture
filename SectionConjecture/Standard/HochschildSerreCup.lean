import SectionConjecture.Foundations.HochschildSerre
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Cohomology
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Functoriality
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologyComparison
import TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.Pairing
import TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.Torsion
import TauCeti.RepresentationTheory.Homological.ContCohomology.DimensionShifting.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.HomologySequence
import TauCeti.RepresentationTheory.Homological.ContCohomology.Inflation.Comparison
import TauCeti.Topology.Algebra.Group.Profinite.Section

/-!
# Filtration three vanishes over a quotient of cohomological dimension two

Let `N` be a closed normal subgroup of a profinite group `G`. The Hochschild–Serre spectral
sequence `E₂^{ab} = H^a(G ⧸ N, H^b(N, M)) ⇒ H^{a+b}(G, M)` filters `Hⁿ(G, M)` by
`Hⁿ = F⁰ ⊇ F¹ ⊇ ⋯ ⊇ Fⁿ ⊇ Fⁿ⁺¹ = 0`, where `F¹Hⁿ` is the kernel of restriction to `N` and `FⁿHⁿ`
is the image of inflation from `Hⁿ(G ⧸ N, M ^ N)`. The filtration is multiplicative,
`Fⁱ ⌣ Fʲ ⊆ Fⁱ⁺ʲ`. So for a pairing `A × B → C` of discrete `G`-modules, a class
`a ∈ H²(G, A)` restricting to zero on `N` and a class `b ∈ H²(G, B)` inflated from `G ⧸ N`, the
cup product `a ⌣ b` lies in `F³H⁴(G, C)`. Its graded pieces are subquotients of
`H³(G ⧸ N, H¹(N, C))` and `H⁴(G ⧸ N, C ^ N)`, so `F³H⁴(G, C) = 0` when `C` is `p`-primary torsion
and `cd_p(G ⧸ N) ≤ 2`.

The draft uses this in the proof of Lemma 5.4 (`lem:splitfactor`, splitglobal.tex l.541–543) for
the extension `1 → Δ → Π_v → G_k → 1`, `k` a finite extension of `ℚ_p`: "Both degree-two classes
have zero geometric degree, so their cup product in degree four uses only the middle edges.
Indeed they are in arithmetic filtration one, and filtration three vanishes."

Searched Mathlib and TauCeti for the Hochschild–Serre spectral sequence, its filtration, and
cup products of inflated classes with classes restricting to zero: TauCeti has the five-term
sequence (`Foundations/HochschildSerre.lean` transports it), the compatibility of cup products
with inflation, restriction and coefficient maps in every degree (`TauCeti.TopPairing.cup_infl`,
`cup_res`, `cup_coeffMap`), with connecting maps only in total degree at most two
(`Cup/ConnectingMap.lean`), and the dimension shift through `Coind_1^G`
(`TauCeti.ContCohomology.dimensionShiftIso`); neither has the spectral sequence.

## Proof

The proof is by dimension shifting, as in the docstring of
`cup_inflation_eq_zero_of_restriction_eq_zero`, and proves the two inputs TauCeti lacks:

* `HochschildSerreCup.restriction_eq_zero_of_restriction_delta_eq_zero`: `Coind_1^G A` has no
  `H¹` over a closed subgroup (`HochschildSerreCup.mem_B1_discreteCoind`), so the connecting map
  of `0 → A → Coind_1^G A → A' → 0` is injective on `H¹(N, A')`;
* `HochschildSerreCup.delta_cup_one_two`: connecting maps commute with cup products, here in
  bidegree `(1, 2)`, from TauCeti's description of `δ` on representatives and the Leibniz rule.

`HochschildSerreCup.cup_inflation` says that cup products of inflated classes are inflated.
-/

namespace SectionConjecture.Standard

open CategoryTheory TauCeti TauCeti.ContCohomology Foundations.HochschildSerre

namespace HochschildSerreCup

section Acyclic

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] (N : Subgroup G)
  {A : Type} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]

theorem mem_B1_discreteCoind (hN : IsClosed (N : Set G)) (f : N → DiscreteCoind G ⊥ A)
    (hf : f ∈ Z1 N (DiscreteCoind G ⊥ A)) : f ∈ B1 N (DiscreteCoind G ⊥ A) := by
  obtain ⟨hfc, hcoc⟩ := mem_Z1_iff.1 hf
  obtain ⟨w, r, hw, hr, hwr, hwh, hrh, -⟩ := exists_continuous_rightCosetFactorization N hN
  set w' : G → N := fun g ↦ (w g⁻¹)⁻¹ with hw'_def
  set r' : G → G := fun g ↦ (r g⁻¹)⁻¹ with hr'_def
  have hw' : Continuous w' := (hw.comp continuous_inv).inv
  have hr' : Continuous r' := (hr.comp continuous_inv).inv
  have hrw (g : G) : r' g * (w' g : G) = g := by
    simp only [r', w', Subgroup.coe_inv]
    rw [← mul_inv_rev, hwr, inv_inv]
  have hwn (g : G) (n : N) : w' (g * n) = w' g * n := by
    simp only [w', mul_inv_rev]
    rw [← Subgroup.coe_inv, hwh, mul_inv_rev, inv_inv]
  have hrn (g : G) (n : N) : r' (g * n) = r' g := by
    simp only [r', mul_inv_rev]
    rw [← Subgroup.coe_inv, hrh]
  have hcont : Continuous fun g : G ↦ f (w' g) (r' g) := by
    have : Continuous fun q : DiscreteCoind G ⊥ A × G ↦ q.1 q.2 :=
      continuous_prod_of_discrete_left.2 fun m ↦ (DiscreteCoind.isLocallyConstant m).continuous
    exact this.comp ((hfc.comp hw').prodMk hr')
  refine mem_B1_iff.2 ⟨DiscreteCoind.ofContinuousMap G A ⟨_, hcont⟩, fun n ↦ ?_⟩
  refine DiscreteCoind.ext fun x ↦ ?_
  rw [DiscreteCoind.coe_sub, Pi.sub_apply, Subgroup.smul_def, DiscreteCoind.coe_smul,
    DiscreteCoind.ofContinuousMap_apply, DiscreteCoind.ofContinuousMap_apply]
  change f (w' (x * n)) (r' (x * n)) - f (w' x) (r' x) = f n x
  rw [hwn, hrn, hcoc, DiscreteCoind.coe_add, Pi.add_apply, add_sub_cancel_right,
    Subgroup.smul_def, DiscreteCoind.coe_smul, hrw]

/-- `H¹(N, Coind_1^G A) = 0` in the explicit model, for a closed subgroup `N`. -/
theorem subsingleton_H1_discreteCoind (hN : IsClosed (N : Set G)) :
    Subsingleton (H1 N (DiscreteCoind G ⊥ A)) := by
  have h (x : H1 N (DiscreteCoind G ⊥ A)) : x = 0 := by
    induction x using QuotientAddGroup.induction_on with | H f => ?_
    have := mem_B1_discreteCoind N hN (A := A) (f : N → DiscreteCoind G ⊥ A) f.2
    exact H1pi_eq_zero_iff.2 this
  exact ⟨fun x y ↦ (h x).trans (h y).symm⟩

/-- `H¹(N, Coind_1^G A) = 0` for a closed subgroup `N` of a profinite group `G`. -/
theorem subsingleton_continuousCohomology_one_discreteCoind (hN : IsClosed (N : Set G)) :
    Subsingleton (continuousCohomology 1 (ofDiscreteModule ℤ N (DiscreteCoind G ⊥ A))) := by
  have := subsingleton_H1_discreteCoind N (A := A) hN
  exact (explicitH1AddEquivContinuousCohomology N (DiscreteCoind G ⊥ A)).symm.injective.subsingleton

variable [ContinuousSMul G A]

/-- For the dimension-shifting sequence `0 → A → Coind_1^G A → A' → 0`, a class
`x ∈ H¹(G, A')` whose image `δ x ∈ H²(G, A)` restricts to zero on the closed subgroup `N` itself
restricts to zero on `N`: `δ` commutes with restriction and is injective on `H¹(N, A')`, because
`H¹(N, Coind_1^G A) = 0`. -/
theorem restriction_eq_zero_of_restriction_delta_eq_zero (hN : IsClosed (N : Set G))
    (x : continuousCohomology 1 (ofDiscreteModule ℤ G (CoindQuotient G ⊥ A)))
    (hx : restriction G A N 2 ((coindShortExact G ⊥ A).delta 1 x) = 0) :
    restriction G (CoindQuotient G ⊥ A) N 1 x = 0 := by
  have : CompactSpace N := isCompact_iff_compactSpace.mp hN.isCompact
  have := subsingleton_continuousCohomology_one_discreteCoind N (A := A) hN
  have h := congrArg (fun f ↦ f.hom x) ((coindShortExact G ⊥ A).delta_res N 1)
  simp only [ConcreteCategory.comp_apply] at h
  change restriction G A N 2 _ = ((coindShortExact G ⊥ A).restrict N).delta 1
    (restriction G (CoindQuotient G ⊥ A) N 1 x) at h
  rw [hx] at h
  obtain ⟨y, hy⟩ := (((coindShortExact G ⊥ A).restrict N).longExact_exact₃ 1 _).1 h.symm
  rw [← hy, Subsingleton.elim y 0, map_zero]

end Acyclic

section DeltaCup

open _root_.ContinuousCohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {A₁ B₁ C₁ A₂ B₂ C₂ Y : Type}
  [AddCommGroup A₁] [TopologicalSpace A₁] [DiscreteTopology A₁] [DistribMulAction G A₁]
  [AddCommGroup B₁] [TopologicalSpace B₁] [DiscreteTopology B₁] [DistribMulAction G B₁]
  [ContinuousSMul G B₁]
  [AddCommGroup C₁] [TopologicalSpace C₁] [DiscreteTopology C₁] [DistribMulAction G C₁]
  [AddCommGroup A₂] [TopologicalSpace A₂] [DiscreteTopology A₂] [DistribMulAction G A₂]
  [AddCommGroup B₂] [TopologicalSpace B₂] [DiscreteTopology B₂] [DistribMulAction G B₂]
  [ContinuousSMul G B₂]
  [AddCommGroup C₂] [TopologicalSpace C₂] [DiscreteTopology C₂] [DistribMulAction G C₂]
  [AddCommGroup Y] [TopologicalSpace Y] [DiscreteTopology Y] [DistribMulAction G Y]
  (S₁ : DiscreteShortExact G A₁ B₁ C₁) (S₂ : DiscreteShortExact G A₂ B₂ C₂)
  (PA : TopPairing (ofDiscreteModule ℤ G A₁) (ofDiscreteModule ℤ G Y) (ofDiscreteModule ℤ G A₂))
  (PB : TopPairing (ofDiscreteModule ℤ G B₁) (ofDiscreteModule ℤ G Y) (ofDiscreteModule ℤ G B₂))
  (PC : TopPairing (ofDiscreteModule ℤ G C₁) (ofDiscreteModule ℤ G Y) (ofDiscreteModule ℤ G C₂))

/-- **Connecting maps and cup products** (NSW (1.4.3)), in bidegree `(1, 2)`. Let
`0 → A₁ → B₁ → C₁ → 0` and `0 → A₂ → B₂ → C₂ → 0` be short exact sequences of discrete
`G`-modules, with pairings `A₁ × Y → A₂`, `B₁ × Y → B₂` and `C₁ × Y → C₂` compatible with the
maps of the sequences. Then `δ (x ⌣ y) = δ x ⌣ y` for `x ∈ H¹(G, C₁)` and `y ∈ H²(G, Y)`. On
cochains: lift a cocycle `z` representing `x` to `ℓ`, so that `d ℓ` represents `δ x`; then
`ℓ ⌣ y` lifts `z ⌣ y`, and `d (ℓ ⌣ y) = d ℓ ⌣ y` by the Leibniz rule. -/
theorem delta_cup_one_two (hincl : ∀ a y, S₂.incl (PA.bil a y) = PB.bil (S₁.incl a) y)
    (hproj : ∀ b y, S₂.proj (PB.bil b y) = PC.bil (S₁.proj b) y)
    (x : continuousCohomology 1 (ofDiscreteModule ℤ G C₁))
    (y : continuousCohomology 2 (ofDiscreteModule ℤ G Y)) :
    S₂.delta 3 (PC.cup 1 2 x y) = PA.cup 2 2 (S₁.delta 1 x) y := by
  obtain ⟨z, rfl⟩ := (TopRep.homogeneousCochains (ofDiscreteModule ℤ G C₁)).homologyπ_surjective 1 x
  obtain ⟨b, rfl⟩ := (TopRep.homogeneousCochains (ofDiscreteModule ℤ G Y)).homologyπ_surjective 2 y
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
  have hid (v : (TopRep.homogeneousCochains (ofDiscreteModule ℤ G Y)).X 2) :
      ((cochainsMap (ContinuousMonoidHom.id G) (𝟙 (ofDiscreteModule ℤ G Y))).f 2).hom v = v := by
    rw [cochainsMap_id]; rfl
  -- the connecting map of `S₂` on `z ⌣ b`, lifted to `ℓ ⌣ b`
  have hx₂ : (S₂.continuousCochainsShortExact.g.f 3).hom
      (PB.cupCochain 1 2 ℓ ((TopRep.homogeneousCochains (ofDiscreteModule ℤ G Y)).iCycles 2 b)) =
      (TopRep.homogeneousCochains (ofDiscreteModule ℤ G C₂)).iCycles (1 + 2)
        (PC.cupCocycles 1 2 z b) := by
    rw [TopPairing.iCycles_cupCocycles]
    have := PB.cupCochain_cochainsMap PC (ContinuousMonoidHom.id G)
      S₁.toShortComplex.g (𝟙 _)
      S₂.toShortComplex.g hproj 1 2 ℓ
      ((TopRep.homogeneousCochains (ofDiscreteModule ℤ G Y)).iCycles 2 b)
    exact this.trans (congrArg₂
      (fun (u : (TopRep.homogeneousCochains (ofDiscreteModule ℤ G C₁)).X 1)
        (v : (TopRep.homogeneousCochains (ofDiscreteModule ℤ G Y)).X 2) ↦ PC.cupCochain 1 2 u v)
      hℓ (hid _))
  have hx₁ : (S₂.continuousCochainsShortExact.f.f (3 + 1)).hom
      ((TopRep.homogeneousCochains (ofDiscreteModule ℤ G A₂)).iCycles (2 + 2)
        (PA.cupCocycles 2 2 zA b)) =
      (S₂.continuousCochainsShortExact.X₂.d 3 (3 + 1)).hom
        (PB.cupCochain 1 2 ℓ
          ((TopRep.homogeneousCochains (ofDiscreteModule ℤ G Y)).iCycles 2 b)) := by
    rw [TopPairing.iCycles_cupCocycles, hzA]
    have := PA.cupCochain_cochainsMap PB (ContinuousMonoidHom.id G)
      S₁.toShortComplex.f (𝟙 _)
      S₂.toShortComplex.f hincl 2 2 a
      ((TopRep.homogeneousCochains (ofDiscreteModule ℤ G Y)).iCycles 2 b)
    refine this.trans ?_
    have hl := PB.cupCochain_leibniz 1 2 ℓ
      ((TopRep.homogeneousCochains (ofDiscreteModule ℤ G Y)).iCycles 2 b)
    rw [(TopRep.homogeneousCochains (ofDiscreteModule ℤ G Y)).d_iCycles_apply, map_zero,
      smul_zero, add_zero] at hl
    refine Eq.trans ?_ hl.symm
    exact congrArg₂
      (fun (u : (TopRep.homogeneousCochains (ofDiscreteModule ℤ G B₁)).X 2)
        (v : (TopRep.homogeneousCochains (ofDiscreteModule ℤ G Y)).X 2) ↦ PB.cupCochain 2 2 u v)
      ha (hid _)
  rw [TopPairing.cup_π, hδ₁, TopPairing.cup_π]
  exact S₂.delta_apply 3 (PC.cupCocycles 1 2 z b) _ hx₂ (PA.cupCocycles 2 2 zA b) hx₁

end DeltaCup

section Pairings

variable {G : Type} [Group G]
  {A B C : Type} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
  [DistribMulAction G A]
  [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
  [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
  (P : TopPairing (ofDiscreteModule ℤ G A) (ofDiscreteModule ℤ G B) (ofDiscreteModule ℤ G C))

/-- The biadditive map underlying a coefficient pairing of discrete modules. -/
def pairingHom : A →+ B →+ C :=
  AddMonoidHom.mk' (fun a ↦ ((P.bil a).toAddMonoidHom : B →+ C)) fun a a' ↦ by
    ext b
    exact LinearMap.congr_fun (P.bil.map_add a a') b

/-- `pairingHom P` is the underlying map of `P`. -/
theorem pairingHom_apply (a : A) (b : B) : pairingHom P a b = P.bil a b := rfl

/-- `pairingHom P` is equivariant. -/
theorem pairingHom_smul (g : G) (a : A) (b : B) :
    pairingHom P (g • a) (g • b) = g • pairingHom P a b :=
  P.equivariant g a b

variable [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G B]

/-- The pairing `Coind_1^G A × B → Coind_1^G C`, `(f, y) ↦ (g ↦ P (f g) (g • y))`: the pointwise
pairing of `Coind_1^G A` with the image of `B` in `Coind_1^G B`. -/
def coindPairingHom : DiscreteCoind G ⊥ A →+ B →+ DiscreteCoind G ⊥ C :=
  (DiscreteCoind.pointwisePairing ⊥ (pairingHom P) fun u a b ↦ pairingHom_smul P u a b).compl₂
    (DiscreteCoind.unit G ⊥ B).toAddMonoidHom

/-- The defining formula of `coindPairingHom`. -/
theorem coindPairingHom_apply (f : DiscreteCoind G ⊥ A) (y : B) (g : G) :
    coindPairingHom P f y g = P.bil (f g) (g • y) := rfl

/-- `coindPairingHom P` is equivariant. -/
theorem coindPairingHom_smul (g : G) (f : DiscreteCoind G ⊥ A) (y : B) :
    coindPairingHom P (g • f) (g • y) = g • coindPairingHom P f y := by
  refine DiscreteCoind.ext fun x ↦ ?_
  rw [DiscreteCoind.coe_smul, coindPairingHom_apply, coindPairingHom_apply,
    DiscreteCoind.coe_smul, mul_smul]

variable [ContinuousSMul G A] [ContinuousSMul G C]

/-- `coindPairingHom P` extends `P` along the embeddings `A → Coind_1^G A` and
`C → Coind_1^G C`. -/
theorem coindPairingHom_unit (a : A) (y : B) :
    coindPairingHom P (DiscreteCoind.unit G ⊥ A a) y = DiscreteCoind.unit G ⊥ C (P.bil a y) := by
  refine DiscreteCoind.ext fun x ↦ ?_
  change pairingHom P (x • a) (x • y) = x • pairingHom P a y
  exact pairingHom_smul P x a y

/-- The pairing `Coind_1^G A × B → Coind_1^G C` as a coefficient pairing. -/
def coindPairing : TopPairing (ofDiscreteModule ℤ G (DiscreteCoind G ⊥ A)) (ofDiscreteModule ℤ G B)
    (ofDiscreteModule ℤ G (DiscreteCoind G ⊥ C)) :=
  ofDiscreteModulePairing (coindPairingHom P) (coindPairingHom_smul P)

/-- The pairing `(Coind_1^G A ⧸ A) × B → Coind_1^G C ⧸ C` induced by `coindPairingHom`. -/
def quotPairingHom : CoindQuotient G ⊥ A →+ B →+ CoindQuotient G ⊥ C :=
  QuotientAddGroup.lift _ ((coindPairingHom P).compr₂ (CoindQuotient.mk G ⊥ C)) <| by
    rintro _ ⟨a, rfl⟩
    refine AddMonoidHom.ext fun y ↦ ?_
    change CoindQuotient.mk G ⊥ C (coindPairingHom P (DiscreteCoind.unit G ⊥ A a) y) = 0
    rw [coindPairingHom_unit, CoindQuotient.mk_eq_zero_iff]
    exact ⟨_, rfl⟩

/-- The defining formula of `quotPairingHom`. -/
theorem quotPairingHom_mk (f : DiscreteCoind G ⊥ A) (y : B) :
    quotPairingHom P (CoindQuotient.mk G ⊥ A f) y =
      CoindQuotient.mk G ⊥ C (coindPairingHom P f y) := rfl

/-- `quotPairingHom P` is equivariant. -/
theorem quotPairingHom_smul (g : G) (x : CoindQuotient G ⊥ A) (y : B) :
    quotPairingHom P (g • x) (g • y) = g • quotPairingHom P x y := by
  obtain ⟨f, rfl⟩ := CoindQuotient.mk_surjective x
  rw [← CoindQuotient.mk_smul, quotPairingHom_mk, quotPairingHom_mk, coindPairingHom_smul,
    CoindQuotient.mk_smul]

/-- The pairing `(Coind_1^G A ⧸ A) × B → Coind_1^G C ⧸ C` as a coefficient pairing. -/
def quotPairing : TopPairing (ofDiscreteModule ℤ G (CoindQuotient G ⊥ A))
    (ofDiscreteModule ℤ G B) (ofDiscreteModule ℤ G (CoindQuotient G ⊥ C)) :=
  ofDiscreteModulePairing (quotPairingHom P) (quotPairingHom_smul P)

end Pairings

section Fixed

variable {G : Type} [Group G] (N : Subgroup G) [N.Normal]
  {A B C : Type} [AddCommGroup A] [DistribMulAction G A] [AddCommGroup B] [DistribMulAction G B]
  [AddCommGroup C] [DistribMulAction G C]
  (μ : A →+ B →+ C) (hμ : ∀ (g : G) (a : A) (b : B), μ (g • a) (g • b) = g • μ a b)

include hμ in
/-- An equivariant pairing restricts to the `N`-fixed points. -/
def fixedPairingHom :
    FixedPoints.addSubgroup N A →+ FixedPoints.addSubgroup N B →+ FixedPoints.addSubgroup N C :=
  AddMonoidHom.mk'
    (fun x ↦ AddMonoidHom.mk' (fun y ↦ ⟨μ x y, fun n ↦ by
        have hx : (n : G) • (x : A) = x := x.2 n
        have hy : (n : G) • (y : B) = y := y.2 n
        change (n : G) • μ x y = μ x y
        rw [← hμ, hx, hy]⟩)
      fun y y' ↦ Subtype.ext (map_add (μ (x : A)) (y : B) (y' : B)))
    fun x x' ↦ AddMonoidHom.ext fun y ↦ Subtype.ext (by
      change μ (x + x') y = μ x y + μ x' y
      rw [map_add, AddMonoidHom.add_apply])

/-- `fixedPairingHom N μ hμ` is equivariant for `G ⧸ N`. -/
theorem fixedPairingHom_smul (q : G ⧸ N) (x : FixedPoints.addSubgroup N A)
    (y : FixedPoints.addSubgroup N B) :
    fixedPairingHom N μ hμ (q • x) (q • y) = q • fixedPairingHom N μ hμ x y := by
  induction q using QuotientGroup.induction_on with
  | H g => exact Subtype.ext (hμ g x y)

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace A] [DiscreteTopology A]
  [TopologicalSpace B] [DiscreteTopology B] [TopologicalSpace C] [DiscreteTopology C]

/-- The pairing of `N`-fixed points as a coefficient pairing over `G ⧸ N`. -/
def fixedPairing : TopPairing (ofDiscreteModule ℤ (G ⧸ N) (FixedPoints.addSubgroup N A))
    (ofDiscreteModule ℤ (G ⧸ N) (FixedPoints.addSubgroup N B))
    (ofDiscreteModule ℤ (G ⧸ N) (FixedPoints.addSubgroup N C)) :=
  ofDiscreteModulePairing (fixedPairingHom N μ hμ) (fixedPairingHom_smul N μ hμ)

/-- **Cup products of inflated classes are inflated** (NSW (1.5.3)(iii)). -/
theorem cup_inflation (m n : ℕ)
    (x : continuousCohomology m (ofDiscreteModule ℤ (G ⧸ N) (FixedPoints.addSubgroup N A)))
    (y : continuousCohomology n (ofDiscreteModule ℤ (G ⧸ N) (FixedPoints.addSubgroup N B))) :
    (ofDiscreteModulePairing μ hμ).cup m n (inflation G A N m x) (inflation G B N n y) =
      inflation G C N (m + n) ((fixedPairing N μ hμ).cup m n x y) := by
  rw [inflation, inflation, inflation, coeffMap_ofDiscreteModuleQuotient_comp_infl,
    coeffMap_ofDiscreteModuleQuotient_comp_infl, coeffMap_ofDiscreteModuleQuotient_comp_infl]
  exact (TopPairing.cup_map (fixedPairing N μ hμ) (ofDiscreteModulePairing μ hμ)
    (ContinuousMonoidHom.quotientMk N) _ _ _ (fun _ _ ↦ rfl) m n x y).symm

end Fixed

end HochschildSerreCup

open HochschildSerreCup

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] (N : Subgroup G) [N.Normal]
  {A B C : Type} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
  [DistribMulAction G A] [ContinuousSMul G A]
  [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
  [DistribMulAction G B] [ContinuousSMul G B]
  [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
  [DistribMulAction G C] [ContinuousSMul G C]

/-- **Standard result.** Let `N` be a closed normal subgroup of a profinite group `G` with
`cd_p(G ⧸ N) ≤ 2`, and let `P : A × B → C` be a pairing of discrete `G`-modules with `C`
`p`-primary torsion. If `a ∈ H²(G, A)` restricts to zero on `N` and `w ∈ H²(G ⧸ N, B ^ N)`,
then `a ⌣ inf(w) = 0` in `H⁴(G, C)`: the cup product lies in `F³H⁴(G, C)` for the
Hochschild–Serre filtration, which vanishes (see the module docstring). G. Hochschild and
J.-P. Serre, *Cohomology of group extensions*, Trans. Amer. Math. Soc. 74 (1953), 110–134
(the spectral sequence and its multiplicative structure); J. Neukirch, A. Schmidt and
K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer, 2008, Ch. II, §4.

There is also a proof by dimension shifting, without the spectral sequence. Embed `A` into
`M = Coind_1^G A` by its orbit maps, with quotient `A'`. As `H²(G, M) = 0`, `a = δa'` for some
`a' ∈ H¹(G, A')` (`TauCeti.ContCohomology.dimensionShiftIso`). As `M` is also acyclic for `N`
(a continuous section of `G → G ⧸ N`, L. Ribes and P. Zalesskii, *Profinite Groups*, Prop. 2.2.2,
TauCeti's `exists_continuous_rightCosetFactorization`), `δ` is injective on `H¹(N, A')`, so
`res_N a' = 0` and `a' = inf(x')` for some `x' ∈ H¹(G ⧸ N, A' ^ N)` (`restriction_one_eq_zero_iff`).
The pairing extends to `M × B → Coind_1^G C`, `(f, y) ↦ (g ↦ P (f g) (g • y))`, which induces
`A' × B → C'` with `C' = Coind_1^G C ⧸ C`. By the compatibility of cup products with connecting
maps and with inflation (NSW (1.4.3), (1.5.3)), `a ⌣ inf(w) = δ(a' ⌣ inf(w)) = δ(inf(x' ⌣ w))`,
and `x' ⌣ w ∈ H³(G ⧸ N, C' ^ N) = 0` since `C'` is `p`-primary torsion. Searched Mathlib and
TauCeti for a Lean proof, see the module docstring: TauCeti has the inputs other than the
connecting maps of cup products in degree four and the acyclicity of `Coind_1^G A` for `N`, which
are proved above. -/
theorem cup_inflation_eq_zero_of_restriction_eq_zero (hN : IsClosed (N : Set G)) (p : ℕ)
    (hcd : CohomologicalDimensionLE.{0} p (G ⧸ N) 2) (hC : IsPPrimaryTorsion p C)
    (P : TopPairing (ofDiscreteModule ℤ G A) (ofDiscreteModule ℤ G B) (ofDiscreteModule ℤ G C))
    (a : continuousCohomology 2 (ofDiscreteModule ℤ G A)) (ha : restriction G A N 2 a = 0)
    (w : continuousCohomology 2 (ofDiscreteModule ℤ (G ⧸ N) (FixedPoints.addSubgroup N B))) :
    P.cup 2 2 a (inflation G B N 2 w) = 0 := by
  have : CompactSpace N := isCompact_iff_compactSpace.mp hN.isCompact
  -- `a = δ a'` for the dimension-shifting sequence `0 → A → Coind_1^G A → A' → 0`
  obtain ⟨a', hδ⟩ := ((coindShortExact G ⊥ A).longExact_exact₁ 1 a).1 (Subsingleton.elim _ _)
  -- `a'` restricts to zero on `N`, so it is inflated from `G ⧸ N`
  have hres : restriction G (CoindQuotient G ⊥ A) N 1 a' = 0 :=
    restriction_eq_zero_of_restriction_delta_eq_zero N hN a' (by rw [hδ]; exact ha)
  obtain ⟨x', hx'⟩ := (restriction_one_eq_zero_iff G _ N a').1 hres
  -- `a ⌣ inf w = δ (a' ⌣ inf w) = δ (inf (x' ⌣ w))`
  rw [← hδ, ← delta_cup_one_two (coindShortExact G ⊥ A) (coindShortExact G ⊥ C) P
    (coindPairing P) (quotPairing P) (fun a y ↦ (coindPairingHom_unit P a y).symm)
    (fun _ _ ↦ rfl), ← hx']
  have h := cup_inflation N (quotPairingHom P) (quotPairingHom_smul P) 1 2 x' w
  change (quotPairing P).cup 1 2 _ _ = _ at h
  rw [h]
  -- and `H³(G ⧸ N, C' ^ N) = 0` for the `p`-primary torsion module `C' = Coind_1^G C ⧸ C`
  have htors : IsPPrimaryTorsion p (FixedPoints.addSubgroup N (CoindQuotient G ⊥ C)) := by
    have h' := isPPrimaryTorsion_coindQuotient G ⊥ C hC
    rw [isPPrimaryTorsion_iff] at h' ⊢
    intro x
    obtain ⟨k, hk⟩ := h' x
    exact ⟨k, Subtype.ext hk⟩
  have := hcd _ htors (1 + 2) (by norm_num)
  rw [Subsingleton.elim
      ((fixedPairing N (quotPairingHom P) (quotPairingHom_smul P)).cup 1 2 x' w) 0,
    map_zero, map_zero]

end SectionConjecture.Standard
