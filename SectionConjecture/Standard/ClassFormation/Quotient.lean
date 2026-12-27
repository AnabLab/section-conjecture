import Mathlib.GroupTheory.Index
import SectionConjecture.Standard.ClassFormation.Inflation
import SectionConjecture.Standard.ClassFormation.Restriction
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologyComparison
import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
import TauCeti.RepresentationTheory.Homological.ContCohomology.Invariants

/-!
# Cohomology of finite quotients with invariant coefficients

Use the Ext comparison to translate the restriction kernel and inflation–restriction
to compute the finite quotient groups. The same calculation works on each subgroup
by taking its open preimage.
-/

namespace SectionConjecture.Standard.DiscreteMod

open CategoryTheory Abelian TauCeti TauCeti.ContCohomology

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M]

/-- Compare degree-two Ext with explicit continuous second cohomology. -/
noncomputable def extToExplicitTwo (cG : ExtComparison G) :
    Ext (trivialZ G) (of G M) 2 ≃+ H2 G M :=
  (cG.iso 2 M).trans (explicitH2AddEquivContinuousCohomology G M).symm

/-- Restriction along a continuous homomorphism and change of coefficients
become the compatible-pair map on explicit continuous cochains. -/
theorem extToExplicitTwo_map {H N : Type u} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H]
    [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction H N] [ContinuousSMul H N] (cG : ExtComparison G) (cH : ExtComparison H)
    (φ : H →ₜ* G) (f : M →+ N) (hf : ∀ (h : H) (m : M), f (φ h • m) = h • f m)
    (x : Ext (trivialZ G) (of G M) 2) :
    extToExplicitTwo N cH ((resExt φ (of G M) 2 x).comp (Ext.mk₀ (resOfHom φ f hf)) (add_zero 2)) =
      explicitMap2 G M H N φ f continuous_of_discreteTopology hf (extToExplicitTwo M cG x) := by
  change (explicitH2AddEquivContinuousCohomology H N).symm
      (cH.iso 2 N (((Ext.mk₀ (resTrivialZIso φ).inv).comp
        (x.mapExactFunctor (res φ)) (zero_add 2)).comp
          (Ext.mk₀ (resOfHom φ f hf)) (add_zero 2))) = _
  rw [Ext.comp_assoc_of_third_deg_zero, ExtComparison.iso_res, AddEquiv.symm_apply_eq]
  have h := explicitH2AddEquivContinuousCohomology_map G M H N φ f hf (extToExplicitTwo M cG x)
  simp only [extToExplicitTwo, AddEquiv.trans_apply, AddEquiv.apply_symm_apply] at h
  exact h

private theorem extToExplicitTwo_res (S : Subgroup G) [CompactSpace S]
    (cG : ExtComparison G) (cS : ExtComparison S) (x : Ext (trivialZ G) (of G M) 2) :
    extToExplicitTwo M cS (resExt (subgroupIncl S) (of G M) 2 x) =
      explicitRes2 G M S (extToExplicitTwo M cG x) := by
  have h := extToExplicitTwo_map M cG cS (subgroupIncl S)
    (AddMonoidHom.id M) (fun _ _ ↦ rfl) x
  exact (congrArg (extToExplicitTwo M cS)
    (Ext.comp_mk₀_id (resExt (subgroupIncl S) (of G M) 2 x))).symm.trans h

set_option maxHeartbeats 400000 in
/-- The Ext and explicit continuous-cochain models have the same relative degree-two
kernel. The comparison respects the restriction used in the class formation axiom
(Milne, *Arithmetic Duality Theorems*, I.1.1 and condition (a) on p. 25). -/
noncomputable def kerResAddEquivExplicit2 (V : OpenNormalSubgroup G) :
    (resExt (subgroupIncl V.toSubgroup) (of G M) 2).ker ≃+
      (explicitRes2 G M V.toSubgroup).ker := by
  let : CompactSpace V.toSubgroup :=
    isCompact_iff_compactSpace.mp V.toOpenSubgroup.isClosed.isCompact
  let cG := Classical.choice (nonempty_extComparison G)
  let cV := Classical.choice (nonempty_extComparison V.toSubgroup)
  let e := extToExplicitTwo M cG
  let f := resExt (subgroupIncl V.toSubgroup) (of G M) 2
  let g := explicitRes2 G M V.toSubgroup
  have hmem (x : Ext (trivialZ G) (of G M) 2) : x ∈ f.ker ↔ e x ∈ g.ker := by
    change f x = 0 ↔ g (e x) = 0
    rw [← extToExplicitTwo_res M V.toSubgroup cG cV x, ← map_zero (extToExplicitTwo M cV)]
    exact (extToExplicitTwo M cV).injective.eq_iff.symm
  exact
    { toFun := fun x ↦ ⟨e x.val, (hmem x.val).mp x.prop⟩
      invFun := fun y ↦ ⟨e.symm y.val, (hmem (e.symm y.val)).mpr
        (by
          rw [AddEquiv.apply_symm_apply]
          exact y.prop)⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.val)
      map_add' := fun x y ↦ Subtype.ext (map_add e x.val y.val) }

/-- Degree-one vanishing in the class formation axiom transports from Ext to
explicit continuous cohomology. -/
theorem subsingleton_explicitH1_of_ext
    (h : Subsingleton (Ext (trivialZ G) (of G M) 1)) : Subsingleton (H1 G M) := by
  let : Subsingleton (Ext (trivialZ G) (of G M) 1) := h
  let cG := Classical.choice (nonempty_extComparison G)
  exact ((explicitH1AddEquivContinuousCohomology G M).trans (cG.iso 1 M).symm).injective.subsingleton

end SectionConjecture.Standard.DiscreteMod

namespace SectionConjecture.Standard.DiscreteMod

open CategoryTheory Abelian TauCeti TauCeti.ContCohomology

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G]
    (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M]
    {p : ℕ} {inv : ∀ U : Subgroup G, cohSub U (of G M) 2 →+ AddCircle (1 : ℚ)}

/-- In a class formation the first cohomology of a finite quotient with fixed
coefficients vanishes, and its second cohomology is cyclic of the quotient order. -/
theorem finite_layer_axioms (h : IsPClassFormation p (of G M) inv)
    (U : OpenNormalSubgroup G) :
    Subsingleton (H1 (G ⧸ U.toSubgroup) (FixedPoints.addSubgroup U.toSubgroup M)) ∧
      Nonempty (ZMod U.toSubgroup.index ≃+
        H2 (G ⧸ U.toSubgroup) (FixedPoints.addSubgroup U.toSubgroup M)) := by
  constructor
  · have := subsingleton_explicitH1_of_ext M h.subsingleton_first
    exact (explicitInfl1_injective G M U.toSubgroup).subsingleton
  · have : CompactSpace U.toSubgroup :=
      isCompact_iff_compactSpace.mp U.toOpenSubgroup.isClosed.isCompact
    have hu : Subsingleton (H1 U.toSubgroup M) :=
      subsingleton_explicitH1_of_ext M (h.subsingleton_one _ U.toOpenSubgroup.isOpen)
    obtain ⟨e⟩ := h.zmod_ker_resExt U
    exact ⟨(e.trans (kerResAddEquivExplicit2 M U)).trans
      (InflationRestriction.explicitInfRes2Equiv U hu).symm⟩

/-- The finite quotient description also holds over every open subgroup. -/
theorem open_finite_layer_axioms (h : IsPClassFormation p (of G M) inv)
    (H : Subgroup G) (hH : IsOpen (H : Set G)) (U : OpenNormalSubgroup H) :
    Subsingleton (H1 (H ⧸ U.toSubgroup) (FixedPoints.addSubgroup U.toSubgroup M)) ∧
      Nonempty (ZMod U.toSubgroup.index ≃+
        H2 (H ⧸ U.toSubgroup) (FixedPoints.addSubgroup U.toSubgroup M)) := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp (H.isClosed_of_isOpen hH).isCompact
  exact finite_layer_axioms M (h.res_open H hH) U

end SectionConjecture.Standard.DiscreteMod

namespace SectionConjecture.Standard.DiscreteMod

open TauCeti TauCeti.ContCohomology

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

set_option maxHeartbeats 400000 in
/-- In the passage to a finite quotient in Milne, *Arithmetic Duality Theorems*, I.1.1 and
I.1.8, the cohomology hypotheses on open subgroups give the corresponding hypotheses on every
subgroup of the quotient. A subgroup of the quotient is the quotient of its inverse image,
and the fixed-point module is identified by its inclusion into the original coefficient group. -/
theorem subgroup_quotient_cohomology_of_open (M : Type u) [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction G M]
    (U : OpenNormalSubgroup G) (S : Subgroup (G ⧸ U.toSubgroup))
    (h : ∀ (H : Subgroup G), IsOpen (H : Set G) → ∀ V : OpenNormalSubgroup H,
      Subsingleton (H1 (H ⧸ V.toSubgroup) (FixedPoints.addSubgroup V.toSubgroup M)) ∧
        Nonempty (ZMod V.toSubgroup.index ≃+
          H2 (H ⧸ V.toSubgroup) (FixedPoints.addSubgroup V.toSubgroup M))) :
    Subsingleton (H1 S (FixedPoints.addSubgroup U.toSubgroup M)) ∧
      Nonempty (ZMod (Nat.card S) ≃+ H2 S (FixedPoints.addSubgroup U.toSubgroup M)) := by
  let H := S.comap (QuotientGroup.mk' U.toSubgroup)
  have hUH : U.toSubgroup ≤ H := by
    intro x hx
    change (x : G ⧸ U.toSubgroup) ∈ S
    rw [(QuotientGroup.eq_one_iff x).mpr hx]
    exact S.one_mem
  have hH : IsOpen (H : Set G) := Subgroup.isOpen_mono hUH U.toOpenSubgroup.isOpen
  let V : OpenNormalSubgroup H :=
    ⟨⟨U.toSubgroup.subgroupOf H, H.subgroupOf_isOpen U.toSubgroup U.toOpenSubgroup.isOpen⟩,
      inferInstance⟩
  let q : H →* S := ((QuotientGroup.mk' U.toSubgroup).domRestrict H).codRestrict S
    (fun x ↦ x.prop)
  have hq : Function.Surjective q := by
    intro s
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective s.val
    have hxH : x ∈ H := by
      change (x : G ⧸ U.toSubgroup) ∈ S
      rw [hx]
      exact s.prop
    exact ⟨⟨x, hxH⟩, Subtype.ext hx⟩
  have hker : q.ker = V.toSubgroup := by
    ext x
    change q x = 1 ↔ x.val ∈ U.toSubgroup
    rw [← QuotientGroup.eq_one_iff x.val]
    exact ⟨fun hq' ↦ congrArg Subtype.val hq', fun hx ↦ Subtype.ext hx⟩
  let eqQ : H ⧸ V.toSubgroup ≃* S :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective q hq)
  let : DiscreteTopology (G ⧸ U.toSubgroup) := QuotientGroup.discreteTopology U.toOpenSubgroup.isOpen
  let : DiscreteTopology (H ⧸ V.toSubgroup) := QuotientGroup.discreteTopology V.toOpenSubgroup.isOpen
  let : ContinuousSMul (H ⧸ V.toSubgroup) (FixedPoints.addSubgroup V.toSubgroup M) :=
    TauCeti.continuousSMulQuotientFixedPoints H M V
  let φ : S ≃ₜ* H ⧸ V.toSubgroup :=
    { eqQ.symm with
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  have hfix : FixedPoints.addSubgroup V.toSubgroup M = FixedPoints.addSubgroup U.toSubgroup M := by
    ext x
    rw [FixedPoints.mem_addSubgroup, FixedPoints.mem_addSubgroup]
    constructor
    · intro hx a
      exact hx (⟨⟨a.val, hUH a.prop⟩, a.prop⟩ : V.toSubgroup)
    · intro hx a
      exact hx ⟨a.val.val, a.prop⟩
  let e := AddEquiv.addSubgroupCongr hfix
  have he (s : S) (m : FixedPoints.addSubgroup V.toSubgroup M) :
      e (φ s • m) = s • e m := by
    obtain ⟨x, rfl⟩ := hq s
    have hx : φ (q x) = QuotientGroup.mk x := eqQ.symm_apply_eq.mpr rfl
    rw [hx]
    apply Subtype.ext
    rfl
  let e1 := explicitMap1Equiv (H ⧸ V.toSubgroup) (FixedPoints.addSubgroup V.toSubgroup M) S
    (FixedPoints.addSubgroup U.toSubgroup M) φ e
    continuous_of_discreteTopology continuous_of_discreteTopology he
  let e2 := explicitMap2Equiv (H ⧸ V.toSubgroup) (FixedPoints.addSubgroup V.toSubgroup M) S
    (FixedPoints.addSubgroup U.toSubgroup M) φ e
    continuous_of_discreteTopology continuous_of_discreteTopology he
  have hn : V.toSubgroup.index = Nat.card S := Nat.card_congr eqQ.toEquiv
  obtain ⟨h1, ⟨h2⟩⟩ := h H hH V
  let : Subsingleton (H1 (H ⧸ V.toSubgroup) (FixedPoints.addSubgroup V.toSubgroup M)) := h1
  refine ⟨e1.symm.injective.subsingleton, ?_⟩
  rw [← hn]
  exact ⟨h2.trans e2⟩

end SectionConjecture.Standard.DiscreteMod
