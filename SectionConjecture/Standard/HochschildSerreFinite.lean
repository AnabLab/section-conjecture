import SectionConjecture.Foundations.HochschildSerre
import TauCeti.GroupTheory.Index.Exact
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologyComparison
import TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.Acyclic
import TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.Quotient
import TauCeti.RepresentationTheory.Homological.ContCohomology.ContinuousCohomologyIso
import TauCeti.RepresentationTheory.Homological.ContCohomology.HomologySequence
import TauCeti.RepresentationTheory.Homological.ContCohomology.Invariants
import TauCeti.RepresentationTheory.Homological.ContCohomology.LongExact
import TauCeti.Topology.Algebra.Group.Profinite.Section
import TauCeti.Topology.Algebra.GroupAction.QuotientAddGroup

/-!
# Finite cohomology passes to extensions

Let `N` be a closed normal subgroup of a profinite group `G`. If `N` and `G ⧸ N` have finite
cohomology in every degree with every finite discrete coefficient module, so has `G`: the
Hochschild–Serre spectral sequence `E₂^{ab} = H^a(G ⧸ N, H^b(N, M)) ⇒ H^{a+b}(G, M)` has finite
`E₂` terms for finite `M`, because `H^b(N, M)` is then a finite discrete `G ⧸ N`-module.

The draft uses this in §5 for the extension `1 → incl(Δ) → Π_v → G_k → 1` of the local group,
`k` a finite extension of `ℚ_p` (splitglobal.tex l.126–129: "All the systems of finite coefficients
in the computations have finite cohomology at each level"), through
`finite_continuousCohomology_local` in `PartI/SplitFactor.lean`.

Searched Mathlib and TauCeti for the Hochschild–Serre spectral sequence and for finiteness of the
cohomology of an extension: TauCeti has the five-term sequence (`Foundations/HochschildSerre.lean`
transports it) and finiteness from an open normal subgroup acting trivially on the coefficients
(`TauCeti.ContinuousCohomology.finite_continuousCohomology_of_isOpen_of_normal`), which needs
`N` open; neither has the spectral sequence or this statement for a closed `N`. openai/math has
spectral sequences only for étale cohomology and intersection theory.

## Proof

The proof is by dimension shifting, without the spectral sequence; see the docstring of
`finite_continuousCohomology_of_normal`. It needs two acyclicity statements, both proved by
exhibiting the module as a retract of a coinduced module
(`HochschildSerreFinite.subsingleton_of_retract`):

* `HochschildSerreFinite.subsingleton_continuousCohomology_restrict_discreteCoind`: `Coind_1^G X`
  is acyclic for a closed subgroup `N`, through a continuous factorization of `G` along `N`;
* `HochschildSerreFinite.subsingleton_continuousCohomology_fixedPoints_discreteCoind`:
  `(Coind_1^G X) ^ N` is acyclic for `G ⧸ N`.
-/

namespace SectionConjecture.Standard

open CategoryTheory TauCeti TauCeti.ContCohomology Foundations.HochschildSerre

namespace HochschildSerreFinite

section Retract

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {A B : Type} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction H A]
  [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction H B]

/-- A retract of a discrete module with vanishing `Hⁿ` has vanishing `Hⁿ`: if `ψ ∘ φ = id` for
equivariant `φ : A → B` and `ψ : B → A`, then `Hⁿ(H, A) → Hⁿ(H, B)` is injective. -/
theorem subsingleton_of_retract (φ : A →+ B) (ψ : B →+ A)
    (hφ : ∀ (h : H) (a : A), φ (h • a) = h • φ a) (hψ : ∀ (h : H) (b : B), ψ (h • b) = h • ψ b)
    (hψφ : ∀ a, ψ (φ a) = a) (n : ℕ)
    [Subsingleton (continuousCohomology n (ofDiscreteModule ℤ H B))] :
    Subsingleton (continuousCohomology n (ofDiscreteModule ℤ H A)) := by
  have h : ofDiscreteModuleMap φ.toIntLinearMap hφ ≫ ofDiscreteModuleMap ψ.toIntLinearMap hψ =
      𝟙 (ofDiscreteModule ℤ H A) := by
    refine TopRep.hom_ext (DFunLike.ext _ _ fun (a : A) ↦ ?_)
    exact (hψφ a).trans (TopRep.id_apply (ofDiscreteModule ℤ H A) a).symm
  have hinj : Function.Injective
      (ContinuousCohomology.coeffMap (ofDiscreteModuleMap φ.toIntLinearMap hφ) n) := by
    intro x y hxy
    have := congrArg (ContinuousCohomology.coeffMap (ofDiscreteModuleMap ψ.toIntLinearMap hψ) n)
      hxy
    simpa only [← ConcreteCategory.comp_apply, ← ContinuousCohomology.coeffMap_comp, h,
      ContinuousCohomology.coeffMap_id, ConcreteCategory.id_apply] using this
  exact hinj.subsingleton

end Retract

section Acyclic

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] (N : Subgroup G)
  {X : Type} [AddCommGroup X] [TopologicalSpace X] [DiscreteTopology X] [DistribMulAction G X]

/-- **`Coind_1^G X` is acyclic for a closed subgroup `N`.** With a continuous factorization
`g = r g * w g`, `w g ∈ N`, of `G` along `N` (`exists_continuous_rightCosetFactorization`), the
`N`-module `Coind_1^G X` is a retract of `Coind_1^N (Coind_1^G X)`, through
`f ↦ (m ↦ (x ↦ f (r x * m)))` and `F ↦ (g ↦ F (w g) (r g))`. -/
theorem subsingleton_continuousCohomology_restrict_discreteCoind (hN : IsClosed (N : Set G))
    (n : ℕ) :
    Subsingleton (continuousCohomology (n + 1) (ofDiscreteModule ℤ N (DiscreteCoind G ⊥ X))) := by
  have : CompactSpace N := isCompact_iff_compactSpace.mp hN.isCompact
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
  have hrr (g : G) : r' (r' g) = r' g := by
    have h : r' g = g * ((w' g)⁻¹ : N) := by
      rw [Subgroup.coe_inv, eq_mul_inv_iff_mul_eq, hrw]
    conv_lhs => rw [h]
    exact hrn g _
  -- `Φ₀ f m = (x ↦ f (r' x * m))`
  have hcontΦ (f : DiscreteCoind G ⊥ X) (m : N) : Continuous fun x : G ↦ f (r' x * m) :=
    (DiscreteCoind.isLocallyConstant f).continuous.comp (hr'.mul continuous_const)
  let Φ₀ (f : DiscreteCoind G ⊥ X) (m : N) : DiscreteCoind G ⊥ X :=
    DiscreteCoind.ofContinuousMap G X ⟨fun x ↦ f (r' x * m), hcontΦ f m⟩
  have hΦ₀ (f : DiscreteCoind G ⊥ X) (m : N) (x : G) : Φ₀ f m x = f (r' x * m) := rfl
  have hlc (f : DiscreteCoind G ⊥ X) : IsLocallyConstant (Φ₀ f) := by
    rw [IsLocallyConstant.iff_exists_open]
    intro m
    refine ⟨(fun m' : N ↦ m⁻¹ * m') ⁻¹' (MulAction.stabilizer N f : Set N),
      (stabilizer_isOpen N f).preimage (continuous_const.mul continuous_id), by simp,
      fun m' hm' ↦ DiscreteCoind.ext fun x ↦ ?_⟩
    have hv : (m⁻¹ * m') • f = f := hm'
    have h := congrArg (fun f' : DiscreteCoind G ⊥ X ↦ f' (r' x * m)) hv
    simp only [Subgroup.smul_def, DiscreteCoind.coe_smul, Subgroup.coe_mul,
      Subgroup.coe_inv] at h
    rw [hΦ₀, hΦ₀, ← h, mul_assoc, mul_inv_cancel_left]
  let Φ : DiscreteCoind G ⊥ X →+ DiscreteCoind N ⊥ (DiscreteCoind G ⊥ X) :=
    AddMonoidHom.mk' (fun f ↦ DiscreteCoind.ofContinuousMap N _ ⟨Φ₀ f, (hlc f).continuous⟩)
      fun f f' ↦ DiscreteCoind.ext fun m ↦ DiscreteCoind.ext fun x ↦ rfl
  -- `Ψ F = (g ↦ F (w' g) (r' g))`
  have hcontΨ (F : DiscreteCoind N ⊥ (DiscreteCoind G ⊥ X)) :
      Continuous fun g : G ↦ F (w' g) (r' g) := by
    have : Continuous fun q : DiscreteCoind G ⊥ X × G ↦ q.1 q.2 :=
      continuous_prod_of_discrete_left.2 fun f ↦ (DiscreteCoind.isLocallyConstant f).continuous
    exact this.comp (((DiscreteCoind.isLocallyConstant F).continuous.comp hw').prodMk hr')
  let Ψ : DiscreteCoind N ⊥ (DiscreteCoind G ⊥ X) →+ DiscreteCoind G ⊥ X :=
    AddMonoidHom.mk' (fun F ↦ DiscreteCoind.ofContinuousMap G X ⟨_, hcontΨ F⟩)
      fun F F' ↦ DiscreteCoind.ext fun g ↦ rfl
  refine subsingleton_of_retract Φ Ψ (fun n₀ f ↦ ?_) (fun n₀ F ↦ ?_) (fun f ↦ ?_) (n + 1)
  · refine DiscreteCoind.ext fun m ↦ DiscreteCoind.ext fun x ↦ ?_
    change f (r' x * m * n₀) = f (r' x * (m * n₀))
    rw [mul_assoc]
  · refine DiscreteCoind.ext fun g ↦ ?_
    change F (w' g * n₀) (r' g) = F (w' (g * n₀)) (r' (g * n₀))
    rw [hwn, hrn]
  · refine DiscreteCoind.ext fun g ↦ ?_
    change f (r' (r' g) * w' g) = f g
    rw [hrr, hrw]

omit [TotallyDisconnectedSpace G] in
/-- **`(Coind_1^G X) ^ N` is acyclic for `G ⧸ N`**: it is `Coind_1^{G ⧸ N} X`, the functions
`G → X` that are invariant under right translation by `N` being those on `G ⧸ N`. Here it is used
as a retract of `Coind_1^{G ⧸ N} X`. -/
theorem subsingleton_continuousCohomology_fixedPoints_discreteCoind [N.Normal] (n : ℕ) :
    Subsingleton (continuousCohomology (n + 1)
      (ofDiscreteModule ℤ (G ⧸ N) (FixedPoints.addSubgroup N (DiscreteCoind G ⊥ X)))) := by
  let : DistribMulAction (⊥ : Subgroup (G ⧸ N)) X :=
    DistribMulAction.compHom X (1 : (⊥ : Subgroup (G ⧸ N)) →* G)
  have hfix (f : FixedPoints.addSubgroup N (DiscreteCoind G ⊥ X)) (x : G) (m : N) :
      (f : DiscreteCoind G ⊥ X) (x * m) = (f : DiscreteCoind G ⊥ X) x :=
    congrArg (fun f' : DiscreteCoind G ⊥ X ↦ f' x) (f.2 m)
  let α₀ (f : FixedPoints.addSubgroup N (DiscreteCoind G ⊥ X)) : G ⧸ N → X := fun q ↦
    Quotient.liftOn' q (fun x ↦ (f : DiscreteCoind G ⊥ X) x) fun a b hab ↦ by
      rw [QuotientGroup.leftRel_apply] at hab
      have h := hfix f a ⟨a⁻¹ * b, hab⟩
      rw [mul_inv_cancel_left] at h
      exact h.symm
  have hα₀ (f : FixedPoints.addSubgroup N (DiscreteCoind G ⊥ X)) : Continuous (α₀ f) :=
    (QuotientGroup.isQuotientMap_mk N).continuous_iff.2
      (DiscreteCoind.isLocallyConstant (f : DiscreteCoind G ⊥ X)).continuous
  let α : FixedPoints.addSubgroup N (DiscreteCoind G ⊥ X) →+ DiscreteCoind (G ⧸ N) ⊥ X :=
    AddMonoidHom.mk' (fun f ↦ DiscreteCoind.ofContinuousMap (G ⧸ N) X ⟨α₀ f, hα₀ f⟩)
      fun f f' ↦ DiscreteCoind.ext fun q ↦ by
        induction q using QuotientGroup.induction_on with | H x => rfl
  have hβ₀ (F : DiscreteCoind (G ⧸ N) ⊥ X) : Continuous fun x : G ↦ F (x : G ⧸ N) :=
    (DiscreteCoind.isLocallyConstant F).continuous.comp continuous_quot_mk
  let β : DiscreteCoind (G ⧸ N) ⊥ X →+ FixedPoints.addSubgroup N (DiscreteCoind G ⊥ X) :=
    AddMonoidHom.mk' (fun F ↦ ⟨DiscreteCoind.ofContinuousMap G X ⟨_, hβ₀ F⟩, fun m ↦
      DiscreteCoind.ext fun x ↦ congrArg F (QuotientGroup.eq.2 (by simp))⟩)
      fun F F' ↦ Subtype.ext (DiscreteCoind.ext fun x ↦ rfl)
  refine subsingleton_of_retract α β (fun q f ↦ ?_) (fun q F ↦ ?_) (fun f ↦ ?_) (n + 1)
  · induction q using QuotientGroup.induction_on with | H g => ?_
    refine DiscreteCoind.ext fun q' ↦ ?_
    induction q' using QuotientGroup.induction_on with | H x => rfl
  · induction q using QuotientGroup.induction_on with | H g => ?_
    exact Subtype.ext (DiscreteCoind.ext fun x ↦ rfl)
  · exact Subtype.ext (DiscreteCoind.ext fun x ↦ rfl)

end Acyclic

end HochschildSerreFinite

open HochschildSerreFinite

/-- **Finite cohomology passes to extensions, for coefficients killed by `e`.** Let `N` be a
closed normal subgroup of a profinite group `G` and `e` a natural number. Suppose that `Hᵇ(N, A)`
is finite for every finite discrete `N`-module `A` killed by `e` and every `b`, and that
`Hᵃ(G ⧸ N, B)` is finite for every finite discrete `G ⧸ N`-module `B` killed by `e` and every
`a`. Then `Hⁿ(G, M)` is finite for every finite discrete `G`-module `M` killed by `e` and every
`n`.

The proof is that of `finite_continuousCohomology_of_normal`: the dimension shift only uses the
hypotheses on `M` and on the subquotient `K` of `(Coind_1^G M ⧸ M) ^ N`, both killed by `e`. With
`e = p^m` it applies to finite `p`-primary coefficients. -/
theorem finite_continuousCohomology_of_normal_of_nsmul_eq_zero {G : Type} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (N : Subgroup G) [N.Normal] (hN : IsClosed (N : Set G)) (e : ℕ)
    (hNfin : ∀ (A : Type) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
      [DistribMulAction N A] [ContinuousSMul N A] [Finite A], (∀ x : A, e • x = 0) → ∀ b : ℕ,
      Finite (continuousCohomology b (ofDiscreteModule ℤ N A)))
    (hQfin : ∀ (B : Type) [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
      [DistribMulAction (G ⧸ N) B] [ContinuousSMul (G ⧸ N) B] [Finite B],
      (∀ x : B, e • x = 0) → ∀ a : ℕ,
      Finite (continuousCohomology a (ofDiscreteModule ℤ (G ⧸ N) B)))
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M] [Finite M] (hM : ∀ x : M, e • x = 0) (n : ℕ) :
    Finite (continuousCohomology n (ofDiscreteModule ℤ G M)) := by
  have : CompactSpace N := isCompact_iff_compactSpace.mp hN.isCompact
  -- `Hᵏ⁺¹(G, X)` is finite for every good `X`
  suffices H : ∀ (k : ℕ) (X : Type) [AddCommGroup X] [TopologicalSpace X] [DiscreteTopology X]
      [DistribMulAction G X] [ContinuousSMul G X],
      (∀ x : X, e • x = 0) →
      (∀ b, Finite (continuousCohomology (b + 1) (ofDiscreteModule ℤ N X))) →
      (∀ a, Finite (continuousCohomology (a + 1)
        (ofDiscreteModule ℤ (G ⧸ N) (FixedPoints.addSubgroup N X)))) →
      Finite (continuousCohomology (k + 1) (ofDiscreteModule ℤ G X)) by
    cases n with
    | zero => exact finite_continuousCohomology_zero M
    | succ k => exact H k M hM (fun b ↦ hNfin M hM (b + 1)) (fun a ↦ hQfin _
        (fun x ↦ Subtype.ext (hM x)) (a + 1))
  intro k
  induction k with
  | zero =>
    -- inflation–restriction
    intro X _ _ _ _ _ _ hX hXQ
    have hex : Function.Exact (inflation G X N 1) (restriction G X N 1) := fun x ↦
      restriction_one_eq_zero_iff G X N x
    have := hX 0
    have := hXQ 0
    exact hex.finite
  | succ k ih =>
    intro X _ _ _ _ _ hXe hX hXQ
    let S := coindShortExact G ⊥ X
    let R := S.restrict N
    -- `X' = Coind_1^G X ⧸ X` is killed by `e`
    have hX'e : ∀ y : CoindQuotient G ⊥ X, e • y = 0 := fun y ↦ by
      obtain ⟨f, rfl⟩ := S.proj_surjective y
      have hf : e • f = 0 := DiscreteCoind.ext fun g ↦ by
        let ev : DiscreteCoind G ⊥ X →+ X :=
          AddMonoidHom.mk' (fun f ↦ f g) fun f f' ↦ congrFun (DiscreteCoind.coe_add f f') g
        exact (map_nsmul ev e f).trans (hXe (f g))
      rw [← map_nsmul, hf, map_zero]
    -- the `N` side: `Hᵇ⁺¹(N, X') ⊆ Hᵇ⁺²(N, X)`
    have hX'N (b : ℕ) :
        Finite (continuousCohomology (b + 1) (ofDiscreteModule ℤ N (CoindQuotient G ⊥ X))) := by
      have := subsingleton_continuousCohomology_restrict_discreteCoind N (X := X) hN b
      have := hX (b + 1)
      exact (R.longExact_exact₃ (b + 1)).finite
    -- the `G ⧸ N` side: `0 → X ^ N → I ^ N → J → 0` and `0 → J → X' ^ N → K → 0`
    let pN := explicitCoeff0 N (DiscreteCoind G ⊥ X) R.projDistribMulActionHom
    let iN := explicitCoeff0 N X R.inclDistribMulActionHom
    let J : AddSubgroup (FixedPoints.addSubgroup N (CoindQuotient G ⊥ X)) := pN.range
    have hJ : ∀ q : G ⧸ N, ∀ y ∈ J, q • y ∈ J := by
      intro q y hy
      induction q using QuotientGroup.induction_on with | H g => ?_
      obtain ⟨f, rfl⟩ := hy
      exact ⟨(g : G ⧸ N) • f, rfl⟩
    let := J.restrictDistribMulAction hJ
    let := J.quotientDistribMulAction hJ
    have : ContinuousAdd (FixedPoints.addSubgroup N (CoindQuotient G ⊥ X)) :=
      ⟨continuous_of_discreteTopology⟩
    have : ContinuousSMul (G ⧸ N) J := J.restrictDistribMulAction_continuousSMul hJ
    have : ContinuousSMul (G ⧸ N) (FixedPoints.addSubgroup N (CoindQuotient G ⊥ X) ⧸ J) :=
      J.quotientDistribMulAction_continuousSMul hJ
    let S₂ := DiscreteShortExact.ofAddSubgroup J hJ
    let S₁ : DiscreteShortExact (G ⧸ N) (FixedPoints.addSubgroup N X)
        (FixedPoints.addSubgroup N (DiscreteCoind G ⊥ X)) J :=
      { incl := iN
        proj := pN.rangeRestrict
        incl_equivariant := fun q x ↦ by
          induction q using QuotientGroup.induction_on with | H g => ?_
          exact Subtype.ext (S.incl_equivariant g x)
        proj_equivariant := fun q f ↦ by
          induction q using QuotientGroup.induction_on with | H g => ?_
          exact Subtype.ext (Subtype.ext (S.proj_equivariant g f))
        incl_injective := R.explicitLongExact_H0A
        proj_surjective := pN.rangeRestrict_surjective
        exact := fun f ↦ by
          rw [← AddMonoidHom.mem_ker, AddMonoidHom.ker_rangeRestrict, ← R.explicitLongExact_H0B]
          rfl }
    -- `K = X' ^ N ⧸ J` embeds into `H¹(N, X)`
    have : Finite (FixedPoints.addSubgroup N (CoindQuotient G ⊥ X) ⧸ J) := by
      have := hX 0
      have : Finite (H1 N X) :=
        Finite.of_equiv _ (explicitH1AddEquivContinuousCohomology N X).symm.toEquiv
      exact Finite.of_equiv _ ((QuotientAddGroup.quotientAddEquivOfEq
        R.explicitLongExact_H0C).trans
          (QuotientAddGroup.quotientKerEquivRange R.explicitDelta0)).symm.toEquiv
    have hX'Q (a : ℕ) : Finite (continuousCohomology (a + 1)
        (ofDiscreteModule ℤ (G ⧸ N) (FixedPoints.addSubgroup N (CoindQuotient G ⊥ X)))) := by
      have := subsingleton_continuousCohomology_fixedPoints_discreteCoind N (X := X) a
      have := hXQ (a + 1)
      have : Finite (continuousCohomology (a + 1) (ofDiscreteModule ℤ (G ⧸ N) J)) :=
        (S₁.longExact_exact₃ (a + 1)).finite
      have := hQfin (FixedPoints.addSubgroup N (CoindQuotient G ⊥ X) ⧸ J) (fun y ↦ by
        induction y using QuotientAddGroup.induction_on with
        | H y => rw [← QuotientAddGroup.mk_nsmul, show e • y = 0 from Subtype.ext (hX'e y),
          QuotientAddGroup.mk_zero]) (a + 1)
      exact (S₂.longExact_exact₂ (a + 1)).finite
    -- the dimension shift `Hᵏ⁺¹(G, X') ↠ Hᵏ⁺²(G, X)`
    have := ih (CoindQuotient G ⊥ X) hX'e hX'N hX'Q
    exact (S.longExact_exact₁ (k + 1)).finite

/-- **Standard result.** Let `N` be a closed normal subgroup of a profinite group `G`. Suppose
that `Hᵇ(N, A)` is finite for every finite discrete `N`-module `A` and every `b`, and that
`Hᵃ(G ⧸ N, B)` is finite for every finite discrete `G ⧸ N`-module `B` and every `a`. Then
`Hⁿ(G, M)` is finite for every finite discrete `G`-module `M` and every `n`.

This is the finiteness of the abutment of the Hochschild–Serre spectral sequence
`H^a(G ⧸ N, H^b(N, M)) ⇒ H^{a+b}(G, M)`, whose `E₂` terms are finite since `H^b(N, M)` is a finite
discrete `G ⧸ N`-module: G. Hochschild and J.-P. Serre, *Cohomology of group extensions*,
Trans. Amer. Math. Soc. 74 (1953), 110–134; J. Neukirch, A. Schmidt and K. Wingberg,
*Cohomology of Number Fields*, 2nd ed., Springer, 2008, Thm. 2.4.1 (the spectral sequence for
profinite groups and discrete modules). Searched Mathlib, TauCeti and openai/math, see the module
docstring.

The proof here avoids the spectral sequence. Call a discrete `G`-module `X` good if `Hᵇ(N, X)` and
`Hᵃ(G ⧸ N, X ^ N)` are finite for all `a, b ≥ 1`, and show by induction on `n ≥ 1` that
`Hⁿ(G, X)` is finite for good `X`. For `n = 1` this is the inflation–restriction sequence
`0 → H¹(G ⧸ N, X ^ N) → H¹(G, X) → H¹(N, X)`. For the step, embed `X` into `I = Coind_1^G X`,
with quotient `X'`. Then `Hⁿ(G, X') → Hⁿ⁺¹(G, X)` is onto, and `X'` is good: `I` is acyclic for
`N` (a continuous section of `G → G ⧸ N`, L. Ribes and P. Zalesskii, *Profinite Groups*,
Prop. 2.2.2), so `Hᵇ(N, X') ⊆ Hᵇ⁺¹(N, X)`; and `I ^ N ≅ Coind_1^{G ⧸ N} X` is acyclic for
`G ⧸ N`, while `X' ^ N` is an extension of `K`, a subgroup of `H¹(N, X)` and so finite, by the
image `J` of `I ^ N`, and `Hᵃ(G ⧸ N, J) ⊆ Hᵃ⁺¹(G ⧸ N, X ^ N)`. A finite discrete module is good
by hypothesis, and `H⁰(G, M) ⊆ M` is finite. -/
theorem finite_continuousCohomology_of_normal {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (N : Subgroup G) [N.Normal] (hN : IsClosed (N : Set G))
    (hNfin : ∀ (A : Type) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
      [DistribMulAction N A] [ContinuousSMul N A] [Finite A] (b : ℕ),
      Finite (continuousCohomology b (ofDiscreteModule ℤ N A)))
    (hQfin : ∀ (B : Type) [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
      [DistribMulAction (G ⧸ N) B] [ContinuousSMul (G ⧸ N) B] [Finite B] (a : ℕ),
      Finite (continuousCohomology a (ofDiscreteModule ℤ (G ⧸ N) B)))
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M] [Finite M] (n : ℕ) :
    Finite (continuousCohomology n (ofDiscreteModule ℤ G M)) :=
  finite_continuousCohomology_of_normal_of_nsmul_eq_zero N hN (Nat.card M)
    (fun A _ _ _ _ _ _ _ b ↦ hNfin A b) (fun B _ _ _ _ _ _ _ a ↦ hQfin B a) M
    (fun _ ↦ card_nsmul_eq_zero') n

end SectionConjecture.Standard
