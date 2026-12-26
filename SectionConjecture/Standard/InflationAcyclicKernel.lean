import SectionConjecture.Ported.TauCeti.LocalCohomology.Transport
import SectionConjecture.Standard.HochschildSerreFinite

/-!
# Inflation is bijective when the kernel is acyclic

Let `N` be a closed normal subgroup of a profinite group `G` and `M` a discrete `G`-module with
`Hⁱ(N, M) = 0` for every `i ≥ 1`. Then inflation `Hⁿ(G ⧸ N, M ^ N) → Hⁿ(G, M)` is bijective for
every `n ≥ 1` (`bijective_inflation_of_subsingleton`). This is the degenerate case of the
Hochschild–Serre spectral sequence: J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number
Fields*, 2nd ed., Springer, 2008, Thm. 2.4.1 and Prop. 1.6.7.

The proof is by dimension shifting along `0 → M → Coind_1^G M → M' → 0`, with the two acyclicity
statements of `Standard/HochschildSerreFinite.lean`. `bijective_map_of_surjective` is the same
statement for a continuous surjection `φ : G → Q` of profinite groups and a discrete `Q`-module.
-/

namespace SectionConjecture.Standard

open CategoryTheory TauCeti TauCeti.ContCohomology Foundations.HochschildSerre
open HochschildSerreFinite

/-- In a commutative square of topological modules whose horizontal maps are isomorphisms, one
vertical map is bijective if the other is. -/
private theorem bijective_of_comp_eq_comp {A B C D : TopModuleCat.{0} ℤ} (a : A ⟶ B) (b : B ⟶ D)
    (c : A ⟶ C) (d : C ⟶ D) [IsIso a] [IsIso d] (h : a ≫ b = c ≫ d)
    (hc : Function.Bijective c) : Function.Bijective b := by
  have ha := ConcreteCategory.bijective_of_isIso a
  have hd := ConcreteCategory.bijective_of_isIso d
  refine (Function.Bijective.of_comp_iff _ ha).1 ?_
  convert hd.comp hc using 1
  funext x
  exact ConcreteCategory.congr_hom h x

private theorem bijective_of_eq_comp {A B C : TopModuleCat.{0} ℤ} (a : A ⟶ C) (b : A ⟶ B)
    (c : B ⟶ C) (h : a = b ≫ c) (hb : Function.Bijective b) (hc : Function.Bijective c) :
    Function.Bijective a := by
  subst h
  exact hc.comp hb

section Quotient

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]

/-- **Inflation is bijective when the kernel is acyclic.** If `N` is a closed normal subgroup of a
profinite group `G` and `X` is a discrete `G`-module with `Hⁱ(N, X) = 0` for all `i ≥ 1`, then
inflation `Hⁿ(G ⧸ N, X ^ N) → Hⁿ(G, X)` is bijective for all `n ≥ 1`. -/
theorem bijective_inflation_of_subsingleton (N : Subgroup G) [N.Normal]
    (hN : IsClosed (N : Set G)) (X : Type) [AddCommGroup X] [TopologicalSpace X]
    [DiscreteTopology X] [DistribMulAction G X] [ContinuousSMul G X]
    (hX : ∀ i, Subsingleton (continuousCohomology (i + 1) (ofDiscreteModule ℤ N X))) (k : ℕ) :
    Function.Bijective (inflation G X N (k + 1)) := by
  have : CompactSpace N := isCompact_iff_compactSpace.mp hN.isCompact
  induction k generalizing X with
  | zero =>
    have := hX 0
    exact ⟨inflation_one_injective G X N, fun x ↦
      (restriction_one_eq_zero_iff G X N x).1 (Subsingleton.elim _ _)⟩
  | succ k ih =>
    let S := coindShortExact G ⊥ X
    let R := S.restrict N
    have hI (b : ℕ) := subsingleton_continuousCohomology_restrict_discreteCoind N (X := X) hN b
    have hX' (b : ℕ) : Subsingleton (continuousCohomology (b + 1)
        (ofDiscreteModule ℤ N (CoindQuotient G ⊥ X))) := by
      have := hI b
      have := hX (b + 1)
      refine subsingleton_of_forall_eq 0 fun y ↦ ?_
      obtain ⟨z, rfl⟩ := (R.longExact_exact₃ (b + 1) y).1 (Subsingleton.elim _ _)
      rw [Subsingleton.elim z 0]
      exact _root_.map_zero _
    -- the sequence of `N`-invariants is exact because `H¹(N, X) = 0`
    let pN := explicitCoeff0 N (DiscreteCoind G ⊥ X) R.projDistribMulActionHom
    let iN := explicitCoeff0 N X R.inclDistribMulActionHom
    have hpN : Function.Surjective pN := by
      have := hX 0
      have : Subsingleton (H1 N X) :=
        (explicitH1AddEquivContinuousCohomology N X).injective.subsingleton
      rw [← AddMonoidHom.range_eq_top]
      refine R.explicitLongExact_H0C.trans (eq_top_iff.2 fun y _ ↦ ?_)
      exact AddMonoidHom.mem_ker.2 (Subsingleton.elim _ _)
    let S₁ : DiscreteShortExact (G ⧸ N) (FixedPoints.addSubgroup N X)
        (FixedPoints.addSubgroup N (DiscreteCoind G ⊥ X))
        (FixedPoints.addSubgroup N (CoindQuotient G ⊥ X)) :=
      { incl := iN
        proj := pN
        incl_equivariant := fun q x ↦ by
          induction q using QuotientGroup.induction_on with | H g => ?_
          exact Subtype.ext (S.incl_equivariant g x)
        proj_equivariant := fun q f ↦ by
          induction q using QuotientGroup.induction_on with | H g => ?_
          exact Subtype.ext (S.proj_equivariant g f)
        incl_injective := R.explicitLongExact_H0A
        proj_surjective := hpN
        exact := fun f ↦ by
          rw [← AddMonoidHom.mem_ker, ← R.explicitLongExact_H0B]
          rfl }
    have hIG (b : ℕ) : Subsingleton (continuousCohomology (b + 1)
        (ofDiscreteModule ℤ G (DiscreteCoind G ⊥ X))) := inferInstance
    have := hIG k
    have := hIG (k + 1)
    have := subsingleton_continuousCohomology_fixedPoints_discreteCoind N (X := X) k
    have := subsingleton_continuousCohomology_fixedPoints_discreteCoind N (X := X) (k + 1)
    have := S.isIso_delta (k + 1)
    have := S₁.isIso_delta (k + 1)
    have hsq := S₁.delta_map S (ContinuousMonoidHom.quotientMk N)
      (FixedPoints.addSubgroup N X).subtype
      (FixedPoints.addSubgroup N (DiscreteCoind G ⊥ X)).subtype
      (FixedPoints.addSubgroup N (CoindQuotient G ⊥ X)).subtype
      (fun g m ↦ subtype_quotientMk_smul G X N g m)
      (fun g m ↦ subtype_quotientMk_smul G _ N g m)
      (fun g m ↦ subtype_quotientMk_smul G _ N g m) (fun _ ↦ rfl) (fun _ ↦ rfl) (k + 1)
    rw [← coeffMap_ofDiscreteModuleQuotient_comp_infl,
      ← coeffMap_ofDiscreteModuleQuotient_comp_infl] at hsq
    change S₁.delta (k + 1) ≫ inflation G X N (k + 1 + 1) =
      inflation G _ N (k + 1) ≫ S.delta (k + 1) at hsq
    exact bijective_of_comp_eq_comp _ _ _ _ hsq (ih (CoindQuotient G ⊥ X) hX')

end Quotient

section Surjection

variable {G Q : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]

/-- **Pullback along a surjection with acyclic kernel is bijective.** Let `φ : G → Q` be a
continuous surjection from a profinite group onto a Hausdorff group and `M` a discrete `Q`-module.
If `Hⁱ(ker φ, M) = 0` for all `i ≥ 1` (`ker φ` acts trivially on `M`), then
`φ^* : Hⁿ(Q, M) → Hⁿ(G, M)` is bijective for all `n ≥ 1`. -/
theorem bijective_map_of_surjective (φ : G →ₜ* Q) (hφ : Function.Surjective φ)
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction Q M] [ContinuousSMul Q M]
    (hM : ∀ i, Subsingleton (continuousCohomology (i + 1)
      (TopRep.res ((φ : G →* Q).comp (φ : G →* Q).ker.subtype) (ofDiscreteModule ℤ Q M))))
    {n : ℕ} (hn : 1 ≤ n) :
    Function.Bijective (_root_.ContinuousCohomology.map φ
      (𝟙 (TopRep.res (φ : G →* Q) (ofDiscreteModule ℤ Q M))) n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let : DistribMulAction G M := DistribMulAction.compHom M (φ : G →* Q)
  have : ContinuousSMul G M := ⟨(φ.continuous.fst'.smul continuous_snd :
    Continuous fun x : G × M ↦ φ x.1 • x.2)⟩
  let N := (φ : G →* Q).ker
  have hN : IsClosed (N : Set G) := isClosed_singleton.preimage φ.continuous
  have hres : TopRep.res ((φ : G →* Q).comp (φ : G →* Q).ker.subtype) (ofDiscreteModule ℤ Q M) =
      ofDiscreteModule ℤ N M := rfl
  rw [hres] at hM
  have hinf := bijective_inflation_of_subsingleton N hN M hM k
  let e₀ : G ⧸ N ≃* Q := QuotientGroup.quotientKerEquivOfSurjective (φ : G →* Q) hφ
  have he₀ : Continuous e₀ := (QuotientGroup.isQuotientMap_mk N).continuous_iff.2 φ.continuous
  let e : G ⧸ N ≃ₜ* Q :=
    { e₀ with
      continuous_toFun := he₀
      continuous_invFun := (he₀.homeoOfEquivCompactToT2 (f := e₀.toEquiv)).continuous_invFun }
  have hfix (m : M) : m ∈ FixedPoints.addSubgroup N M :=
    (FixedPoints.mem_addSubgroup _ _ _).2 fun g ↦ by
      change φ g • m = m
      rw [show φ g = 1 from g.2, one_smul]
  let f : M ≃ₗ[ℤ] FixedPoints.addSubgroup N M := AddEquiv.toIntLinearEquiv
    { toFun m := ⟨m, hfix m⟩
      invFun := Subtype.val
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  have hf (q : G ⧸ N) (m : M) : f (e q • m) = q • f m := by
    induction q using QuotientGroup.induction_on with | H g => rfl
  have hb := TauCeti.ContinuousCohomology.map_ofDiscreteModulePair_bijective_of_continuousMulEquiv
    e f hf (k + 1)
  rw [inflation, coeffMap_ofDiscreteModuleQuotient_comp_infl] at hinf
  have hcomp := _root_.ContinuousCohomology.map_comp
    (X := ofDiscreteModule ℤ Q M) (Z := ofDiscreteModule ℤ G M) (e : G ⧸ N →ₜ* Q)
    (ContinuousMonoidHom.quotientMk N)
    (ofDiscreteModulePair ((e : G ⧸ N →ₜ* Q) : G ⧸ N →* Q) f.toLinearMap hf)
    (ofDiscreteModulePair (ContinuousMonoidHom.quotientMk N : G →* G ⧸ N)
      (FixedPoints.addSubgroup N M).subtype.toIntLinearMap
      fun g m ↦ subtype_quotientMk_smul G M N g m) (k + 1)
  exact bijective_of_eq_comp _ _ _ hcomp hb hinf

end Surjection

end SectionConjecture.Standard
