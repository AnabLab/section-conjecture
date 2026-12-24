import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Basic
import TauCeti.GroupTheory.Transfer
import TauCeti.GroupTheory.Coset.Basic

/-!
# Corestriction with trivial coefficients is the transfer

For an open subgroup `U` of finite index in a topological group `G` acting trivially on `M`,
`H¹(U, M) = Hom(U, M)` and `H¹(G, M) = Hom(G, M)` (`H1EquivOfSmulEqSelf`), and under these
identifications the corestriction `explicitCor1` is the group-theoretic transfer
`MonoidHom.transfer` (J.-P. Serre, *Local fields*, GTM 67, Springer, 1979, Chapter VII, §8,
Exercise 2; K. S. Brown, *Cohomology of groups*, GTM 87, Springer, 1982, III.9, Exercise 2):
both are `γ ↦ ∑_{u ∈ G/U} φ(t(u)⁻¹ γ t(γ⁻¹u))` for a transversal `t`
(`toMul_H1EquivOfSmulEqSelf_explicitCor1`). Likewise the pullback `explicitMap1` is
precomposition (`toMul_H1EquivOfSmulEqSelf_explicitMap1`), and the transfer is natural under
surjections (`transfer_comp_subgroupComap`).
-/

noncomputable section

namespace SectionConjecture.Standard

open TauCeti.ContCohomology

section Surjective

variable {G' G A : Type*} [Group G'] [Group G] [CommGroup A] (π : G' →* G)
  (hπ : Function.Surjective π) {H : Subgroup G} [H.FiniteIndex] (ϕ : H →* A)

include hπ in
/-- **The transfer is natural under surjections**: for `π : G' ↠ G` and `H ≤ G` of finite
index, the transfer from `π⁻¹(H)` of `ϕ ∘ π` is the transfer from `H` of `ϕ`, composed with `π`.
Lifting a transversal of `G/H` along `π` gives one of `G'/π⁻¹(H)`. -/
theorem transfer_comp_subgroupComap (g : G') :
    (ϕ.comp (π.subgroupComap H)).transfer g = ϕ.transfer (π g) := by
  classical
  let := H.fintypeQuotientOfFiniteIndex
  have ht : ∀ q : G ⧸ H, π (hπ q.out).choose = q.out := fun q ↦ (hπ q.out).choose_spec
  have hmem : ∀ q : G ⧸ H, ((π g • q).out⁻¹ * (π g * q.out) : G) ∈ H := fun q ↦
    QuotientGroup.eq.mp (QuotientGroup.mk_out_smul (π g) q)
  have hbij : Function.Bijective
      fun q : G ⧸ H ↦ ((hπ q.out).choose : G' ⧸ H.comap π) := by
    refine ⟨fun q q' hq ↦ ?_, fun x ↦ ?_⟩
    · have := QuotientGroup.eq.mp hq
      rw [Subgroup.mem_comap, map_mul, map_inv, ht, ht] at this
      rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q']
      exact QuotientGroup.eq.mpr this
    · induction x using QuotientGroup.induction_on with
      | H g' =>
      refine ⟨(π g' : G ⧸ H), QuotientGroup.eq.mpr ?_⟩
      rw [Subgroup.mem_comap, map_mul, map_inv, ht]
      exact QuotientGroup.eq.mp (QuotientGroup.out_eq' _)
  rw [MonoidHom.transfer_eq_prod_of_bijective _ _ hbij g (π g • ·) fun q ↦ QuotientGroup.eq.mpr
      (by rw [Subgroup.mem_comap, map_mul, map_inv, map_mul, ht, ht]; exact hmem q),
    MonoidHom.transfer_eq_prod_of_bijective _ (fun q : G ⧸ H ↦ q.out) (by simp) (π g) (π g • ·)
      (QuotientGroup.mk_out_smul (π g))]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  rw [MonoidHom.comp_apply]
  congr 1
  ext
  change π (_ * _) = _
  rw [map_mul, map_inv, map_mul, ht, ht]

end Surjective

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {M : Type}
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M] [DistribMulAction G M]
  [ContinuousSMul G M] (htriv : ∀ (g : G) (m : M), g • m = m) (U : Subgroup G) [U.FiniteIndex]
  (hU : IsOpen (U : Set G))

/-- **Corestriction with trivial coefficients is the transfer**: for `x ∈ H¹(U, M) = Hom(U, M)`,
`cor x = transfer x` in `H¹(G, M) = Hom(G, M)`. -/
theorem toMul_H1EquivOfSmulEqSelf_explicitCor1 (x : H1 U M) (γ : G) :
    Additive.toMul (H1EquivOfSmulEqSelf htriv (explicitCor1 G M U hU x)) γ =
      (Additive.toMul (H1EquivOfSmulEqSelf (fun (u : U) m ↦ htriv u m) x)).toMonoidHom.transfer
        γ := by
  classical
  let := U.fintypeQuotientOfFiniteIndex
  induction x using QuotientAddGroup.induction_on with
  | H f =>
  rw [explicitCor1_mk, H1EquivOfSmulEqSelf_mk, H1EquivOfSmulEqSelf_mk,
    MonoidHom.transfer_eq_prod_of_bijective _ (fun q : G ⧸ U ↦ q.out) (by simp) γ (γ • ·)
      (QuotientGroup.mk_out_smul γ)]
  rw [Z1EquivOfSmulEqSelf_apply, coe_cocyclesCor1, cochainsCor1_apply_of_smul_eq_self _ _ _ _ _
    htriv, ofAdd_sum]
  refine (Fintype.prod_equiv (MulAction.toPerm γ) _ _ fun q ↦ ?_).symm
  change Additive.toMul (Z1EquivOfSmulEqSelf _ f) _ = _
  rw [Z1EquivOfSmulEqSelf_apply]
  simp [TauCeti.lWord_def, mul_assoc]

omit [IsTopologicalGroup G] [U.FiniteIndex] in
/-- **Pullback with trivial coefficients is precomposition**: for `x ∈ H¹(G, M) = Hom(G, M)`,
`explicitMap1 φ f x = f ∘ x ∘ φ` in `H¹(H, N) = Hom(H, N)`. -/
theorem toMul_H1EquivOfSmulEqSelf_explicitMap1 {H : Type} [Group H] [TopologicalSpace H]
    {N : Type} [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [DistribMulAction H N] [ContinuousSMul H N] (htrivN : ∀ (h : H) (n : N), h • n = n)
    (φ : H →ₜ* G) (f : M →+ N) (hf : Continuous f)
    (hequiv : ∀ (h : H) (m : M), f (φ h • m) = h • f m) (x : H1 G M) (y : H) :
    Additive.toMul (H1EquivOfSmulEqSelf htrivN (explicitMap1 G M H N φ f hf hequiv x)) y =
      Multiplicative.ofAdd
        (f (Multiplicative.toAdd (Additive.toMul (H1EquivOfSmulEqSelf htriv x) (φ y)))) := by
  induction x using QuotientAddGroup.induction_on with
  | H c =>
  rw [explicitMap1_mk, H1EquivOfSmulEqSelf_mk, H1EquivOfSmulEqSelf_mk]
  rfl

end SectionConjecture.Standard
