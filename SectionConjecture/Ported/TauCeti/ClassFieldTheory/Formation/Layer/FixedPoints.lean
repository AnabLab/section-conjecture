/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude, Codex
-/
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Formation.Conjugation
public import TauCeti.GroupTheory.GroupAction.FixedPoints
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# Fixed points, conjugation and cocycles of a normal layer

Ported from the TauCetiProject/TauCeti repository at
`e4721ea70b3301070d39323ed3a4791b423c9e3b`, files
`TauCeti/NumberTheory/ClassFieldTheory/Formation/Basic.lean`,
`TauCeti/NumberTheory/ClassFieldTheory/Formation/Conjugation.lean` and
`TauCeti/RepresentationTheory/Homological/GroupCohomology/Functoriality.lean`.
Only the results on identifying a layer's coefficients with fixed points, the inverse
conjugation homomorphism and the evaluation of the pullback on 2-cocycles are included.
-/

public section
noncomputable section

namespace TauCeti.ClassFieldTheory.NormalLayer

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] (L : NormalLayer G)

/-- The top subgroup of a layer is normal in the ground subgroup, stated for the underlying
subgroups of `G`: this is the form in which the continuous cohomology of the ground subgroup
`L.ground.toSubgroup` takes it. -/
instance instNormalSubgroupOf : (L.top.toSubgroup.subgroupOf L.ground.toSubgroup).Normal :=
  L.normal

/-- The top subgroup is open in the ground subgroup, so the Galois group, presented as the
quotient of the underlying subgroup `L.ground.toSubgroup` of `G`, is discrete. -/
instance instDiscreteTopologyQuotient :
    DiscreteTopology (L.ground.toSubgroup ⧸ L.top.toSubgroup.subgroupOf L.ground.toSubgroup) :=
  QuotientGroup.discreteTopology
    (L.ground.toSubgroup.subgroupOf_isOpen L.top.toSubgroup L.top.isOpen)

section FixedPoints

variable {F : Formation G} {M : Type} [AddCommGroup M] [DistribMulAction G M] (e : M ≃+ F.toRep.V)
  (he : ∀ (g : G) (x : M), e (g • x) = F.toRep.ρ g (e x))

/-- **The coefficient module of a layer read in a `G`-module**: when the coefficient module of the
formation is read, through an equivariant additive equivalence `e : M ≃+ A`, on a `G`-module `M`,
the coefficient module `A^V` of a layer `V ◁ U` is the subgroup `M^V` of fixed points of its top
subgroup, viewed as a subgroup of the ground subgroup `U`. It only changes the coefficient
dictionary (`coeffFixedPointsEquiv_apply_coe`) and is equivariant for the Galois group of the layer
(`coeffFixedPointsEquiv_ρ`). -/
def coeffFixedPointsEquiv :
    (L.rep F).V ≃+ FixedPoints.addSubgroup (L.top.toSubgroup.subgroupOf L.ground.toSubgroup) M where
  toFun x := ⟨e.symm (x : F.level L.top), (FixedPoints.mem_addSubgroup _ _ _).2 fun v =>
    e.injective <| (he _ _).trans <| by
      rw [e.apply_symm_apply]
      exact (Formation.mem_level _).1 x.2 _ (Subgroup.mem_subgroupOf.1 v.2)⟩
  invFun m := ⟨e m, (Formation.mem_level _).2 fun v hv =>
    (he v m).symm.trans <| congrArg e <|
      (FixedPoints.mem_addSubgroup _ _ _).1 m.2 ⟨⟨v, L.top_le_ground hv⟩, hv⟩⟩
  left_inv _ := Subtype.ext (e.apply_symm_apply _)
  right_inv _ := Subtype.ext (e.symm_apply_apply _)
  map_add' _ _ := Subtype.ext (map_add e.symm _ _)

/-- `coeffFixedPointsEquiv` reads an element of the coefficient module in `M` through `e`. -/
@[simp]
theorem coeffFixedPointsEquiv_apply_coe (x : (L.rep F).V) :
    (L.coeffFixedPointsEquiv e he x : M) = e.symm (x : F.level L.top) :=
  (rfl)

/-- The inverse of `coeffFixedPointsEquiv` reads a fixed point of `M` in the coefficient module
through `e`. -/
@[simp]
theorem coeffFixedPointsEquiv_symm_apply_coe
    (m : FixedPoints.addSubgroup (L.top.toSubgroup.subgroupOf L.ground.toSubgroup) M) :
    ((L.coeffFixedPointsEquiv e he).symm m : F.level L.top) = e m :=
  (rfl)

/-- `coeffFixedPointsEquiv` is equivariant for the Galois group of the layer. -/
@[simp]
theorem coeffFixedPointsEquiv_ρ
    (g : L.ground.toSubgroup ⧸ L.top.toSubgroup.subgroupOf L.ground.toSubgroup)
    (x : (L.rep F).V) :
    L.coeffFixedPointsEquiv e he ((L.rep F).ρ g x) = g • L.coeffFixedPointsEquiv e he x := by
  induction g using QuotientGroup.induction_on with
  | H u =>
    refine Subtype.ext ?_
    rw [coeffFixedPointsEquiv_apply_coe, coe_quotient_smul_fixedPoints_addSubgroup,
      coe_smul_fixedPoints_addSubgroup, coeffFixedPointsEquiv_apply_coe, AddEquiv.symm_apply_eq,
      Subgroup.smul_def, he, AddEquiv.apply_symm_apply]
    exact L.rep_ρ_mk_apply_coe _ u x

end FixedPoints

variable (g : G)

/-- The ground subgroup of the conjugate layer is the conjugate `gUg⁻¹` of the ground subgroup,
read as the image of `U` under conjugation by `g`. -/
theorem toSubgroup_ground_conjugate :
    (L.conjugate g).ground.toSubgroup = L.ground.toSubgroup.map (MulAut.conj g).toMonoidHom := by
  ext x
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply, OpenSubgroup.mem_toSubgroup,
    OpenSubgroup.mem_toSubgroup]
  exact L.mem_ground_conjugate g

/-- Inverse conjugation `v ↦ g⁻¹ v g`, the inverse ground-subgroup equivalence, as a continuous
homomorphism from the ground subgroup `gUg⁻¹` of the conjugate layer to the ground subgroup `U` of
the layer. -/
def conjugateGroundHom : (L.conjugate g).ground.toSubgroup →ₜ* L.ground.toSubgroup where
  toMonoidHom := (L.conjugateGroundEquiv g).symm.toMonoidHom
  continuous_toFun := Topology.IsInducing.subtypeVal.continuous_iff.2 <|
    ((continuous_mul_const g).comp ((continuous_const_mul g⁻¹).comp continuous_subtype_val)).congr
      fun v => (L.conjugateGroundEquiv_symm_apply_coe g v).symm

/-- On elements of `G`, the inverse-conjugation homomorphism is `v ↦ g⁻¹ * v * g`. -/
@[simp]
theorem conjugateGroundHom_apply_coe (v : (L.conjugate g).ground.toSubgroup) :
    (L.conjugateGroundHom g v : G) = g⁻¹ * v * g :=
  L.conjugateGroundEquiv_symm_apply_coe g v

variable {M : Type} [AddMonoid M] [DistribMulAction G M] in
/-- The action of `g` on `M` and inverse conjugation form a compatible pair. -/
theorem conjugateGroundHom_smul (v : (L.conjugate g).ground.toSubgroup) (m : M) :
    DistribSMul.toAddMonoidHom M g (L.conjugateGroundHom g v • m) =
      v • DistribSMul.toAddMonoidHom M g m := by
  rw [DistribSMul.toAddMonoidHom_apply, DistribSMul.toAddMonoidHom_apply, Subgroup.smul_def,
    Subgroup.smul_def, smul_smul, smul_smul]
  congr 1
  rw [conjugateGroundHom_apply_coe]
  group

end TauCeti.ClassFieldTheory.NormalLayer

universe u

open Rep

namespace TauCeti.groupCohomology

open _root_.groupCohomology

variable {k G : Type u} [CommRing k] [Group G]

/-- The pullback of a `2`-cocycle `c` along a compatible pair `(f, φ)` takes the value
`φ (c (f g₁, f g₂))` at `(g₁, g₂)`. Not `@[simp]`: `simp` first rewrites the left-hand side by
Mathlib's `groupCohomology.coe_mapCocycles₂`. -/
theorem mapCocycles₂_apply {H : Type u} [Group H] {A : Rep k H} {B : Rep k G}
    (f : G →* H) (φ : res f A ⟶ B) (c : cocycles₂ A) (q : G × G) :
    (mapCocycles₂ f φ c : G × G → B) q = φ.hom (c (f q.1, f q.2)) :=
  (rfl)

end TauCeti.groupCohomology
