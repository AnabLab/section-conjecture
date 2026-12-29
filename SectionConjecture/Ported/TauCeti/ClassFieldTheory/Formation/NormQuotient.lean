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

public import TauCeti.NumberTheory.ClassFieldTheory.Formation.GroundNorm

/-!
# The norm quotient through a ground-level equivalence

Ported from the TauCetiProject/TauCeti repository at
`e4721ea70b3301070d39323ed3a4791b423c9e3b`, file
`TauCeti/NumberTheory/ClassFieldTheory/Formation/Basic.lean`.
Includes the ground-level equivalence, descent to the norm quotient and the
top-level norm formula from `TauCeti/NumberTheory/ClassFieldTheory/Formation/GroundNorm.lean`
at the same commit.
-/

public noncomputable section

namespace TauCeti.ClassFieldTheory.Formation

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] (F : Formation G) {W' : OpenSubgroup G}

/-- The norm from a level to the level of the whole group `G` is the sum of the translates by
representatives of the cosets of `W'` in `G`: `N_{G/W'} x = ∑ ρ(g) x` over the representatives
`g = q.out` of the cosets `q ∈ G/W'`. -/
theorem levelNorm_top_apply_coe (h : W' ≤ ⊤) (x : F.level W') :
    (dsimp% only (F.levelNorm h x : F.toRep.V)) =
      ∑ᶠ q : G ⧸ W'.toSubgroup, F.toRep.ρ (q.out : G) x := by
  -- The cosets of `W'` in `⊤` are the cosets of `W'` in `G`.
  let e : (⊤ : OpenSubgroup G).toSubgroup ⧸
      W'.toSubgroup.subgroupOf (⊤ : OpenSubgroup G).toSubgroup ≃ G ⧸ W'.toSubgroup :=
    Quotient.congr Subgroup.topEquiv.toEquiv fun _ _ => by
      simp [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf]
  rw [levelNorm_apply_coe, ← finsum_comp_equiv e]
  refine finsum_congr fun q => ?_
  -- The representatives of `q` and of `e q` differ by an element of `W'`, which fixes `x`.
  obtain ⟨w, hw⟩ : ∃ w : W'.toSubgroup, ((e q).out : G) = (q.out : G) * w := by
    have he : e q = QuotientGroup.mk (q.out : G) := by
      conv_lhs => rw [← q.out_eq']
      rw [Quotient.mk''_eq_mk, Quotient.congr_mk, MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe,
        Subgroup.topEquiv_apply]
    refine ⟨⟨_, QuotientGroup.eq.1 (he.symm.trans (e q).out_eq.symm)⟩, ?_⟩
    rw [mul_inv_cancel_left]
  rw [hw, map_mul, Module.End.mul_apply, F.mem_level.1 x.2 w w.2]

end TauCeti.ClassFieldTheory.Formation

namespace TauCeti.ClassFieldTheory.NormalLayer

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] (L : NormalLayer G)
variable (F : Formation G)

/-- The ground level of the layer `V ◁ G` of an open normal subgroup `V` is the level `A^G` of the
whole group. -/
def groundEquivOfOpenNormal (F : Formation G) (V : OpenNormalSubgroup G) :
    F.level ⊤ ≃ₗ[ℤ] F.level (ofOpenNormal V).ground :=
  LinearEquiv.ofEq _ _ (congrArg F.level (ground_ofOpenNormal V).symm)

/-- The identification of `A^G` with the ground level of `V ◁ G` moves no element of the ambient
module. -/
@[simp]
theorem groundEquivOfOpenNormal_apply_coe (F : Formation G) (V : OpenNormalSubgroup G)
    (a : F.level ⊤) : (dsimp% only (groundEquivOfOpenNormal F V a : F.toRep.V)) = a :=
  (rfl)

section GroundEquiv

variable {A : Type*} [Group A] {N : Subgroup A} (e : Additive A ≃+ F.level L.ground)

/-- The map `A → A^U / N_{U/V}(A^V)` through an identification `e` of `A` with the ground level,
written multiplicatively. -/
private def groundNormQuotientHom : A →* Multiplicative (L.NormQuotient F) :=
  AddMonoidHom.toMultiplicativeRight ((L.normQuotientMk F).toAddMonoidHom.comp e.toAddMonoidHom)

private theorem groundNormQuotientHom_apply (a : A) :
    L.groundNormQuotientHom F e a = Multiplicative.ofAdd (L.normQuotientMk F (e (.ofMul a))) :=
  (rfl)

private theorem ker_groundNormQuotientHom (hN : ∀ a, e (.ofMul a) ∈ L.normSubgroup F ↔ a ∈ N) :
    N = (L.groundNormQuotientHom F e).ker := by
  ext a
  rw [MonoidHom.mem_ker, ← hN, groundNormQuotientHom_apply, ofAdd_eq_one, normQuotientMk_apply,
    Submodule.Quotient.mk_eq_zero]

private theorem surjective_groundNormQuotientHom :
    Function.Surjective (L.groundNormQuotientHom F e) := fun z ↦ by
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ z.toAdd
  obtain ⟨a, rfl⟩ := e.surjective x
  refine ⟨a.toMul, ?_⟩
  rw [groundNormQuotientHom_apply, ofMul_toMul, normQuotientMk_apply, hx, ofAdd_toAdd]

/-- **The norm quotient read through an identification of the ground level**: if `e` identifies a
group `A` with the ground level `A^U` of the layer and carries the normal subgroup `N` onto the
norm subgroup `N_{U/V}(A^V)`, then `e` descends to an identification of `A / N` with the norm
quotient. -/
def normQuotientEquivOfGroundEquiv [N.Normal] (hN : ∀ a, e (.ofMul a) ∈ L.normSubgroup F ↔ a ∈ N) :
    Additive (A ⧸ N) ≃+ L.NormQuotient F :=
  MulEquiv.toAdditiveLeft
    ((QuotientGroup.quotientMulEquivOfEq (L.ker_groundNormQuotientHom F e hN)).trans
      (QuotientGroup.quotientKerEquivOfSurjective _ (L.surjective_groundNormQuotientHom F e)))

/-- `normQuotientEquivOfGroundEquiv` sends the class of `a ∈ A` to the class of `e a` in the norm
quotient. -/
@[simp]
theorem normQuotientEquivOfGroundEquiv_mk [N.Normal]
    (hN : ∀ a, e (.ofMul a) ∈ L.normSubgroup F ↔ a ∈ N) (a : A) :
    L.normQuotientEquivOfGroundEquiv F e hN (.ofMul (a : A ⧸ N)) =
      L.normQuotientMk F (e (.ofMul a)) := by
  rw [normQuotientEquivOfGroundEquiv, QuotientGroup.quotientKerEquivOfSurjective,
    AddEquiv.toMultiplicativeRight_symm_apply_apply, toMul_ofMul, MulEquiv.trans_apply,
    QuotientGroup.quotientMulEquivOfEq_mk, QuotientGroup.quotientKerEquivOfRightInverse_apply,
    QuotientGroup.kerLift_mk, groundNormQuotientHom_apply, toAdd_ofAdd]

end GroundEquiv

end TauCeti.ClassFieldTheory.NormalLayer
