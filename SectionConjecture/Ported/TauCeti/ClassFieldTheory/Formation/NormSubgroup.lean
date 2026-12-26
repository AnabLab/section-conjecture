/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/

import TauCeti.NumberTheory.ClassFieldTheory.Formation.NormLimitation
import TauCeti.NumberTheory.ClassFieldTheory.Formation.TrivialLayer
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Formation.AbsoluteArtinMap

/-!
# Norm subgroups on the common ground level

Ported from the TauCetiProject/TauCeti repository at
`e4721ea70b3301070d39323ed3a4791b423c9e3b`, file
`TauCeti/NumberTheory/ClassFieldTheory/Formation/NormLimitation.lean`.
The lattice and refinement lemmas are from the same revision in
`TauCeti/Topology/Algebra/Group/OpenNormalSubgroup.lean`,
`TauCeti/NumberTheory/ClassFieldTheory/Formation/AbelianLayer.lean` and
`TauCeti/NumberTheory/ClassFieldTheory/Formation/Refinement.lean`.
Includes the ground-level norm subgroups and their comparison with the level norm.
The norm limitation formula on the common ground level is named
`ClassFormation.groundNormSubgroup_maximalAbelianLayer` here. Its proof uses the
pinned `ClassFormation.normSubgroup_maximalAbelianLayer` on the map between levels.
Uses an earlier port without the module system.
-/

noncomputable section

namespace OpenNormalSubgroup

section Lattice

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The underlying subgroup of the intersection of two open normal subgroups is the intersection
of the underlying subgroups. -/
@[simp]
theorem toSubgroup_inf (U V : OpenNormalSubgroup G) :
    (U ⊓ V).toSubgroup = U.toSubgroup ⊓ V.toSubgroup :=
  (rfl)

/-- The underlying subgroup of the join of two open normal subgroups is the join of the underlying
subgroups. -/
@[simp]
theorem toSubgroup_sup [SeparatelyContinuousMul G] (U V : OpenNormalSubgroup G) :
    (U ⊔ V).toSubgroup = U.toSubgroup ⊔ V.toSubgroup :=
  (rfl)

end Lattice

section AbelianLayer

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A layer subgroup containing an abelian layer subgroup is abelian: a subextension of an
abelian extension is abelian. -/
theorem IsAbelianClassFieldLayer.mono {U V : OpenNormalSubgroup G}
    (hU : U.IsAbelianClassFieldLayer) (h : U ≤ V) : V.IsAbelianClassFieldLayer :=
  fun _ hx ↦ h (hU hx)

/-- The intersection of two abelian layer subgroups is abelian: the compositum of two abelian
extensions is abelian. -/
theorem IsAbelianClassFieldLayer.inf {V W : OpenNormalSubgroup G}
    (hV : V.IsAbelianClassFieldLayer) (hW : W.IsAbelianClassFieldLayer) :
    (V ⊓ W).IsAbelianClassFieldLayer :=
  fun _ hx ↦ ⟨hV hx, hW hx⟩

/-- The maximal abelian sublayer of a join is the join of the maximal abelian sublayers: the
maximal abelian subextension of an intersection of two finite Galois extensions is the
intersection of their maximal abelian subextensions. -/
@[simp]
theorem maximalAbelianLayer_sup (V W : OpenNormalSubgroup G) :
    maximalAbelianLayer (V ⊔ W) = maximalAbelianLayer V ⊔ maximalAbelianLayer W :=
  toSubgroup_injective <| by
    simp only [toSubgroup_maximalAbelianLayer, toSubgroup_sup]
    exact sup_sup_distrib_right _ _ _

end AbelianLayer

end OpenNormalSubgroup

namespace TauCeti.ClassFieldTheory

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]

attribute [local instance] TopRep.distribMulAction Subgroup.fintypeQuotientOfFiniteIndex

namespace LayerRefinement

/-- For nested open normal subgroups `V' ≤ V`, the class of `w ∈ G` in the Galois group `G ⧸ V'`
dies in `G ⧸ V` exactly when `w ∈ V`. -/
theorem galHom_ofOpenNormal_mk_eq_one_iff {V V' : OpenNormalSubgroup G} (h : V' ≤ V)
    (w : (NormalLayer.ofOpenNormal V').ground) :
    (ofOpenNormal h).galHom (QuotientGroup.mk w) = 1 ↔ (w : G) ∈ V := by
  rw [galHom_mk_eq_one_iff, NormalLayer.top_ofOpenNormal]
  -- Membership in an open normal subgroup is membership in its underlying open subgroup.
  exact Iff.rfl

end LayerRefinement

namespace NormalLayer

variable (L : NormalLayer G) (F : Formation G)

/-- **A norm from a layer is a norm from every intermediate level.** If `V ≤ W ≤ U` for the layer
`V ◁ U`, then `N_{U/V}(A^V) ⊆ N_{U/W}(A^W)`, the subgroup `W` not being required to be normal in
`U`: in field notation, for `F ⊆ E ⊆ K` with `K/F` Galois, a norm from `K` is a norm from `E`. -/
theorem normSubgroup_le_range_levelNorm {W : OpenSubgroup G} (hT : L.top ≤ W)
    (hW : W ≤ L.ground) : (L.normSubgroup F).toAddSubgroup ≤ (F.levelNorm hW).range := by
  intro y hy
  obtain ⟨x, rfl⟩ := (L.mem_normSubgroup F).1 hy
  refine ⟨F.levelNorm hT x, ?_⟩
  rw [← AddMonoidHom.comp_apply, ← F.levelNorm_trans, ← toAddMonoidHom_norm,
    LinearMap.toAddMonoidHom_coe]

end NormalLayer

/-! ### The norm subgroups of the layers of open normal subgroups -/

namespace Formation

variable (F : Formation G)

/-- The **norm subgroup** of the layer `V ◁ G` of an open normal subgroup `V`, read in the level
`A^G` of the whole group through `NormalLayer.groundEquivOfOpenNormal`. In field notation it is
`N_{L/K}(A_L) ⊆ A_K` for the finite Galois extension `L/K` cut out by `V`. Unlike
`NormalLayer.normSubgroup`, which lives in the ground level of its own layer, these subgroups share
one carrier, so the norm subgroups of different `V` can be compared. -/
def normSubgroup (V : OpenNormalSubgroup G) : Submodule ℤ (F.level ⊤) :=
  ((NormalLayer.ofOpenNormal V).normSubgroup F).comap
    (NormalLayer.groundEquivOfOpenNormal F V).toLinearMap

variable {F} in
/-- An element of `A^G` lies in the norm subgroup of `V` exactly when, read in the ground level of
the layer `V ◁ G`, it lies in the norm subgroup of that layer. -/
theorem mem_normSubgroup {V : OpenNormalSubgroup G} {a : F.level ⊤} :
    a ∈ F.normSubgroup V ↔
      NormalLayer.groundEquivOfOpenNormal F V a ∈ (NormalLayer.ofOpenNormal V).normSubgroup F :=
  Iff.rfl

variable {F} in
/-- For `V' ≤ V`, an element of `A^G` lies in the norm subgroup of `V` exactly when, read in the
ground level of the finer layer `V' ◁ G`, it lies in the norm subgroup of `V ◁ G` moved there by
the ground-level identification of the refinement. -/
theorem mem_normSubgroup_iff_mem_map {V V' : OpenNormalSubgroup G} (h : V' ≤ V)
    {a : F.level ⊤} :
    a ∈ F.normSubgroup V ↔ NormalLayer.groundEquivOfOpenNormal F V' a ∈
      ((NormalLayer.ofOpenNormal V).normSubgroup F).map
        ((LayerRefinement.ofOpenNormal h).groundEquiv F).toLinearMap := by
  rw [mem_normSubgroup, ← LayerRefinement.groundEquiv_groundEquivOfOpenNormal F h a]
  exact ⟨fun ha ↦ ⟨_, ha, rfl⟩,
    fun ⟨_, hy, hya⟩ ↦ (LayerRefinement.groundEquiv _ F).injective hya ▸ hy⟩

/-- **Norm subgroups are monotone in the open normal subgroup.** If `V' ≤ V`, then the extension
cut out by `V'` contains the one cut out by `V`, and every norm from the larger extension is a norm
from the smaller one. -/
theorem normSubgroup_mono : Monotone F.normSubgroup := fun _ _ h _ ha ↦
  (mem_normSubgroup_iff_mem_map h).2 ((LayerRefinement.ofOpenNormal h).normSubgroup_le_map F ha)

/-- **The layer of the whole group has the whole level `A^G` as its norm subgroup**: it cuts out the
ground field itself, whose norm to itself is the identity. -/
@[simp]
theorem normSubgroup_top : F.normSubgroup (openNormalSubgroupTop G) = ⊤ := by
  have hV : (NormalLayer.ofOpenNormal (openNormalSubgroupTop G)).top =
      (NormalLayer.ofOpenNormal (openNormalSubgroupTop G)).ground := by
    rw [NormalLayer.top_ofOpenNormal, NormalLayer.ground_ofOpenNormal]
    exact OpenSubgroup.toSubgroup_injective (openNormalSubgroupTop_toSubgroup G)
  rw [normSubgroup, NormalLayer.normSubgroup_eq_top_of_top_eq_ground _ F hV, Submodule.comap_top]

/-- **A norm from the layer of `V` is a norm from every open subgroup containing `V`.** For an open
subgroup `W ≥ V`, not necessarily normal, the norm subgroup of `V ◁ G` lies in the image of the
norm `N_{G/W} : A^W → A^G`: in field notation, for a finite extension `E/K` inside the Galois
extension `L/K` cut out by `V`, `N_{L/K}(A_L) ⊆ N_{E/K}(A_E)`. -/
theorem normSubgroup_le_range_levelNorm {V : OpenNormalSubgroup G} {W : OpenSubgroup G}
    (h : V.toOpenSubgroup ≤ W) :
    (F.normSubgroup V).toAddSubgroup ≤ (F.levelNorm (le_top : W ≤ ⊤)).range := by
  intro a ha
  have hW : W ≤ (NormalLayer.ofOpenNormal V).ground := by
    rw [NormalLayer.ground_ofOpenNormal]
    exact le_top
  obtain ⟨y, hy⟩ := NormalLayer.normSubgroup_le_range_levelNorm _ F
    (by rwa [NormalLayer.top_ofOpenNormal]) hW (mem_normSubgroup.1 ha)
  refine ⟨y, Subtype.ext ?_⟩
  -- The ground subgroup of `V ◁ G` is `⊤` only propositionally, so the norm from `A^W` to it and
  -- the norm from `A^W` to `A^G` are compared on the ambient module after substituting.
  have key : ∀ {U U' : OpenSubgroup G} (_ : U = U') (hU : W ≤ U) (hU' : W ≤ U'),
      (F.levelNorm hU y : F.toRep.V) = (F.levelNorm hU' y : F.toRep.V) := by
    rintro U _ rfl hU hU'
    rfl
  rw [key (NormalLayer.ground_ofOpenNormal V).symm le_top hW, hy,
    NormalLayer.groundEquivOfOpenNormal_apply_coe]

end Formation

namespace ClassFormation

variable {F : Formation G} (cf : ClassFormation F)

include cf in
/-- **Norm limitation.** In a class formation, the layer `V ◁ G` of an open normal subgroup and
its maximal abelian sublayer `V · closure [G, G]` have the same norm subgroup in `A^G`: the norm
group of a finite Galois extension is the norm group of its maximal abelian subextension. -/
theorem groundNormSubgroup_maximalAbelianLayer (V : OpenNormalSubgroup G) :
    F.normSubgroup V.maximalAbelianLayer = F.normSubgroup V := by
  ext x
  rw [Formation.mem_normSubgroup_iff_mem_map V.le_maximalAbelianLayer,
    cf.normSubgroup_maximalAbelianLayer, Formation.mem_normSubgroup]

end ClassFormation

end TauCeti.ClassFieldTheory
