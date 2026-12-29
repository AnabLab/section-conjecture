/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Formation.TrivialLayer
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Formation

/-!
# Class formations over a trivial group

Ported from the TauCetiProject/TauCeti repository at
`e4721ea70b3301070d39323ed3a4791b423c9e3b`, file
`TauCeti/NumberTheory/ClassFieldTheory/Formation/TrivialLayer.lean`.
Only the cohomology of trivial layers and the subsingleton construction are
ported here. Inflation from an open trivial subgroup is from
`TauCeti/NumberTheory/ClassFieldTheory/Brauer/Formation.lean` at the same revision.
-/

public noncomputable section

namespace TauCeti.ClassFieldTheory

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]

namespace NormalLayer

variable (L : NormalLayer G)

/-- Every layer over a subsingleton group is trivial. -/
theorem top_eq_ground_of_subsingleton [Subsingleton G] : L.top = L.ground := by
  apply le_antisymm L.top_le_ground
  intro g _
  rw [Subsingleton.elim g 1]
  exact one_mem L.top

variable (F : Formation G)

/-- The positive-degree cohomology of a layer whose top and ground subgroups agree vanishes. -/
theorem subsingleton_H_succ_of_top_eq_ground (hL : L.top = L.ground) (n : ℕ) :
    Subsingleton (L.H F (n + 1)) := by
  let _ : Subsingleton L.Gal := L.subsingleton_gal_of_top_eq_ground hL
  exact ModuleCat.subsingleton_of_isZero (isZero_groupCohomology_succ_of_subsingleton (L.rep F) n)

end NormalLayer

namespace ClassFormation

variable {F : Formation G}

/-- The canonical class formation on a formation over a subsingleton profinite group. Every layer
is trivial, its positive-degree cohomology vanishes, and its invariant map is consequently zero. -/
def ofSubsingleton (F : Formation G) [Subsingleton G] : ClassFormation F where
  subsingleton_h1 L := by
    simpa using L.subsingleton_H_succ_of_top_eq_ground F L.top_eq_ground_of_subsingleton 0
  inv _ := 0
  inv_injective L := by
    let _ := L.subsingleton_H_succ_of_top_eq_ground F L.top_eq_ground_of_subsingleton 1
    exact fun _ _ _ ↦ Subsingleton.elim _ _
  range_inv L := by
    rw [L.degree_eq_one_of_top_eq_ground L.top_eq_ground_of_subsingleton]
    ext x
    simp [AddSubgroup.torsionBy, eq_comm]
  inv_restrict _ _ := by simp
  inv_infl _ _ := by simp
  inv_conj _ _ _ := by simp

/-- The invariant maps of the canonical class formation over a subsingleton group are zero. -/
@[simp]
theorem ofSubsingleton_inv_apply [Subsingleton G] (F : Formation G) (L : NormalLayer G)
    (x : L.H F 2) : (ofSubsingleton F).inv L x = 0 := by
  simp [ofSubsingleton]

end ClassFormation

open _root_.groupCohomology ContCohomology

variable {K : Type} [Field K]

variable (V : OpenNormalSubgroup (AbsoluteGaloisGroup K))

variable {V} in
/-- If the trivial subgroup is open, its layer contains every Brauer class. -/
theorem brInfl_surjective_of_toSubgroup_eq_bot
    (hV : V.toSubgroup = ⊥) : Function.Surjective (brInfl V) := by
  intro x
  obtain ⟨U, y, hy⟩ := exists_brLevelInfl_eq x
  have hVU : V ≤ U := by
    intro g hg
    have hg' : g ∈ V.toSubgroup := hg
    have hg1 : g = 1 := by simpa [hV] using hg'
    rw [hg1]
    exact one_mem U
  refine ⟨(layerBrLevelEquiv V).symm
    (explicitFiniteQuotientTransition2 _ (UnitsCoeff K) U V hVU y), ?_⟩
  rw [brInfl_apply, AddEquiv.apply_symm_apply,
    brLevelInfl_explicitFiniteQuotientTransition2 hVU, hy]

end TauCeti.ClassFieldTheory
