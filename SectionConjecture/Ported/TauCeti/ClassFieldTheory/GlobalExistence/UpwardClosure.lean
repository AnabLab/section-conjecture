/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

import SectionConjecture.Ported.TauCeti.ClassFieldTheory.GlobalExistence.NormLimitation
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Formation.Reciprocity

/-!
# Upward closure of global norm subgroups

Ported from the TauCetiProject/TauCeti repository at
`946f51ba1a8d53a65af9af53956768254531a388`, file
`TauCeti/NumberTheory/ClassFieldTheory/GlobalExistence/UpwardClosure.lean`.
Includes only upward closure from a Galois layer, used in the Kummer case.
Uses earlier ports without the module system. The versions for arbitrary finite
extensions and for descent are omitted.
-/

noncomputable section

open NumberField

namespace TauCeti.ClassFieldTheory

open NormalLayer GlobalNumberFields

variable {K : Type} [Field K] [NumberField K]

/-- **Upward closure of global norm subgroups.** For a number field `K`, a subgroup of `C_K`
containing the norm subgroup of the finite Galois extension cut out by `V` is the norm subgroup of
a finite abelian extension. -/
theorem exists_abelianLayer_globalNormSubgroup_eq_of_le
    {V : OpenNormalSubgroup (AbsoluteGaloisGroup K)} {N : Subgroup (IdeleClassGroup (𝓞 K) K)}
    (h : globalNormSubgroup K V ≤ N) :
    ∃ W : OpenNormalSubgroup (AbsoluteGaloisGroup K),
      W.IsAbelianClassFieldLayer ∧ globalNormSubgroup K W = N := by
  rw [← (globalGroundOrderIso K).le_iff_le, globalGroundOrderIso_globalNormSubgroup] at h
  obtain ⟨W, hW, -, hWN⟩ := (globalClassFormation K).exists_abelianLayer_normSubgroup_eq_of_le h
  refine ⟨W, hW, (globalGroundOrderIso K).injective ?_⟩
  rw [globalGroundOrderIso_globalNormSubgroup, hWN]

end TauCeti.ClassFieldTheory
