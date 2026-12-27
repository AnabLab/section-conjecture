/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs

/-!
# Mapping intermediate fields along inverse equivalences

Ported from the TauCetiProject/TauCeti repository at
`946f51ba1a8d53a65af9af53956768254531a388`, file
`TauCeti/FieldTheory/IntermediateField/Map.lean`.
Only the two inverse laws needed for relative class fields are included.
-/

public section

open scoped IntermediateField

namespace IntermediateField

variable {F K L : Type*} [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L]

/-- Mapping an intermediate field along an algebra equivalence and then along its inverse recovers
the original intermediate field. -/
@[simp]
theorem map_symm_map (e : K ≃ₐ[F] L) (E : IntermediateField F K) :
    (E.map e.toAlgHom).map e.symm.toAlgHom = E := by
  rw [map_map, e.symm_comp, map_id]

/-- Mapping an intermediate field along the inverse of an algebra equivalence and then along the
equivalence is the identity. -/
@[simp]
theorem map_map_symm (e : K ≃ₐ[F] L) (S : IntermediateField F L) :
    (S.map e.symm.toAlgHom).map e.toAlgHom = S :=
  map_symm_map e.symm S

end IntermediateField

end
