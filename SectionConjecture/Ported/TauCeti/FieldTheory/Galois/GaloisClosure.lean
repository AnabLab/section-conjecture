/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.GaloisClosure

/-!
# The normal closure of a finite intermediate field

Ported from the TauCetiProject/TauCeti repository at
`e344229b94d169168c4cc1a09eaaf5f207ec1afc`, file
`TauCeti/FieldTheory/Galois/GaloisClosure.lean`.
Only the construction of the normal closure and the inclusion are needed here.

Every finite intermediate field of a Galois extension is contained in its normal
closure, a finite Galois intermediate field.
-/

public section

namespace FiniteGaloisIntermediateField

variable (k : Type*) {K : Type*} [Field k] [Field K] [Algebra k K] [IsGalois k K]
  (L : IntermediateField k K) [FiniteDimensional k L]

/-- **The normal closure of a finite intermediate field** `L` of a Galois extension `K/k`, as a
finite Galois intermediate field. -/
noncomputable def normalClosure : FiniteGaloisIntermediateField k K where
  toIntermediateField := IntermediateField.normalClosure k L K
  finiteDimensional := normalClosure.is_finiteDimensional k L K
  isGalois := IsGalois.normalClosure k L K

/-- The underlying intermediate field of `normalClosure k L` is the normal closure of `L`. -/
@[simp]
theorem normalClosure_toIntermediateField :
    (normalClosure k L).toIntermediateField = IntermediateField.normalClosure k L K :=
  (rfl)

/-- A finite intermediate field lies in its normal closure. -/
theorem le_normalClosure : L ≤ (normalClosure k L).toIntermediateField :=
  IntermediateField.le_normalClosure L

end FiniteGaloisIntermediateField
