/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

import SectionConjecture.Ported.TauCeti.ClassFieldTheory.ClassFields.HilbertTower

/-!
# The idelic principal ideal theorem

Ported from the TauCetiProject/TauCeti repository at
`946f51ba1a8d53a65af9af53956768254531a388`, file
`TauCeti/NumberTheory/ClassFieldTheory/ClassFields/PrincipalIdeal.lean`.
Only the idelic form is needed for S-idèles. Uses earlier ports without the module system.
-/

open IntermediateField IsDedekindDomain NumberField
open scoped nonZeroDivisors

namespace TauCeti.ClassFieldTheory

open GlobalNumberFields

/-- **Idelic form of the principal ideal theorem.** Every idele class of a number field `K`,
extended to its Hilbert class field `H`, belongs to the trivial-modulus ray subgroup of `H`. -/
theorem ideleClassExtension_hilbertClassField_mem_raySubgroup (K : Type) [Field K] [NumberField K]
    (c : IdeleClassGroup (𝓞 K) K) :
    ideleClassExtension K (hilbertClassField K) c ∈
      raySubgroup (Modulus.one (hilbertClassField K)) := by
  let H := hilbertClassField K
  let H₂ := hilbertClassFieldOver K H
  let _ := algebraRayClassFieldOver K (Modulus.one H)
  have := isScalarTower_right_rayClassFieldOver K (Modulus.one H)
  rw [← range_ideleClassNormMap_rayClassFieldOver K (Modulus.one H)]
  exact ideleClassExtension_mem_range_ideleClassNormMap_of_isGalois_of_unramified H₂
    (fun w ↦ isUnramifiedAt_hilbertClassFieldOver_of_isUnramifiedAt K H
      (isUnramifiedAt_hilbertClassField K _)) c

end TauCeti.ClassFieldTheory
