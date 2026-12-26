/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import SectionConjecture.Ported.TauCeti.RingTheory.Norm.Units
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Norms of powers after base change

Ported from the TauCetiProject/TauCeti repository at
`e4721ea70b3301070d39323ed3a4791b423c9e3b`, file
`TauCeti/RingTheory/Norm/Units.lean`.
Only the two inclusions of power subgroups in the norm image are included here.
-/

public section

namespace TauCeti

variable (R : Type*) [CommRing R] {S : Type*} [Ring S] [Algebra R S]

/-- **Powers by a multiple of the rank are norms.** In a free `R`-algebra `S` whose rank divides
`n`, every `n`-th power of a unit of `R` is the norm of a unit of `S`. -/
theorem Algebra.range_powMonoidHom_le_range_normUnits [Module.Free R S] {n : ℕ}
    (hn : Module.finrank R S ∣ n) :
    (powMonoidHom n : Rˣ →* Rˣ).range ≤ (Algebra.normUnits R : Sˣ →* Rˣ).range := by
  rintro _ ⟨a, rfl⟩
  obtain ⟨k, rfl⟩ := hn
  rw [powMonoidHom_apply, pow_mul']
  exact Algebra.pow_finrank_mem_range_normUnits R (a ^ k)

section BaseChange

open scoped TensorProduct

variable (S) [Module.Free R S]

/-- **Powers by the rank are norms after base change.** For a free `R`-algebra `S` and any
commutative `R`-algebra `F`, a `Module.finrank R S`-th power in `Fˣ` is the norm of a unit of
`F ⊗[R] S`. When `F` is nontrivial, base change preserves the rank. If `S` is not module-finite
over `R`, the exponent is `0` and the statement is trivial. -/
theorem Algebra.range_powMonoidHom_le_range_normUnits_baseChange
    (F : Type*) [CommRing F] [Algebra R F] :
    (powMonoidHom (Module.finrank R S) : Fˣ →* Fˣ).range ≤
      (Algebra.normUnits F (S := F ⊗[R] S)).range := by
  nontriviality F
  have : Nontrivial R := (algebraMap R F).domain_nontrivial
  exact Algebra.range_powMonoidHom_le_range_normUnits F (by rw [Module.finrank_baseChange])

end BaseChange

end TauCeti
