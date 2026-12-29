/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
import TauCeti.Topology.Algebra.Group.TopologicalAbelianization.Lift

/-!
# The cyclotomic character on the abelianization

Ported from the TauCetiProject/TauCeti repository at
`e4721ea70b3301070d39323ed3a4791b423c9e3b`, file
`TauCeti/FieldTheory/Galois/AbsoluteGaloisGroup/Cyclotomic/Character.lean`.
This excerpt adds the continuous character and its lift through the abelianization.
-/

public section

namespace TauCeti

variable (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]

/-- The `p`-adic cyclotomic character on the absolute Galois group of `K`, as a continuous
homomorphism. -/
noncomputable def continuousLocalCyclotomicCharacter :
    Field.absoluteGaloisGroup K →ₜ* ℤ_[p]ˣ :=
  ⟨localCyclotomicCharacter p K, localCyclotomicCharacter_continuous p K⟩

/-- The bundled continuous character takes the values of the cyclotomic character. -/
@[simp]
theorem continuousLocalCyclotomicCharacter_apply (σ : Field.absoluteGaloisGroup K) :
    continuousLocalCyclotomicCharacter p K σ = localCyclotomicCharacter p K σ :=
  (rfl)

/-- The `p`-adic cyclotomic character on the topological abelianization of the absolute Galois
group of `K`, through which the cyclotomic character factors since `ℤ_[p]ˣ` is commutative. -/
noncomputable def abelianizedLocalCyclotomicCharacter :
    Field.absoluteGaloisGroupAbelianization K →ₜ* ℤ_[p]ˣ :=
  TopologicalAbelianization.lift (continuousLocalCyclotomicCharacter p K)

/-- On the class of `σ`, the abelianized cyclotomic character is the cyclotomic character
of `σ`. -/
@[simp]
theorem abelianizedLocalCyclotomicCharacter_mk (σ : Field.absoluteGaloisGroup K) :
    abelianizedLocalCyclotomicCharacter p K (σ : Field.absoluteGaloisGroupAbelianization K) =
      localCyclotomicCharacter p K σ :=
  TopologicalAbelianization.lift_mk _ σ

end TauCeti
