/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Torsion
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Local.Symbol

/-!
# Kummer-cup Brauer classes

Ported from `TauCeti/NumberTheory/ClassFieldTheory/Brauer/Kummer/Basic.lean` at TauCeti revision
`42c232351753f8efa24db70069ad189c0c6b22a0`.

A primitive root of unity selects a pairing on Kummer coefficients. The cup of two Kummer
classes, followed by the coefficient inclusion into the Brauer group, defines `kummerBrauerClass`.
This file records its bilinearity, antisymmetry, torsion and Steinberg relation.

## References

* J.-P. Serre, *Local Fields*, Chapter XIV, §2.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, second edition, (6.2.1).
-/


noncomputable section

namespace TauCeti.ClassFieldTheory

universe u

variable {K : Type u} [Field K]

variable {n : ℕ} [NeZero n] (ζ : K) (hζ : IsPrimitiveRoot ζ n)

/-- The Brauer class of the cup of two Kummer classes, using the pairing selected by `ζ`. -/
def kummerBrauerClass (a b : Kˣ) : Br K :=
  h2MuToBr n K ((kummerCupPairing ζ hζ).cup 1 1
    (kummerClass K hζ.neZero'.out.isUnit a) (kummerClass K hζ.neZero'.out.isUnit b))

/-- The Kummer-cup Brauer class is the canonical cup followed by the coefficient inclusion. -/
theorem kummerBrauerClass_def (a b : Kˣ) :
    kummerBrauerClass ζ hζ a b =
      h2MuToBr n K ((kummerCupPairing ζ hζ).cup 1 1
        (kummerClass K hζ.neZero'.out.isUnit a) (kummerClass K hζ.neZero'.out.isUnit b)) :=
  (rfl)

end TauCeti.ClassFieldTheory
