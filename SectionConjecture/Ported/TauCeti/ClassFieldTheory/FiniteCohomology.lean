/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import SectionConjecture.Ported.TauCeti.FieldTheory.DiscreteGalRep
import TauCeti.NumberTheory.ClassFieldTheory.FiniteCohomology

/-!
# Finiteness of explicit `H¹` of a finite Galois module over a local field

Ported from `TauCeti/NumberTheory/ClassFieldTheory/FiniteCohomology/Basic.lean` at TauCeti revision
`42c232351753f8efa24db70069ad189c0c6b22a0`: the explicit-cochain form of the finiteness of `H¹`,
which the pinned `TauCeti/NumberTheory/ClassFieldTheory/FiniteCohomology.lean` lacks. The finiteness
of `Hⁱ(G_F, A)` for `i ≤ 1`, `TauCeti.ClassFieldTheory.finite_continuousCohomology_of_le_one`, is
taken from the pinned file.

## Main results

* `TauCeti.ClassFieldTheory.finite_H1_of_nsmul_eq_zero`: explicit `H¹(G_F, M)` is finite for
  every finite discrete `G_F`-module `M` whose exponent is nonzero in `F`.
-/

noncomputable section

namespace TauCeti.ClassFieldTheory

open ContCohomology TauCeti.ContinuousCohomology

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}

attribute [local instance] TopRep.distribMulAction

/-- **Finiteness of explicit `H¹` (by exponent).** Let `F` be a nonarchimedean local field and `n`
a natural number nonzero in `F`. For every finite discrete `G_F`-module `M` killed by `n`,
`H¹(G_F, M)` is finite. -/
theorem finite_H1_of_nsmul_eq_zero (hn : (n : F) ≠ 0)
    (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (AbsoluteGaloisGroup F) M] [ContinuousSMul (AbsoluteGaloisGroup F) M]
    [Finite M] (hM : ∀ x : M, n • x = 0) :
    Finite (H1 (AbsoluteGaloisGroup F) M) := by
  suffices h : ∀ [Module (ZMod n) M], Finite (H1 (AbsoluteGaloisGroup F) M) by
    let : Module (ZMod n) M := AddCommGroup.zmodModule hM
    exact h
  intro _
  let A := galRepOfModule (ZMod n) F M
  have : Finite (continuousCohomology 1 A) :=
    finite_continuousCohomology_of_le_one hn A (isSmoothDiscrete_galRepOfModule (ZMod n) F M) le_rfl
  exact Finite.of_equiv _ (galRepOfModuleH1Equiv (ZMod n) F M).symm.toEquiv

end TauCeti.ClassFieldTheory
