/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import Mathlib.Topology.Algebra.MulAction

/-!
# Continuity of trivial actions

Ported from `TauCeti/Topology/Algebra/ConstMulAction.lean` at TauCeti revision
`42c232351753f8efa24db70069ad189c0c6b22a0`: the one result of that file used by the port of local
Tate duality, absent from the pinned version of that file.
-/

namespace TauCeti

/-- A trivial action, with `g • m = m` for all `g` and `m`, is jointly continuous for any
topologies on the scalars and on the space acted on. -/
theorem continuousSMul_of_forall_smul_eq_self {G M : Type*} [TopologicalSpace G]
    [TopologicalSpace M] [SMul G M] (h : ∀ (g : G) (m : M), g • m = m) : ContinuousSMul G M :=
  ⟨continuous_snd.congr fun p ↦ (h p.1 p.2).symm⟩

end TauCeti
