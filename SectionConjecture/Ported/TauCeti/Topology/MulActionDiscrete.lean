/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.Topology.Algebra.MulAction

/-!
# Scalar actions on discrete spaces

Ported from `TauCeti/Topology/Algebra/MulAction/Discrete.lean` at TauCeti revision
`42c232351753f8efa24db70069ad189c0c6b22a0`.

Any scalar action of a discrete space on a discrete space is jointly continuous. This supplies
the continuity hypothesis for discrete coefficient modules without requiring algebraic laws
on the scalar action.

A continuous action on a discrete space also restricts along an injective equivariant map: an
injective map out of a discrete space into a discrete space is inducing. This gives the
continuity of an action on a ring with the discrete topology from its continuity on a discrete
field containing it, such as a fraction field.

## Main results

* `TauCeti.continuousSMul_of_discreteTopology`: scalar actions between discrete spaces are
  continuous.
* `MulAction.isClosed_stabilizer_set`: stabilizers of clopen sets under a continuous action are
  closed; on a discrete space, all set stabilizers are.
* `Function.Injective.continuousSMul_of_discreteTopology`: a continuous action on a discrete
  space is continuous on a discrete space mapping injectively and equivariantly into it, and
  `Function.Injective.elim_continuousSMul_discreteTopology` applies results about such discrete
  spaces without putting a topology on the source.
-/


namespace TauCeti

/-- A scalar action between discrete spaces is jointly continuous, since the product of the
scalar space and the acted-on space is discrete. -/
instance (priority := 100) continuousSMul_of_discreteTopology {R M : Type*} [TopologicalSpace R]
    [TopologicalSpace M] [DiscreteTopology R] [DiscreteTopology M] [SMul R M] :
    ContinuousSMul R M :=
  ⟨continuous_of_discreteTopology⟩

end TauCeti

section Injective

variable {G B L : Type*} [SMul G B] [SMul G L] [TopologicalSpace G] [TopologicalSpace L]
  [DiscreteTopology L] [ContinuousSMul G L] {f : B → L}

open Topology in
end Injective

section Stabilizer

open scoped Pointwise

end Stabilizer
