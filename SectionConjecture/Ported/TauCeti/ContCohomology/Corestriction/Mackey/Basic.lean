/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Mackey

/-!
# Application of the degree-two Mackey summand

Ported from the TauCetiProject/TauCeti repository at
`e4721ea70b3301070d39323ed3a4791b423c9e3b`, file
`TauCeti/RepresentationTheory/Homological/ContCohomology/Corestriction/Mackey/Basic.lean`.
The pinned Mackey module supplies the definitions and the double coset formula.
This excerpt adds the evaluation lemma for the degree-two summand.
The proof reduces to cocycles, using the three evaluation lemmas on the pin.
-/

public section

universe u v

namespace TauCeti.ContCohomology

variable (G : Type u) [Group G] (M : Type v) [AddCommGroup M] [DistribMulAction G M]
  (U V : Subgroup G)
variable [U.FiniteIndex]
variable [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousSMul G M]
  (hU : IsOpen (U : Set G))

/-- The degree-two Mackey summand is the corestriction from the Mackey subgroup of the pullback
along conjugation by `s`. -/
theorem explicitMackeyTerm2_apply (s : G) (x : H2 U M) :
    explicitMackeyTerm2 G M U V hU s x =
      explicitCor2 V M ((mackeySubgroup s U V).subgroupOf V)
        (U.isOpen_mackeySubgroup_subgroupOf V hU s)
        (explicitMap2 U M ((mackeySubgroup s U V).subgroupOf V) M (U.continuousMackeyToH V s)
          (DistribSMul.toAddMonoidHom M s) ((continuous_const_smul s).congr fun _ => rfl)
          (smul_continuousMackeyToH_smul G M U V s) x) := by
  induction x using QuotientAddGroup.induction_on with
  | H c => rw [explicitMackeyTerm2_mk, explicitMap2_mk, explicitCor2_mk]

end TauCeti.ContCohomology
