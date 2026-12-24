/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors

Ported for the chain rule from TauCeti revision f74e4de5aba4abe3e6b27b7cc6db2fdef6c49c56.
Source: TauCeti/FieldTheory/FunctionField/Place/Completion/CoefficientField.lean
-/
module

public import SectionConjecture.Ported.TauCeti.FieldTheory.FunctionField.Place.Helpers
public import TauCeti.FieldTheory.FunctionField.Place.Completion.Basic
public import SectionConjecture.Ported.TauCeti.RingTheory.LocalRing.CoefficientField

/-!
# Coefficient fields at separable places

For a place with separable residue field, the residue field embeds over the constants
into the completed valuation ring. Reduction recovers the original residue class.
-/

public section

namespace TauCeti.Place

open IsLocalRing

variable {k F : Type*} [Field k] [Field F] [Algebra k F] (P : Place k F)

variable [Algebra.IsSeparable k P.ResidueField]

/-- Completion does not change the residue field, so it preserves its separability over the
constants. -/
instance isSeparable_completionPlace_residueField :
    Algebra.IsSeparable k P.completionPlace.ResidueField :=
  AlgEquiv.Algebra.isSeparable P.residueFieldEquivCompletion

/-- The residue field of the completion is formally étale over the constants, being separable;
this is the hypothesis under which `TauCeti.residueFieldSection` exists and is unique. -/
instance formallyEtale_completionPlace_residueField :
    Algebra.FormallyEtale k P.completionPlace.ResidueField :=
  Algebra.FormallyEtale.of_isSeparable k _

/-- The **coefficient field** of the completion at a place with separable residue field: the
unique `k`-algebra embedding of the residue field `F_P` into the completed valuation ring whose
reduction is the identification `TauCeti.Place.residueFieldEquivCompletion` of `F_P` with the
residue field of the completion. -/
noncomputable def completionResidueFieldSection :
    P.ResidueField →ₐ[k] P.completionPlace.integers :=
  (residueFieldSection k P.completionPlace.integers).comp
    P.residueFieldEquivCompletion.toAlgHom

/-- The coefficient field of the completion at `P` is the coefficient field of the complete local
ring `𝒪̂_P`, read through the identification of the residue fields. -/
theorem completionResidueFieldSection_apply (a : P.ResidueField) :
    P.completionResidueFieldSection a =
      residueFieldSection k P.completionPlace.integers (P.residueFieldEquivCompletion a) := (rfl)

/-- The coefficient field reduces to the identification of the residue fields. -/
@[simp]
theorem residue_completionResidueFieldSection (a : P.ResidueField) :
    residue P.completionPlace.integers (P.completionResidueFieldSection a) =
      P.residueFieldEquivCompletion a :=
  residue_residueFieldSection k P.completionPlace.integers _

end TauCeti.Place
