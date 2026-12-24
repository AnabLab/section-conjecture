/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors

Ported for the chain rule from TauCeti revision f74e4de5aba4abe3e6b27b7cc6db2fdef6c49c56.
Source: TauCeti/RingTheory/LocalRing/CoefficientField.lean
-/
module

public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Smooth.AdicCompletion

/-!
# Coefficient fields of complete local rings

If the residue field is formally étale over the base field, reduction admits a unique
algebra section. Existence uses formal smoothness and uniqueness uses formal unramifiedness.
-/

public section

namespace TauCeti

open IsLocalRing

section FormallySmooth

variable (k R : Type*) [CommRing k] [CommRing R] [IsLocalRing R] [Algebra k R]
  [IsAdicComplete (maximalIdeal R) R]

/-- The **coefficient field** of a complete local `k`-algebra `R` whose residue field is formally
smooth over `k` (for instance a field separable over a field `k`): a `k`-algebra section
`ResidueField R →ₐ[k] R` of reduction (`TauCeti.residue_residueFieldSection`). When the residue
field is moreover formally unramified over `k` it is the only one
(`TauCeti.eq_residueFieldSection`). -/
noncomputable def residueFieldSection [Algebra.FormallySmooth k (ResidueField R)] :
    ResidueField R →ₐ[k] R :=
  (Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete
    (AlgHom.id k (ResidueField R))).choose

/-- The coefficient field is a section of reduction. -/
@[simp]
theorem residue_residueFieldSection [Algebra.FormallySmooth k (ResidueField R)]
    (a : ResidueField R) : residue R (residueFieldSection k R a) = a :=
  -- `residue R` is the quotient map by `𝔪`, which `Ideal.Quotient.mkₐ k` bundles over `k`.
  AlgHom.congr_fun (Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete
    (AlgHom.id k (ResidueField R))).choose_spec a

/-- The coefficient field is the only `k`-algebra section of reduction when the residue field is
formally étale over `k`. Uniqueness uses only the Krull intersection `⋂ 𝔪 ^ n = 0`. -/
theorem eq_residueFieldSection [Algebra.FormallySmooth k (ResidueField R)]
    [Algebra.FormallyUnramified k (ResidueField R)]
    {s : ResidueField R →ₐ[k] R} (hs : ∀ a, residue R (s a) = a) :
    s = residueFieldSection k R := by
  have hI : ⨅ n : ℕ, maximalIdeal R ^ n = ⊥ := by
    simpa only [smul_eq_mul, Ideal.mul_top] using
      (IsAdicComplete.toIsHausdorff (I := maximalIdeal R) (M := R)).iInf_pow_smul
  -- As above, `residue R` is the quotient map `Ideal.Quotient.mk (maximalIdeal R)`.
  exact Algebra.FormallyUnramified.ext_of_iInf _ hI fun a ↦
    (hs a).trans (residue_residueFieldSection k R a).symm

end FormallySmooth

end TauCeti
