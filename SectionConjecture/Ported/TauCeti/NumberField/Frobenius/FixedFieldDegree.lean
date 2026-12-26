/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup
public import TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup
import TauCeti.NumberTheory.NumberField.Frobenius.FixedField.Inertia

/-!
# Decomposition groups and the local degree of a fixed field

Ported from the TauCetiProject/TauCeti repository at
`e4721ea70b3301070d39323ed3a4791b423c9e3b`, files
`TauCeti/NumberTheory/NumberField/Frobenius/DecompositionGroup.lean`,
`TauCeti/NumberTheory/NumberField/LocalGlobal/DecompositionGroup.lean`,
`TauCeti/RingTheory/Frobenius.lean`.
Includes the two fixed-field formulas and the criterion that a subgroup contains the
decomposition group if it contains every Frobenius at a prime.
-/

public noncomputable section

open Ideal Module NumberField IsDedekindDomain
open scoped NumberField Pointwise AdicCompletionExtension

namespace Ideal

/-- **A Frobenius times an inertia element is a Frobenius.** If `σ` is an arithmetic Frobenius at
a prime `Q` and `τ` lies in the inertia subgroup of `Q`, then `σ * τ` is again an arithmetic
Frobenius at `Q`: `τ` acts trivially on `S ⧸ Q`. Together with Mathlib's
`IsArithFrobAt.mul_inv_mem_inertia`, this says that the Frobenius elements at `Q` form one coset
of the inertia subgroup. -/
theorem _root_.IsArithFrobAt.mul_of_mem_inertia {R S G : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Group G] [MulSemiringAction G S] [SMulCommClass G R S] {Q : Ideal S}
    [Q.IsPrime] {σ τ : G} (H : _root_.IsArithFrobAt R σ Q) (hτ : τ ∈ Q.inertia G) :
    _root_.IsArithFrobAt R (σ * τ) Q := by
  intro x
  -- `σ` stabilizes `Q`, so it carries `τ • x - x ∈ Q` into `Q`
  have hστ : σ • (τ • x - x) ∈ Q := by
    rw [← (MulAction.mem_stabilizer_iff.mp H.mem_stabilizer : σ • Q = Q)]
    exact Ideal.smul_mem_pointwise_smul _ _ _ (Ideal.mem_inertia.mp hτ x)
  simpa [mul_smul, smul_sub] using Q.add_mem hστ (H x)

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

/-- **A subgroup containing every Frobenius at `Q` contains the decomposition group of `Q`.** For a
nonzero prime `Q` of `𝓞 L`, if a subgroup `H` of `Gal(L/K)` contains every arithmetic Frobenius
element at `Q`, then it contains the decomposition group of `Q`. At an unramified prime the
Frobenius element is unique, so the hypothesis asks only that it lie in `H`. -/
theorem stabilizer_le_of_forall_isArithFrobAt_mem (Q : Ideal (𝓞 L)) [Q.IsPrime] (hQ : Q ≠ ⊥)
    {H : Subgroup (L ≃ₐ[K] L)} (hH : ∀ σ : L ≃ₐ[K] L, IsArithFrobAt (𝓞 K) σ Q → σ ∈ H) :
    MulAction.stabilizer (L ≃ₐ[K] L) Q ≤ H := by
  obtain ⟨σ, hσ⟩ := NumberField.exists_isArithFrobAt K Q hQ
  rw [← zpowers_sup_inertia_eq_stabilizer_of_isArithFrobAt Q hσ]
  refine sup_le (Subgroup.zpowers_le.mpr (hH σ hσ)) fun τ hτ ↦ ?_
  -- `τ = σ⁻¹ (σ τ)` with both `σ` and the Frobenius `σ τ` in `H`
  simpa using H.mul_mem (H.inv_mem (hH σ hσ)) (hH _ (hσ.mul_of_mem_inertia hτ))

end Ideal

namespace IsDedekindDomain.HeightOneSpectrum

local notation "𝒪" => _root_.NumberField.RingOfIntegers

variable {K L : Type*} [Field K] [Field L] [NumberField L] [Algebra K L]
  [NumberField K] (v : HeightOneSpectrum (𝒪 K)) (w : HeightOneSpectrum (𝒪 L))
  [w.asIdeal.LiesOver v.asIdeal] [IsGalois K L]

omit [w.asIdeal.LiesOver v.asIdeal] in
/-- **The local degree of a fixed field.** Let `L/K` be Galois, `H` a subgroup of `Gal(L/K)` and
`E = L ^ H`. For a place `u` of `E` between `v` and `w`, the local degree `[E_u : K_v]` is the
index `[D(w) : D(w) ∩ H]` of `D(w) ∩ H` in the decomposition group of `w`. In particular `u` has
local degree one over `v` exactly when `D(w) ≤ H` (`finrank_adicCompletion_fixedField_eq_one_iff`).
-/
theorem finrank_adicCompletion_fixedField (H : Subgroup (L ≃ₐ[K] L))
    (u : HeightOneSpectrum (𝒪 (IntermediateField.fixedField H))) [u.asIdeal.LiesOver v.asIdeal]
    [w.asIdeal.LiesOver u.asIdeal] :
    finrank (v.adicCompletion K) (u.adicCompletion (IntermediateField.fixedField H)) =
      H.relIndex (MulAction.stabilizer (L ≃ₐ[K] L) w.asIdeal) := by
  have : Finite (𝒪 (IntermediateField.fixedField H) ⧸ u.asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient u.ne_bot
  rw [finrank_adicCompletion v u, Ideal.LiesOver.over (P := w.asIdeal) (p := u.asIdeal),
    Ideal.ramificationIdx_mul_inertiaDeg_under_fixedField_eq_relIndex]

omit [w.asIdeal.LiesOver v.asIdeal] in
/-- **A fixed field has local degree one exactly when its defining subgroup contains the
decomposition group.** Let `L/K` be Galois, `H` a subgroup of `Gal(L/K)` and `E = L ^ H`. For a
place `u` of `E` between `v` and `w`, the local degree `[E_u : K_v]` is one if and only if
`D(w) ≤ H`. -/
theorem finrank_adicCompletion_fixedField_eq_one_iff (H : Subgroup (L ≃ₐ[K] L))
    (u : HeightOneSpectrum (𝒪 (IntermediateField.fixedField H))) [u.asIdeal.LiesOver v.asIdeal]
    [w.asIdeal.LiesOver u.asIdeal] :
    finrank (v.adicCompletion K) (u.adicCompletion (IntermediateField.fixedField H)) = 1 ↔
      MulAction.stabilizer (L ≃ₐ[K] L) w.asIdeal ≤ H := by
  rw [finrank_adicCompletion_fixedField v w H u, Subgroup.relIndex_eq_one]

end IsDedekindDomain.HeightOneSpectrum
