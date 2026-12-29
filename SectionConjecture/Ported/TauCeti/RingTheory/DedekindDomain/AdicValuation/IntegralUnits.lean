/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
public import TauCeti.RingTheory.DedekindDomain.PrimesAbove

/-!
# Primes above and units in adic completions

Ported from the TauCetiProject/TauCeti repository at
`e4721ea70b3301070d39323ed3a4791b423c9e3b`, files
`TauCeti/RingTheory/DedekindDomain/PrimesAbove.lean` and
`TauCeti/RingTheory/DedekindDomain/AdicValuation/ValuativeRel.lean`.
Only the lemmas for contracting primes and detecting integral units are included.
Uses the pinned name `MonoidHom.coe_coe`.
-/

public section
noncomputable section

namespace IsDedekindDomain.HeightOneSpectrum

section

variable (R : Type*) [CommRing R] (B : Type*) [CommRing B] [Algebra R B]
  [IsDomain R] [IsDomain B] [Algebra.IsIntegral R B]

variable {R B} in
/-- A height one prime of `B` lying over the height one prime `v` of `R` contracts to `v`. -/
theorem under_eq_of_liesOver {v : HeightOneSpectrum R} {w : HeightOneSpectrum B}
    (hw : w.asIdeal.LiesOver v.asIdeal) : under R w = v :=
  asIdeal_injective hw.over.symm

/-- **Every height one prime of `R` lies under one of `B`**, for an integral extension of domains
with injective algebra map: contraction `HeightOneSpectrum B → HeightOneSpectrum R` is
surjective. -/
theorem under_surjective [FaithfulSMul R B] :
    Function.Surjective (under R : HeightOneSpectrum B → HeightOneSpectrum R) := by
  rintro ⟨p, hp, hp0⟩
  obtain ⟨P, hP, rfl⟩ := p.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := B)
    (by simp)
  exact ⟨⟨P, hP, fun h ↦ hp0 (by rw [h, Ideal.under_bot])⟩, rfl⟩

end

open ValuativeRel Valued.integer
open scoped WithZero

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R)

/-- **The units of `𝒪_v` in terms of the adic valuation.** A unit `u` of `K_v` lies in the
depth-zero step `U(K_v, 0)` of the unit filtration exactly when `Valued.v u = 1`. -/
theorem mem_unitFiltration_zero_adicCompletion_iff
    [IsNonarchimedeanLocalField (v.adicCompletion K)] {u : (v.adicCompletion K)ˣ} :
    u ∈ TauCeti.unitFiltration (v.adicCompletion K) 0 ↔ Valued.v (u : v.adicCompletion K) = 1 := by
  rw [mem_unitFiltration_adicCompletion_iff, Nat.cast_zero, neg_zero, WithZero.exp_zero]
  refine ⟨And.left, fun hu ↦ ⟨hu, (Valuation.map_sub _ _ _).trans ?_⟩⟩
  rw [hu, map_one, max_self]

/-- **Units of `K` of valuation one in the completion.** The image in `K_v` of a unit `a` of `K`
lies in the depth-zero step `U(K_v, 0)` of the unit filtration exactly when `a` has `v`-adic
valuation one. -/
theorem unitsMap_algebraMap_mem_unitFiltration_zero_iff
    [IsNonarchimedeanLocalField (v.adicCompletion K)] (a : Kˣ) :
    Units.map (algebraMap K (v.adicCompletion K) : K →* v.adicCompletion K) a ∈
        TauCeti.unitFiltration (v.adicCompletion K) 0 ↔
      v.valuation K a = 1 := by
  rw [mem_unitFiltration_zero_adicCompletion_iff, Units.coe_map, MonoidHom.coe_coe,
    algebraMap_adicCompletion, Function.comp_apply, valuedAdicCompletion_eq_valuation',
    Algebra.algebraMap_self_apply]

end IsDedekindDomain.HeightOneSpectrum
