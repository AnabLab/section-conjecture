/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors

Ported for the chain rule from TauCeti revision f74e4de5aba4abe3e6b27b7cc6db2fdef6c49c56.
Source: TauCeti/FieldTheory/FunctionField/Place/Expansion/Completion.lean
-/
module

public import SectionConjecture.Ported.TauCeti.FieldTheory.FunctionField.Place.Expansion.PowerSeries
public import TauCeti.FieldTheory.FunctionField.Place.Completion.Basic

/-!
# Power-series expansions in the completion

At a rational place, expansion identifies the completed valuation ring with the
power-series ring over the constant field and agrees with expansion before completion.
-/

public section

open Filter Topology
open scoped BigOperators WithZero

namespace TauCeti.Place

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
variable (P : Place k F) {t : F} (hP : P.degree = 1) (ht : P.ord t = 1)

/-- Every power series over the constants is the uniformizer expansion of an element of
the completed valuation ring at a rational place. -/
theorem completionPlace_powerSeriesExpansion_surjective :
    Function.Surjective (P.completionPlace.powerSeriesExpansion
      (by simpa using hP) (by simpa using ht :
        P.completionPlace.ord (P.completionEmbedding t) = 1)) :=
  P.completionPlace.powerSeriesExpansion_surjective _ _ fun _ ↦
    P.exists_forall_sub_mem_completionPlace_filtration

/-- Uniformizer expansion identifies the completed valuation ring at a rational place with
the power-series ring over the constants. -/
noncomputable def completionIntegersEquivPowerSeries :
    P.completionPlace.integers ≃ₐ[k] PowerSeries k :=
  AlgEquiv.ofBijective (P.completionPlace.powerSeriesExpansion
    (by simpa using hP) (by simpa using ht :
      P.completionPlace.ord (P.completionEmbedding t) = 1))
    ⟨P.completionPlace.powerSeriesExpansion_injective _ _,
      P.completionPlace_powerSeriesExpansion_surjective hP ht⟩

/-- The completed-ring isomorphism is the uniformizer expansion map. -/
theorem completionIntegersEquivPowerSeries_apply (x : P.completionPlace.integers) :
    P.completionIntegersEquivPowerSeries hP ht x =
      P.completionPlace.powerSeriesExpansion (by simpa using hP)
        (by simpa using ht : P.completionPlace.ord (P.completionEmbedding t) = 1) x := (rfl)

/-- The inverse isomorphism realizes a power series to every finite order. -/
theorem sub_sum_coeff_completionIntegersEquivPowerSeries_symm_mem_filtration
    (f : PowerSeries k) (n : ℕ) :
    ((P.completionIntegersEquivPowerSeries hP ht).symm f : P.Completion) -
      ∑ i : Fin n, algebraMap k P.Completion (PowerSeries.coeff i f) *
        P.completionEmbedding t ^ (i : ℕ) ∈ P.completionPlace.filtration n := by
  have h := P.completionPlace.sub_sum_coeff_powerSeriesExpansion_mem_filtration
    (by simpa using hP) (by simpa using ht :
      P.completionPlace.ord (P.completionEmbedding t) = 1) n
    ((P.completionIntegersEquivPowerSeries hP ht).symm f)
  rw [← P.completionIntegersEquivPowerSeries_apply hP ht,
    AlgEquiv.apply_symm_apply] at h
  exact h

/-- On integral functions of the original field, uniformizer expansion in the completion is
uniformizer expansion before completion. -/
@[simp]
theorem completionIntegersEquivPowerSeries_completionIntegersEmbedding (x : P.integers) :
    P.completionIntegersEquivPowerSeries hP ht (P.completionIntegersEmbedding x) =
      P.powerSeriesExpansion hP ht x := by
  ext n
  rw [P.completionIntegersEquivPowerSeries_apply hP ht,
    P.completionPlace.coeff_powerSeriesExpansion _ _ (n + 1) _ ⟨n, by omega⟩,
    P.coeff_powerSeriesExpansion hP ht (n + 1) x ⟨n, by omega⟩]
  have h := P.sub_sum_truncatedExpansion_mem_filtration hP ht (n + 1) x
  rw [← P.completionEmbedding_mem_filtration_iff] at h
  exact congrFun ((P.completionPlace.truncatedExpansion_eq_iff _ _ (n + 1) _ _).mpr
    (by simpa only [completionIntegersEmbedding_apply, map_sub, map_sum, map_mul,
      map_pow, AlgHom.commutes] using h)) _

/-- The chosen uniformizer maps to the power-series variable. -/
theorem completionIntegersEquivPowerSeries_uniformizer :
    P.completionIntegersEquivPowerSeries hP ht
      (P.completionIntegersEmbedding
        ⟨t, P.mem_integers_iff_ord_nonneg.mpr (by omega)⟩) = PowerSeries.X := by
  rw [completionIntegersEquivPowerSeries_completionIntegersEmbedding,
    powerSeriesExpansion_uniformizer]

end TauCeti.Place
