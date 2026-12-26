import SectionConjecture.LogBound.MarkedCharts.Mixed

/-!
# Convergence of a room lift

A room lift of a marked chart (`MarkedChart.RoomLift`) is a ring map `δ` from the étale room `r.E`
to formal power series in the mixed variables. This file proves that every `δ x` has, after an
embedding of the coefficients in `ℂ`, coefficients of at most geometric growth, as soon as the
Taylor expansions in the chart coordinates do (H9, step P1b, for the room evaluations of #2885).
The stability of this bound under sums, products and étale extensions is a hypothesis.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.Convergence

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open VolumeComparison

variable {S : Bottom} {M : MarkedChart S} {U : Coords S}

namespace RoomLiftConvergence

/-- Renaming the variables along an embedding preserves a geometric bound on the coefficients,
with the same constants. -/
theorem bound_rename {σ τ : Type*} (e : σ ↪ τ) {f : MvPowerSeries σ ℂ}
    (hf : ∃ C ρ : ℝ, 0 < ρ ∧ ∀ n, ‖MvPowerSeries.coeff n f‖ ≤ C * ρ ^ Finsupp.degree n) :
    ∃ C ρ : ℝ, 0 < ρ ∧ ∀ n,
      ‖MvPowerSeries.coeff n (MvPowerSeries.rename e f)‖ ≤ C * ρ ^ Finsupp.degree n := by
  obtain ⟨C, ρ, hρ, h⟩ := hf
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (h 0)
  refine ⟨C, ρ, hρ, fun n => ?_⟩
  by_cases hn : n ∈ Set.range (Finsupp.mapDomain e)
  · obtain ⟨m, rfl⟩ := hn
    rw [Finsupp.degree_mapDomain, ← Finsupp.embDomain_eq_mapDomain,
      MvPowerSeries.coeff_embDomain_rename]
    exact h m
  · rw [MvPowerSeries.coeff_rename_eq_zero _ _ hn, norm_zero]
    positivity

end RoomLiftConvergence

/-- The formal lift to the room converges in the mixed coordinates. -/
theorem convergent_roomLift (L : M.RoomLift U) (σ₀ : qbar →+* ℂ)
    (hTaylor : ∀ a : S.A, (∃ C ρ : ℝ, 0 < ρ ∧ ∀ n,
        ‖MvPowerSeries.coeff n (MvPowerSeries.map σ₀ (U.taylor M.q a))‖ ≤ C * ρ ^ Finsupp.degree n))
    (hX : (∃ C ρ : ℝ, 0 < ρ ∧ ∀ n,
        ‖MvPowerSeries.coeff n (MvPowerSeries.X none : MvPowerSeries U.Var ℂ)‖ ≤
          C * ρ ^ Finsupp.degree n))
    (hadd : ∀ {f g : MvPowerSeries U.Var ℂ},
      (∃ C ρ : ℝ, 0 < ρ ∧ ∀ n, ‖MvPowerSeries.coeff n f‖ ≤ C * ρ ^ Finsupp.degree n) →
      (∃ C ρ : ℝ, 0 < ρ ∧ ∀ n,
        ‖MvPowerSeries.coeff n g‖ ≤ C * ρ ^ Finsupp.degree n) →
      (∃ C ρ : ℝ, 0 < ρ ∧ ∀ n,
        ‖MvPowerSeries.coeff n (f + g)‖ ≤ C * ρ ^ Finsupp.degree n))
    (hmul : ∀ {f g : MvPowerSeries U.Var ℂ},
      (∃ C ρ : ℝ, 0 < ρ ∧ ∀ n, ‖MvPowerSeries.coeff n f‖ ≤ C * ρ ^ Finsupp.degree n) →
      (∃ C ρ : ℝ, 0 < ρ ∧ ∀ n,
        ‖MvPowerSeries.coeff n g‖ ≤ C * ρ ^ Finsupp.degree n) →
      (∃ C ρ : ℝ, 0 < ρ ∧ ∀ n,
        ‖MvPowerSeries.coeff n (f * g)‖ ≤ C * ρ ^ Finsupp.degree n))
    (hetale : ∀ {R B : Type} [CommRing R] [CommRing B] [Algebra R B] [Algebra.Etale R B]
      (φ : B →+* MvPowerSeries U.Var ℂ),
      (∀ a : R, (∃ C ρ : ℝ, 0 < ρ ∧ ∀ n,
        ‖MvPowerSeries.coeff n (φ (algebraMap R B a))‖ ≤ C * ρ ^ Finsupp.degree n)) →
      ∀ b : B, (∃ C ρ : ℝ, 0 < ρ ∧ ∀ n,
        ‖MvPowerSeries.coeff n (φ b)‖ ≤ C * ρ ^ Finsupp.degree n))
    (x : L.r.E) :
    (∃ C ρ : ℝ, 0 < ρ ∧ ∀ n,
        ‖MvPowerSeries.coeff n (MvPowerSeries.map σ₀ (L.δ x))‖ ≤ C * ρ ^ Finsupp.degree n) := by
  let _ := L.r.rail.toAlgebra
  have : Algebra.Etale (Polynomial S.A) L.r.E := L.r.rail_etale
  refine hetale (R := Polynomial S.A) ((MvPowerSeries.map σ₀).comp L.δ) (fun p => ?_) x
  have hp : ((MvPowerSeries.map σ₀).comp L.δ) (algebraMap (Polynomial S.A) L.r.E p) =
      MvPowerSeries.map σ₀ (Polynomial.eval₂RingHom
        ((MvPowerSeries.rename (R := qbar) some).toRingHom.comp (U.taylor M.q))
        (MvPowerSeries.X none) p) :=
    congrArg (MvPowerSeries.map σ₀) (RingHom.congr_fun L.lift p)
  rw [hp]
  clear hp
  have hC (a : S.A) : ∃ C ρ : ℝ, 0 < ρ ∧ ∀ n,
      ‖MvPowerSeries.coeff n (MvPowerSeries.map σ₀ (Polynomial.eval₂RingHom
        ((MvPowerSeries.rename (R := qbar) some).toRingHom.comp (U.taylor M.q))
        (MvPowerSeries.X none) (Polynomial.C a)))‖ ≤ C * ρ ^ Finsupp.degree n := by
    have h := RoomLiftConvergence.bound_rename Function.Embedding.some (hTaylor a)
    rw [MvPowerSeries.rename_map] at h
    simpa using! h
  induction p using Polynomial.induction_on with
  | C a => exact hC a
  | add p q hp hq =>
    rw [map_add, map_add]
    exact hadd hp hq
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, map_mul, map_mul]
    refine hmul h ?_
    simpa using hX

end SectionConjecture.LogBound.MarkedCharts.Convergence
