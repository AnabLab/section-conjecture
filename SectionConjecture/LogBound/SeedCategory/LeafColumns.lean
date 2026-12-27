import SectionConjecture.LogBound.SeedCategory.StepColumns
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Basic.Frames
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.FormalTransport

/-!
# Columns for the paired arc at a fuel leaf

For #2721. The leaf in `Cert.measured` is a tensor with a dual. Using ordinary
power series frames for the two transports gives fixed columns for every step
of this tensor. Only the second frame needs to be inverted.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedCategory.Pivot

open Matrix
open scoped Kronecker PowerSeries LaurentSeries
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems.FormalFlags
open OAI.AlgebraicGeometry.ZilberPink.FlagGeneration GeometricDetection

variable {R n : Type} [CommRing R] [Fintype n] [DecidableEq n]

private theorem frame_range {K : Type} [Field K]
    (A : Matrix n n K) (e : n → ℤ) (j : ℤ) :
    framed A e j = LinearMap.range
      (A * diagonal fun b => if e b < j then (0 : K) else 1).mulVecLin := by
  rw [mulVecLin_mul, LinearMap.range_comp, framed]
  congr 1
  ext v
  change (∀ b, e b < j → v b = 0) ↔ ∃ x, (diagonal fun b =>
    if e b < j then (0 : K) else 1).mulVec x = v
  constructor
  · intro hv
    refine ⟨v, ?_⟩
    funext b
    by_cases h : e b < j
    · rw [mulVec_diagonal, ite_eq_left h, zero_mul, hv b h]
    · rw [mulVec_diagonal, ite_eq_right h, one_mul]
  · rintro ⟨x, rfl⟩ b hb
    rw [mulVec_diagonal, ite_eq_left hb, zero_mul]

/-- The steps of an ordinary frame specialize on the entire chart. -/
theorem HasColumns.of_frame (A : Matrix n n R⟦X⟧) (e : n → ℤ) (j : ℤ) :
    HasColumns (fun _ _ ψ => framed (spec ψ A) e) j := by
  refine HasColumns.of_matrix (A * diagonal fun b =>
    if e b < j then (0 : R⟦X⟧) else 1) ?_
  intro K _ ψ
  let σ := (algebraMap K⟦X⟧ K⸨X⸩).comp (PowerSeries.map ψ)
  change framed (A.map σ) e j = LinearMap.range
    ((A * diagonal fun b => if e b < j then (0 : R⟦X⟧) else 1).map σ).mulVecLin
  rw [frame_range, Matrix.map_mul]
  have eq : (diagonal fun b => if e b < j then (0 : R⟦X⟧) else 1).map σ =
      diagonal fun b => if e b < j then (0 : K⸨X⸩) else 1 := by
    ext b c
    simp only [map_apply, diagonal_apply, apply_ite σ, map_zero, map_one]
  rw [eq]

/-- The exact two flags used in the paired-symbol construction. The hypotheses
identify the ordinary matrices with the two transported frames at each point. -/
theorem HasColumns.of_paired_arcs
    (W V : ∀ (K : Type) [Field K], (R →+* K) → FormalTransport K n)
    (A B : Matrix n n R⟦X⟧) (hB : IsUnit B) (d e : n → ℤ)
    (ha : ∀ {K : Type} [Field K] (ψ : R →+* K),
      (W K ψ).M = A.map (PowerSeries.map ψ) ∧ (W K ψ).e = d)
    (hb : ∀ {K : Type} [Field K] (ψ : R →+* K),
      (V K ψ).M = B.map (PowerSeries.map ψ) ∧ (V K ψ).e = e) (j : ℤ) :
    HasColumns (fun K _ ψ => (W K ψ).F.tensor (dualF (V K ψ).F)) j := by
  obtain ⟨b, rfl⟩ := hB
  have hg : (fun (K : Type) [Field K] (ψ : R →+* K) =>
      (W K ψ).F.tensor (dualF (V K ψ).F)) =
      (fun (K : Type) [Field K] (ψ : R →+* K) =>
        framed (spec ψ (A ⊗ₖ (glDual b).val)) (fun i => d i.1 + (-e) i.2)) := by
    funext K hk ψ
    let σ := (algebraMap K⟦X⟧ K⸨X⸩).comp (PowerSeries.map ψ)
    let u : GL n K⸨X⸩ := Units.map (σ.mapMatrix.toMonoidHom) b
    rw [FormalTransport.F, FormalTransport.F, (ha ψ).1, (ha ψ).2, (hb ψ).1, (hb ψ).2]
    change (framed (A.map σ) d).tensor (dualF (framed u.val e)) = _
    rw [dual_framed, tensor_frame]
    have hm : A.map σ ⊗ₖ (glDual u).val = spec ψ (A ⊗ₖ (glDual b).val) := by
      refine Matrix.ext fun i k => ?_
      change σ (A i.1 k.1) * σ ((b⁻¹).val k.2 i.2) =
        σ (A i.1 k.1 * (b⁻¹).val k.2 i.2)
      rw [map_mul]
    rw [hm]
  rw [hg]
  exact HasColumns.of_frame _ _ _

end SectionConjecture.LogBound.SeedCategory.Pivot
