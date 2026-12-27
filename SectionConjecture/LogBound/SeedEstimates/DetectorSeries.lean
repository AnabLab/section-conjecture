import SectionConjecture.LogBound.SeedEstimates.MarkedPair
import SectionConjecture.LogBound.SeedEstimates.SeriesPair
import SectionConjecture.LogBound.SeedEstimates.DetectorWindow

/-!
# The two formal transports on the actual window of a detector

For M3 the same ordinary series are evaluated at every mark. The
active and constant legs have a common marked centre. The Taylor
identities in horizontal coordinates are used on those very legs.
After taking the prescribed tensor order, the Betti change is the
one in `period_pair`.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period GrowthBounds SeedCategory GenericArcs Pivot NodeFrame
open scoped Classical PowerSeries

variable [Tangent.Current] {X : SystemData} {n : FI} {Y : HodgeEstimate n}
    {H : Hall} {w : DetectorData X Y} {f : Pass H X.X.H} {a : Y.ι} {c : H.A}
    (r : Ray w f a c) {m k d : ℕ}

/-- The two ordinary matrices realize the whole horizontal paired
family, with its given degree order and the same radius for all marks. -/
theorem Ray.paired_window [HodgeMetric.Rules] (h : Y.Good d)
    (unit : IsUnit (f.ψ (denominator w))) (W : Set H.Mark)
    (e : n ≃ Fin m) (t : Fin k ≃ Fin m × Fin m)
    (hW : IsCompact W) (hS : ∀ x ∈ W, (w.j.comp f).lift x ∈ Y.S)
    (ht : ∀ x ∈ W, HasTaylorMatrix
      (horizontalLeg Y ((w.j.comp f).lift x) (Pi.single a (H.eval x c)))
      (r.active ℂ (H.eval x)).M)
    (ht₀ : ∀ x ∈ W, HasTaylorMatrix (horizontalLeg Y ((w.j.comp f).lift x) 0)
      (idle w f ℂ (H.eval x)).M) :
    ∃ A B : Matrix n n H.A⟦X⟧, IsUnit A ∧ IsUnit B ∧
      (∀ {K : Type} [Field K] (ψ : H.A →+* K),
        (r.active K ψ).M = A.map (PowerSeries.map ψ) ∧
        (idle w f K ψ).M = B.map (PowerSeries.map ψ)) ∧
      let P := pairMatrix t (A.submatrix e.symm e.symm) (B.submatrix e.symm e.symm)
      let F := fun x s => pairMatrix t
        (arm Y (w.j.comp f).lift (fun y => Pi.single a (H.eval y c)) e x s)
        (arm Y (w.j.comp f).lift (fun _ => 0) e x s)
      let D := fun j => Y.e (e.symm (t j).1) - Y.e (e.symm (t j).2)
      IsUnit P ∧ HasSeriesFrame W H.eval P F ∧
      ∃ ρ C L : ℝ, 0 < ρ ∧ 0 < C ∧ 0 < L ∧ FrameFamilyBounds W D F ρ C ∧
        FrameFamilyBounds W D (fun x s => pairMatrix t
          ((legFrame Y ((w.j.comp f).lift x) (Pi.single a (H.eval x c)) s).submatrix e.symm e.symm)
          ((legFrame Y ((w.j.comp f).lift x) 0 s).submatrix e.symm e.symm)) ρ L := by
  obtain ⟨u, _, hr, ha⟩ := uniform_window h unit a c W hW hS
  obtain ⟨A, B, hA, hB, spec⟩ := r.series_pair h.adapts unit
  obtain ⟨h₁, s₁, ρ, C, hρ, _, b₁⟩ := arm_data h H.eval (w.j.comp f).lift
    (fun y => Pi.single a (H.eval y c)) hr ha e A hA (by
      intro x hx
      rw [← (spec (H.eval x)).1]
      exact ht x hx)
  obtain ⟨h₂, s₂, σ, D, hσ, _, b₂⟩ := arm_data h H.eval (w.j.comp f).lift
    (fun _ => 0) hr (fun _ _ => by simpa using (Real.exp_pos u).le) e B hB (by
      intro x hx
      rw [← (spec (H.eval x)).2]
      exact ht₀ x hx)
  obtain ⟨hu, hs, L, hL, hb⟩ := paired_series s₁ s₂ h₁ h₂ hρ hσ b₁ b₂ t
  obtain ⟨M, hM, hm⟩ := marked_bounds e t h (w.j.comp f).lift
    (fun y => Pi.single a (H.eval y c)) (fun _ => 0) hr hb
  exact ⟨A, B, hA, hB, spec, hu, hs, _, L, M, lt_min hρ hσ, hL, hM, hb, hm⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector
