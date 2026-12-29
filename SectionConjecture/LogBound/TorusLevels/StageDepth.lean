import SectionConjecture.LogBound.TorusLevels.RegimeBounds
import SectionConjecture.LogBound.JointPlan.Centres.DiskDescent
import SectionConjecture.LogBound.Active.Vanishing

/-!
# The grid rate can be chosen before the regime

Trwindow 34–49. Choose the absolute rate from the lift preserving
vanishing errors. Reserve depth at least c + 3 for the inner disk,
then descend on this lift of the retained filter. The geometric
input at the stages retains one field for all the markings.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusLevels.PhysicalPrograms

noncomputable section

open Filter OAI.AlgebraicGeometry.ZilberPink Nonstandard Grid
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds
open Active Active.Stage Construction JointPlan.DiskCentre

/-- The chosen rate works at all subsequent geometric parameters.
Sample the moving programs with the original temperature. -/
def GridDepth (c : ℕ) : Prop :=
    ∀ {w : Regime} {N : ℕ} {J α : ℝ}, 0 ≤ J → 0 < α →
      Lengths.span ((N : ℝ) * N) (1 / 2) J (α / 4) ≤ w.L → ((c + 3 : ℕ) : ℝ) ≤ w.C →
      ∀ {u v : ℕ → ℕ}, StrictMono u → StrictMono v →
      ∀ L : Ultrafilter ℕ, L.toFilter ≤ atTop →
      ∃ U : Ultrafilter (Active.Stage u v c),
      ∃ hU : Tendsto Active.Stage.world U.toFilter World.good,
        indices hU = L.toFilter ∧ PreservesZero U L.toFilter ∧
        ∀ {A : ℕ → Arena} {D : ℕ → DigitWindows.PairedData} {M : ℕ → Type}
          (S b : ℕ → ℝ) (sector : ℕ → Set ℝ)
          (smp : ∀ i, M i → ℂ → ℝ → A i (D i).X) (P : ∀ i, A i (D i).X),
          (∀ᶠ q in U.toFilter, StageSpec (M := q.world) (D := D) (fun _ => ScaleCap.width)
            (fun i => (u i : ℝ)) S (fun _ => ((c + 3 : ℕ) : ℝ)) (fun _ => α / 16)
            b sector smp P q.i) →
          ∀ᶠ i in L.toFilter,
            Lengths.span ((N : ℝ) * N) ScaleCap.width J (α / 4) ≤ w.L ∧
            ∃ y : ℂ → A i (D i).X,
              (∀ ν, SpecAt ScaleCap.width (u i) (S i) w.C (α / 16) (smp i ν) y (sector i)) ∧
                dist (y 0) (P i) ≤ b i

/-- Fix the rate once before any regime, scale or filter. -/
theorem stage_geometry : ∃ c : ℕ, 1 ≤ c ∧ GridDepth c := by
  obtain ⟨c, hc, h⟩ := Active.lift_vanishing
  refine ⟨c, hc, ?_⟩
  intro w N J α hJ ha hs hd u v hu hv L hL
  obtain ⟨U, hU, eq, hz⟩ := h hu hv L hL
  refine ⟨U, hU, eq, hz, ?_⟩
  intro A D M S b sector smp P hg
  have h := eventually_spec (D := D) hU (fun _ => ScaleCap.width) (fun i => (u i : ℝ)) S
    (fun _ => ((c + 3 : ℕ) : ℝ)) (fun _ => α / 16) b sector smp P hg
  rw [eq] at h
  have hk : Tendsto (fun i => (u i : ℝ)) L.toFilter atTop :=
    (tendsto_natCast_atTop_atTop.comp hu.tendsto_atTop).mono_left hL
  exact eventually_geometry (w := w) (X := fun i => (D i).X) (N := fun _ => N)
    (t := fun _ => ScaleCap) (C' := fun _ => ((c + 3 : ℕ) : ℝ)) (S := S)
    (sector := sector) (b := b) smp P hJ ha hs hd hk
    (.of_forall fun _ => ⟨le_rfl, rig_width.le, le_rfl⟩) h

end
end SectionConjecture.LogBound.TorusLevels.PhysicalPrograms
