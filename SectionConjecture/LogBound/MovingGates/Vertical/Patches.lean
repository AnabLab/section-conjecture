import SectionConjecture.LogBound.MovingGates.Vertical.Short
import SectionConjecture.LogBound.MovingGates.Vertical.Click

/-!
# Short steps with independent choices of marking

At the centre of the vertical slice in trcal 289–312, [M] 7186–7279
and 8121–8227, choose the aligned lifts separately on each edge. Record
their discrepancies from the vertex markings as deck transformations.
The same discrepancy determines the ideal steps in the two directions.
-/

namespace SectionConjecture.LogBound.MovingGates.Vertical

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds MarkedCharts
open SurfaceMetric TopologicalSpace Filter
open scoped Matrix.Norms.L2Operator

variable {S : Bottom} {P : MarkedChart S} {a : S.A →+* ℂ}

/-- One fixed complex fibre with a compact family of admissible closed
disks. This data can depend on the horizontal angle, and is shared by
all the sampled entries of that slice. -/
structure Patches (P : MarkedChart S) (a : S.A →+* ℂ) where
  U : Opens ℂ
  X : Type
  [top : TopologicalSpace X]
  [charted : ChartedSpace ℂ X]
  p : X → U
  r : Roof p
  e : Jet.Buoy S.C P.F a r
  K : Set (ℂ × ℝ)
  compact : IsCompact K
  safe : ∀ za ∈ K, Metric.closedBall za.1 za.2 ⊆ (U : Set ℂ)

attribute [instance] Patches.top Patches.charted

/-- Both directions of a marked edge have aligned lifts on disks
of the given family. The lift at a vertex is allowed to be different
on its incoming and outgoing edges. -/
def Patches.Along (F : Patches P a) (x y : P.F.A →+* ℂ) (g : P.G) : Prop :=
  ∃ (s t : F.r.T) (u v : P.G) (b c : ℝ),
    x = P.F.push u (F.e.eval s) ∧ y = P.F.push v (F.e.eval t) ∧ g = v * u⁻¹ ∧
    ((F.r.b t).val, b) ∈ F.K ∧ Jet.Edge F.r s t b ∧
    ((F.r.b s).val, c) ∈ F.K ∧ Jet.Edge F.r t s c

/-- The ideal action fixes the mode register. -/
def modeAction {X : Type} (ρ : P.G →* Equiv.Perm X) (D : ℕ) (g : P.G) :
    Equiv.Perm (X × Fin D) :=
  (ρ g).prodCongr (.refl _)

/-- A single intermediate jet multiplier suffices for every marked chart.
The error prefactor can be chosen once per family of disks before
the two vertex markings, the label action, and the mode count. -/
theorem exists_marked_step_close : ∀ᶠ C₁ : ℕ in atTop,
    ∀ {S : Bottom} {P : MarkedChart S} {a : S.A →+* ℂ}
      (F : Patches P a) (σ : qbar →+* ℂ), ∃ K : ℝ, 0 ≤ K ∧
      ∀ {X : Type} [Fintype X] [DecidableEq X] (ρ : P.G →* Equiv.Perm X)
        (D : ℕ) {x y : P.F.A →+* ℂ} {g : P.G}, F.Along x y g →
        ‖step σ ρ D (C₁ * D) x y - (modeAction ρ D g).pmat ℂ‖ ≤ K * Real.exp (-(D : ℝ)) ∧
        ‖step σ ρ D (C₁ * D) y x - ((modeAction ρ D g)⁻¹).pmat ℂ‖ ≤ K * Real.exp (-(D : ℝ)) := by
  filter_upwards [exists_step_close] with C₁ short S P a F σ
  obtain ⟨K, hK, bound⟩ := short P F.e σ F.compact F.safe
  refine ⟨K, hK.le, ?_⟩
  rintro X _ _ ρ D _ _ _ ⟨s, t, u, v, b, c, rfl, rfl, rfl, ht, hf, hs, hb⟩
  simpa only [modeAction, map_mul, map_inv, Equiv.Perm.inv_def, Equiv.prodCongr_symm,
    Equiv.refl_symm] using
    (steps_push_error_le σ ρ D (C₁ * D) u v (F.e.eval s) (F.e.eval t) _
      (bound ht hf ρ D) (bound hs hb ρ D))

end
end SectionConjecture.LogBound.MovingGates.Vertical
