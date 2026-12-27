import SectionConjecture.LogBound.TorusExpansion.GraphSamples
import SectionConjecture.LogBound.MovingGates.ChartIncrement

/-!
# Comparing the analytic centre with the powered tape

Trperiod 935–941, 950–969 and 982–1026. The unperturbed centre is the
full analytic series at the powered time. In each designated argument
the actual increment differs by the independent error minus the tail.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusExpansion

noncomputable section

open SAV Filter Topology AV AV.Local SmallDivision Division TorusCharts TorusSamples
open Counterexample Counterexample.Original.Charts Vertical.Coefficients Counterexample.Coordinates
open OAI.NumberTheory.Transcendence Arith PeriodBounds MovingGates.Radial
open OAI.NumberTheory.RankCircuits.EC InverseChart ComplexGraph

local notation "w∞" => World.inf (RingEquiv.refl ℂ)

attribute [local instance] completedAlgebra FixedField.number

variable {k : Type} [Field k] [CharZero k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {o : x.Original} {P : Projector G p} {l : o.Charts P}
  {σ τ ρ : Type} {u : σ → l.T.R} {T : Tower l.sectionAtZero u}
  {W : Patch T (PadicAlgCl p)} {z : ρ → l.T.R} {I : Finset (PadicAlgCl p)}
  {V : Values l.T τ} {B : Disk l.T ℂ_[p]}
  {K : IntermediateField ℚ k}

variable [Finite σ] [Finite ρ] [Finite τ] {R c a : ℕ}
  {Q : ArcInput (Reserved.points (Slots σ ρ P.a) τ) K I R}
  {hv : V.Fits B} {hw : Nested W B} {b : Parameters l.T.origin u}
  {A : OnTower Q.ground hv hw z b a}

namespace Interpolation

variable {s : l.Multiple} {d : LocalData W z I s} (Y : Interpolation A c d)
  (α : Q.ground.F →+* ℂ) (n : ℕ) (i : Slots σ ρ P.a ⊕ τ)

/-- The common time on the scalar tape is the image of the selected
arithmetic parameter. It need not lie in the complex arc disc. -/
theorem common_time_ne (α : Q.ground.F →+* ℂ) : α Q.rule.t ≠ 0 :=
  (map_ne_zero_iff α α.injective).mpr Q.rule.ne

/-- Reassemble the arc point used by the graph identity, before perturbation. -/
theorem graph_point {t : ℂ} (ht : ‖t‖ < complexRadius Q A c) :
    (arcPoint α (Y.arc n) + value (displacement α (Y.arc n)) (fun _ => t)) i =
      w∞.sum (PowerSeries.map α (Y.arc n i)) (fun _ => t) := by
  have hc := (Y.displacement_coeffBound α n i).converges
  have hx : (fun _ : Unit => t) ∈ w∞.disc (fun _ => complexRadius Q A c) := fun _ => ht
  change w∞.Converges _ (PowerSeries.map α (Y.arc n i) -
    MvPowerSeries.C (arcPoint α (Y.arc n) i)) at hc
  exact (congrArg (arcPoint α (Y.arc n) i + ·) (World.sum_sub_C hc hx)).trans
    (by abel)

open VolumeComparison Puiseux

/-- The difference of the actual powered increment and the unperturbed
analytic displacement. The comparison uses the same embedding on the
entire coding field and the same root of time as the gate. -/
theorem corrected_sub_value {J : Type} [Fintype J] (e : J → ℕ+) (t r : J) (M : ℕ)
    (ι : qbar →+* ℂ) (hι : ι.comp Q.ground.φ = α) (w : J → ℂ)
    (ht : ‖w t ^ (e t : ℕ)‖ < complexRadius Q A c) :
    let T₀ := w t ^ (e t : ℕ)
    let curr := Q.rule.increment (RationalRows.weight Complexity.lie) c A.expansion.chart
      (Y.targets n) i
    let actual := eval ι w (MovingGates.Axes.corrected e t r M curr)
    let exactPoint := w∞.sum (PowerSeries.map α (Y.arc n i)) (fun _ => T₀)
    let poly := (PowerSeries.trunc (M + 1) (Y.arc n i)).eval₂ α T₀
    actual - value (displacement α (Y.arc n)) (fun _ => T₀) i =
      w r ^ (e r : ℕ) - (exactPoint - poly) := by
  intro T₀ curr actual exactPoint poly
  have h := Q.rule.eval_corrected (RationalRows.weight Complexity.lie) c A.expansion.chart
    (Y.targets n) e t r M ι w i T₀ (poly + w r ^ (e r : ℕ)) rfl (by
      rw [hι]
      exact (add_sub_cancel_left _ _).symm)
  have hc : arcPoint α (Y.arc n) i = ι (Q.ground.φ (A.expansion.chart.center i)) := by
    exact (arcPoint_eq α A.expansion Q.rule c (Y.targets n) i).trans
      (DFunLike.congr_fun hι.symm (A.expansion.chart.center i))
  have hp := Y.graph_point α n i ht
  rw [Pi.add_apply, hc] at hp
  change actual = _ at h
  change _ = exactPoint at hp
  rw [h, ← hp]
  abel

end Interpolation

end
end SectionConjecture.LogBound.TorusExpansion
