import SectionConjecture.LogBound.MovingGates.Route
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.EdgeBoundsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.FrameBoundsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.FrameProof

/-!
# Accuracy of an aligned step at the centre of a vertical slice

The diagonal frame on the full torsor is read on a connected roof over the fixed
complex fibre. A compact family of short disks gives one exponential accuracy bound
for all label representations ([M] 7186–7279, 8121–8227 and trcal 289–312).
-/

namespace SectionConjecture.LogBound.MovingGates.Vertical

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds MarkedCharts
open SurfaceMetric TopologicalSpace Jet Filter
open scoped Matrix.Norms.L2Operator

private theorem diagonal_live {S : Bottom} (P : MarkedChart S) {R : Type} [CommRing R]
    (σ : qbar →+* R) (x : P.F.A →+* R) : Jet.Live S.C P.F P.frame.kit σ x := by
  have : Countable S.C.B := CompositeHeights.countable_cage S.C
  have laws := DiagonalFrame.of_prerequisites.laws P.frame
  have eval {T : Type} [CommRing T] (τ : qbar →+* T) (y : P.F.A →+* T) :
      P.frame.kit.Sound (price τ y) ∧
        ∀ g, P.frame.kit.Deck g (price τ y) (price τ (P.F.push g y)) := by
    have he (z : P.F.A →+* T) : price τ z ∘ (fun u => [(1, u)]) = z := by
      ext u
      simp [price]
    simp only [Diagonal.kit, Parts.map_sound_iff, Parts.map_deck_iff, he]
    exact ⟨laws.sound.map y, fun g => (laws.deck g).map y⟩
  refine ⟨(eval σ x).1, (eval σ x).2, fun δ => (eval _ (slide S.C P.F x δ)).1, ?_⟩
  intro g δ
  rw [cut, cut, slide_push]
  exact (eval _ _).2 g

/-- One sufficiently large intermediate length factor works before choosing the chart.
On a fixed roof, a compact family of safe disks supplies one prefactor for the
error of every aligned step, uniformly in the labels, their action and the mode
count. This is the centre accuracy of [M] 7186–7279, 8121–8227 and trcal 289–312. -/
theorem exists_step_close : ∀ᶠ C₁ : ℕ in atTop,
    ∀ {S : Bottom} (P : MarkedChart S) {U : Opens ℂ} {X : Type}
      [TopologicalSpace X] [ChartedSpace ℂ X] {p : X → U} {r : Roof p}
      {a : S.A →+* ℂ} (e : Buoy S.C P.F a r) (σ : qbar →+* ℂ)
      {K : Set (ℂ × ℝ)}, IsCompact K →
      (∀ za ∈ K, Metric.closedBall za.1 za.2 ⊆ (U : Set ℂ)) →
      ∃ A : ℝ, 0 < A ∧ ∀ {x y : r.T} {d : ℝ}, ((r.b y).val, d) ∈ K → Edge r x y d →
        ∀ {L : Type} [Fintype L] [DecidableEq L] (ρ : P.G →* Equiv.Perm L) (D : ℕ),
          ‖MovingGates.step σ ρ D (C₁ * D) (e.eval x) (e.eval y) - 1‖ ≤
            A * Real.exp (-(D : ℝ)) := by
  filter_upwards [EdgeShort.holds 1 one_pos] with C₁ short
  intro S P U X _ _ p r a e σ K hK hsafe
  obtain ⟨badge, read⟩ := Anchorage.holds.reads e fun x => diagonal_live P σ (e.eval x)
  obtain ⟨A, hA, fast⟩ := short badge hK hsafe
  refine ⟨A, hA, ?_⟩
  intro x y d hy he L _ _ ρ D
  rw [MovingGates.step, read.step ρ]
  exact fast hy he true (by simp) (read.covers ρ) D

end
end SectionConjecture.LogBound.MovingGates.Vertical
