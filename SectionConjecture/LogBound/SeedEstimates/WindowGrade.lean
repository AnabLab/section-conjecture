import SectionConjecture.LogBound.SeedEstimates.CuspPhase
import SectionConjecture.LogBound.SeedEstimates.DetectorWindow
import SectionConjecture.LogBound.SeedEstimates.MovingGrades

/-!
# Paired grades at a displaced detector return

The left slope is chosen at the source of the return. The given
embedding carries it to the evaluated slope of the active arm. The
other arm is constant. The two notes use one phase and one turn.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.M5

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open Period HodgeBounds.FourierGates CircleSeed.GeometricTree.Detector
open scoped Classical

variable [Tangent.Current] {X : SystemData} {n : FI} {Y : HodgeEstimate n}
    {H : Hall} (w : DetectorData X Y) (f : Pass H X.X.H) (a : Y.ι) (c : H.A)
    (ℓ : PrescribedBranch ℂ) (p : EmbeddingReturn H)

/-- Before evaluating the slope, take the source mark of this same return. -/
def grade : Displaced.Grade n where
  X := Y
  p := w.give (p.pass f)
  left := Pi.single a (H.eval p.x c)
  right := 0
  phase _ := phase ℓ
  turn _ := turn ℓ

theorem grade_left :
    (grade w f a c ℓ p).p.φ ∘ (grade w f a c ℓ p).left =
      (Pi.single a (H.eval p.y c) : Y.ι → ℂ) := by
  change p.φ ∘ (Pi.single a (H.eval p.x c) : Y.ι → ℂ) = _
  funext j
  by_cases hj : j = a
  · subst j
    rw [Function.comp_apply, Pi.single_eq_same, Pi.single_eq_same]
    exact p.spec c
  · simp [Pi.single_eq_of_ne hj]

theorem grade_right :
    (grade w f a c ℓ p).p.φ ∘ (grade w f a c ℓ p).right = (0 : Y.ι → ℂ) := by
  funext i
  exact map_zero p.φ

variable {w f}

/-- Choose the depth once on the window, before the two sampling
depths. Every displaced return there works for every choice of angle. -/
theorem window_fits {d : ℕ} (h : Y.Good d) (unit : IsUnit (f.ψ (denominator w)))
    (W : Set H.Mark) (hW : IsCompact W) (hS : ∀ x ∈ W, (w.j.comp f).lift x ∈ Y.S) :
    ∃ u : ℝ, 1 ≤ u ∧ ∀ (ℓ : PrescribedBranch ℂ), Y.K * u < ℓ.S true →
      Y.K * u ≤ ℓ.S false → ∀ (p : EmbeddingReturn H), p.y ∈ W →
        ∀ {N : ℕ}, d + d < N → ∀ arg : Spin → ℝ,
          (grade w f a c ℓ p).Fits N (ℓ.S true) arg := by
  obtain ⟨u, hu, hr, ha⟩ := uniform_window h unit a c W hW hS
  refine ⟨u, hu, fun ℓ hs ht p hp N hn arg =>
    ⟨d, u, ℓ.S false, hn, h, hr _ hp, ?_, ?_, hs, ht, fun θ => phase_bounds ℓ (arg θ)⟩⟩
  · rw [grade_left]
    exact ha _ hp
  · rw [grade_right]
    change ‖(0 : Y.ι → ℂ)‖ ≤ Real.exp u
    simpa using (Real.exp_pos u).le

end SectionConjecture.LogBound.SeedEstimates.M5
