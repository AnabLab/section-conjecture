import SectionConjecture.LogBound.CalibratedSides.Steady
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CalibrationTest

/-!
# Calibration on the actual three-factor space

Section 21 and [M, K.3]. Match the two actions on the hall,
then use the pinned rectangular test in the completion.
-/

namespace SectionConjecture.LogBound.CalibratedSides

noncomputable section

open OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Circuit Presentation CAT HodgeBounds HodgeBounds.DiagramBounds
open Filter MeasureTheory
open scoped Alphabet Topology

variable [Digit] [OriginalSpaceLaws] {F : ThermalInput} [F.Policy]
    [Fact (FlagTests.FlagTemplateLaws F.C)]
    {r : F.SynchronizedShift F.A} {s : Study r}
    {b : Study.Cast r} {θ : Torus} {A η δ : ℝ}

open AnnularComparison

omit [Digit] [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)] in
/-- For a flat motion the action on the hall agrees with
the admissible action. The two have the same twist. -/
theorem act {X : Safe F.C.mood} (u : Mov X X) (hu : u.Flat) (x : Hall F.C X) :
    u.act F.C x = run (u.toAdmissibleGate hu) x := by
  apply Zone.ext
  rw [Mov.val_act, Hall.val_run]

/-- Transfer the baseline loss to the completed tensor product.
The baseline of the three factors is the actual hall origin. -/
theorem origin {n : ℕ} (u : s.lab n ⇝ s.lab n) :
    dist (s.o n) (run u (s.o n)) =
      dist (hallO F.C _) (run u (hallO F.C _)) := by
  rw [Study.o, ← AuxiliaryCompletion.put_run, AuxiliaryCompletion.dist_put]
  have e : TorchScene.o F n (s.mode n) = hallO F.C (s.lab n) := by
    simp only [TorchScene.o, Study.lab, TorchScene.screen, Hall.hallO_pair]
  rw [e]

/-- Transfer the recovery action to the completed tensor product.
No approximation or change of the centre occurs. -/
theorem edge {n : ℕ} (hu : (s.action n θ).Flat) :
    s.moved n θ = run ((s.action n θ).toAdmissibleGate hu) (s.edge n) := by
  rw [Study.edge, ← AuxiliaryCompletion.put_run, Study.moved, TorchScene.moved, act _ hu]

omit [Fact (FlagTests.FlagTemplateLaws F.C)] in
/-- Specialize the pinned rectangular test to the mode register
of the diagram. Heterogeneous equality only identifies the two
copies of the same matrix across the prescribed mode equality. -/
theorem peak {X : Type} [PeriodBounds.Alphabet X] {n : ℕ} {ε : ℝ}
    {g : AverageRule F η X X}
    {x : AuxiliaryCompletion F.C F.Bin (F.page n X)}
    {y : Hall F.C (F.page n X)} (h : Still ε δ g x y)
    {M : Safe F.C.mood} (hm : M = F.mode η n)
    (u : TorchScene.screen F n X M ⇝ TorchScene.screen F n X M)
    (hg : ∀ᶠ i in F.b.U, HEq (u.mat i) (g n i).val)
    (ho : dist (hallO F.C _) (run u (hallO F.C _)) ≤ δ * uMac F.k n) :
    Rect.shift u x (AuxiliaryCompletion.put F.Bin y)
      (AuxiliaryCompletion.o F.C F.Bin M) ≤ ε * uMac F.k n := by
  subst M
  exact h.peak u (hg.mono fun _ hi => eq_of_heq hi) ho

end
end SectionConjecture.LogBound.CalibratedSides
