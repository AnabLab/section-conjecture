import SectionConjecture.LogBound.TerminalFrames.Sweep
import SectionConjecture.LogBound.ValuedCenter.Actions

/-!
# Distance preservation for the actual terminal unit

Lemma 21.5, equation `eq:strip5`. The correction is chosen
before the reference flag. Different compatible flags and
different volume corrections therefore use literally the same gate.
-/

namespace SectionConjecture.LogBound.TerminalFrames

noncomputable section

open OAI.NumberTheory.Transcendence PadicSchanuel
open Polylogarithm FourierFrames Matrix
open TorusActions TorusCovariance
open LocalWeights LocalWeights.UltrametricAbsoluteValue
open scoped Classical
variable [HasFullValueGroup] {S : Shape} {k : ℕ} {c : S.Code} {i : S.Q}
open Tensor Schanuel Schanuel.Presentation Schanuel.ShiftedLattice Filter
open PadicSchanuel.LatticeGeometry
open OAI.Analysis
open scoped ValuedScan

variable {ι : Type} {L : Reg ι} {W : ValuedEnvironment ι}

namespace Sweep

variable (a : Sweep c i k L)

/-- A presentation with no intermediate taps. Its sole use
is to read bounds on both matrices independently of any flag. -/
def base (W : ValuedEnvironment ι) (L : Reg ι) : Taps.Family W L where
  flag _ :=
    { J := Empty
      Q := fun _ => Unit
      π := fun _ _ => ()
      base := 0
      site := fun _ => 0 }
  bound _ := 0
  mild := by simpa using W.mild_const 0
  base _ := le_of_eq (abs_zero)
  site _ _ := le_of_eq (abs_zero)

/-- All returns respect the empty list. -/
theorem empty (W : ValuedEnvironment ι) : a.Compatible (base W L) :=
  Eventually.of_forall fun _ _ e => nomatch e

/-- The cloud operator is given by the original frame
matrices, ordered with the two fresh modes at the end. -/
def gate (W : ValuedEnvironment ι) : ValuedAction.Gate W (L.prod a.modes) :=
  Taps.Family.gate (U := a.matrix) (a.collects _ (a.empty W)).1 (a.collects _ (a.empty W)).2

variable [ValuedLatticeLaws] {r : ValuedOriginComponent W (L.prod a.modes)} {t : ℝ}

/-- Subtracting the volume at each cloud index leaves the
measured reading fixed at the finite place. -/
theorem fixed (F : Taps.Family W L) (h : a.Compatible F)
    (hr : r.val = shift (ValuedCenter.center (F.tapped a.modes).lat) t) : (a.gate W).act r = r := by
  obtain ⟨f, b⟩ := a.collects F h
  exact ValuedCenter.stabilize (D := a.gate W) f.admits b.admits hr

/-- Equation (21.5). The same operator preserves the distance
to each compatible tapped reference, for every tested point. -/
theorem strip (F : Taps.Family W L) (h : a.Compatible F)
    (hr : r.val = shift (ValuedCenter.center (F.tapped a.modes).lat) t)
    (x : ValuedOriginComponent W (L.prod a.modes)) :
    dist ((a.gate W).act x) r = dist x r := by
  simpa only [a.fixed F h hr] using (a.gate W).dist_eq x r

end Sweep

end
end SectionConjecture.LogBound.TerminalFrames
