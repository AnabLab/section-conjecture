import SectionConjecture.LogBound.JointPlan.Centres.Grid
import SectionConjecture.LogBound.JointPlan.Centres.Pair

/-!
# Central frames for the two profiles of Lemma 17.1

`FromCentres` is the geometric hypothesis for a *single* measured
sample. It fixes the source presentations, the ordinary embedding
and the two flags read on each selected lift. The two profiles
already share their points with all the probe observations.

The separate conclusion `RankChecks` is the ten tests before applying
the retraction argument. `Tables.of_centres` records the resulting
division of the construction and the rank calculation.
-/

namespace SectionConjecture.LogBound.JointPlan

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology
open Active Active.Stage Realization MeasuredFlags Centres

attribute [local instance] Frame.finite Lifts.finite
  Wires.mainA Wires.mainB Wires.arcA Wires.arcB

variable {S : MarkedWires.Shape} {w u v : ℕ → ℕ} {h d R t c : ℕ}
  {width ε : ℝ} {B : Scales.Band} {U : Ultrafilter (Active.Stage u v c)}
  {l : Filter ℕ} {f : Frame S h d}

/-- A sampled pair of marked registers, with the measurements
of this frame in both arguments of `Probes`. -/
abbrev Frame.Sampled (f : Frame S h d) (w : ℕ → ℕ) (width ε : ℝ)
    (B : Scales.Band) (U : Ultrafilter (Active.Stage u v c)) (R t : ℕ)
    (z : (f.lifts w width ε t).Sample) :=
  AtCentres (f.wires w width ε) (f.lifts w width ε t) B U R t z

/-- Lemma 17.1 (`lem:table`), hypotheses before the ten tests.
The integral presentations are fixed across the slots. At almost
every ordinary index use the retained lift in each slot to identify
the Hodge data and the two frames, with the §17.3 bounds at its own
embedding. On the grids take the flags and lengths of those lifts. -/
structure FromCentres (hU : Tendsto Active.Stage.world U.toFilter World.good)
    {z : (f.lifts w width ε t).Sample} (p : f.Sampled w width ε B U R t z) : Prop where
  good : (f.lifts w width ε t).Good z (indices hU)
  frames : ∃ e : Presentations f w R, e.small u (indices hU) ∧
    ∀ᶠ i in indices hU, ∀ j, Nonempty (PairAt e B u p.H i ((z i).index j))
  main : OnProfile f.mainFlags z p.main
  arc : OnProfile f.arcFlags z p.arc

/-- The geometric construction of Lemma 17.1, with the same order
of sampling as in `Tables`. It includes the observations on the
two points and makes no demand on the ranks of the restrictions. -/
def Frame.Samples (f : Frame S h d) (w : ℕ → ℕ) (width ε : ℝ)
    (B : Scales.Band) (u v : ℕ → ℕ) (R t : ℕ) (l : Filter ℕ) : Prop :=
  let F : Bands := ⟨S.format width, S.format width⟩
  let K := f.wires w width ε
  Orders (F.diagram ε K.P).A (F.diagram ε K.P).B w l F.exponent →
  Orders (fun k => (K.a k).A) (fun k => (K.a k).B) w l F.exponent →
  ∀ c : ℕ, 1 ≤ c → ∀ (U : Ultrafilter (Active.Stage u v c))
    (hU : Tendsto Active.Stage.world U.toFilter World.good),
    indices hU = l → PreservesZero U l →
    ∀ z : (f.lifts w width ε t).Sample, (f.lifts w width ε t).Good z l →
      ∃ p : f.Sampled w width ε B U R t z, FromCentres hU p

/-- Attach the rank calculation to the particular sample constructed
with its probes. This specialization cannot be applied to arbitrary
regular lifts with label-dependent anchor coordinates. -/
theorem Tables.of_centres (samples : f.Samples w width ε B u v R t l)
    (ranks : ∀ {c : ℕ} {U : Ultrafilter (Active.Stage u v c)}
      (hU : Tendsto Active.Stage.world U.toFilter World.good) {z : (f.lifts w width ε t).Sample}
      (p : f.Sampled w width ε B U R t z), FromCentres hU p → RankChecks p) :
    Tables (f.wires w width ε) (f.lifts w width ε t) B u v R t l := by
  intro hm ha c hc U hU he hz z hg
  obtain ⟨p, hp⟩ := samples hm ha c hc U hU he hz z hg
  exact ⟨p.tests (ranks hU p hp)⟩

/-- Lemma 17.1 (`lem:table`), the rank calculation on the central frames:
the ten tests of the table (trrank l.268, proof l.293–360) on the very
sample of the central frames. The upper rows use the simultaneous frames,
the ordinary minors of §17.3 and the bounded centres; the lower rows use
morphisms of both flags. One integral chart serves every slot because the
shifted `P` and `D` columns lie below their markers on every lift
(`PairAt.commonLift`, `PairAt.arcLift`). Needs further decomposition:
the ten integral charts, the common marker lifts, the sections imposing
zero output and the lower morphisms (`blueprint/Proof-RankTable.md`). -/
theorem RankChecks.of_centres {c : ℕ} {U : Ultrafilter (Active.Stage u v c)}
    (hU : Tendsto Active.Stage.world U.toFilter World.good) {z : (f.lifts w width ε t).Sample}
    {p : f.Sampled w width ε B U R t z} (h : FromCentres hU p) : RankChecks p := by
  sorry

/-- The tables of Lemma 17.1 follow from the construction of the central
frames alone. -/
theorem Tables.of_samples (samples : f.Samples w width ε B u v R t l) :
    Tables (f.wires w width ε) (f.lifts w width ε t) B u v R t l :=
  Tables.of_centres samples fun {_ _} hU {_} _ h => RankChecks.of_centres hU h

end
end SectionConjecture.LogBound.JointPlan
