import SectionConjecture.LogBound.CatalogueLevels.PrescribedReadings
import SectionConjecture.LogBound.JointPlan.Centres.DistanceCap

/-!
# Geometry on the same lifts as the measured profiles

Lemma 17.1, trrank 293–360. The paired presentations may be
chosen for the particular sample. The Hodge record is supplied
before the profiles, but a proof of their geometric identities
may still use both point identifications on the marked layer.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Frame.LayerDistances

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology
open Active Active.Stage Realization MeasuredFlags Centres

attribute [local instance] Frame.finite Lifts.finite Wires.mainA Wires.mainB Wires.arcA Wires.arcB

variable {V : Flags.Survey} {sch : V.Schedule} {Q : GridInputs.Input sch}
  {N : ℕ} {vr : Grid.Rates} {G : GridInputs.Layer Q N vr}
  {S : MarkedWires.Shape} {h d R t : ℕ} {width ε : ℝ}
  {σ : ℕ → ℝ} {B : Scales.Band} {f : Frame S h d}
  (D : f.LayerDistances Q G width ε σ t) (u v : ℕ → ℕ)

/-- Geometric input to one sample, before taking profiles. It is enough
to have the centre calculation on these grids on this layer. -/
def HasCentres (B : Scales.Band) (R : ℕ) : Prop :=
  let A := f.wires sch.scale width ε
  ∀ c : ℕ, 1 ≤ c → ∀ (U : Ultrafilter (Active.Stage u v c))
    (hU : Tendsto Active.Stage.world U.toFilter World.good),
    indices hU = Q.Z.U → PreservesZero U Q.Z.U →
    ∀ z : ((f.withDistances D.distance).lifts sch.scale width ε t).Sample,
      ((f.withDistances D.distance).lifts sch.scale width ε t).Good z Q.Z.U →
      ∃ H : Ranks.Hodge h d R,
        ∀ p : (f.withDistances D.distance).Sampled sch.scale width ε B U R t z,
          p.H = H → OnProfile f.mainFlags z p.main → OnProfile f.arcFlags z p.arc →
          MeasuredPoints A.b Q f.mainFlags z G.sheet (N - 1) σ U p.X →
          MeasuredPoints A.e Q f.arcFlags z G.sheet (N - 1) σ U p.Y →
          FromCentres hU p

variable {D u v}

/-- Apply the measured sample construction at the Hodge record for the
two actual centres. -/
theorem OnPhysical.samples (hD : D.OnPhysical u v B R) (hc : D.HasCentres u v B R) :
    (f.withDistances D.distance).Samples sch.scale width ε B u v R t Q.Z.U := by
  intro _ _ c h₀ U hU hi hz z hg
  obtain ⟨H, hH⟩ := hc c h₀ U hU hi hz z hg
  obtain ⟨p, hp, hm, ha, hX, hY⟩ := hD c h₀ U hU hi hz z hg H
  exact ⟨p, hH p hp hm ha hX hY⟩

/-- The bound for the prescribed readings can be fixed before
choosing their geometry. No computation of the ranks is used. -/
theorem OnPhysical.bounded (hD : D.OnPhysical u v B R) (H : Ranks.Hodge h d R)
    (hε : 0 < ε) (hf : (f.wires sch.scale width ε).Fits u Q.Z.U)
    (hs : ∀ i, u i = sch.scale i ^ 2) (hu : StrictMono u) (hv : StrictMono v)
    (hb : ∃ C : ℝ, ∀ᶠ i in (Q.Z.U : Filter ℕ), ∀ a j, D.distance i a j ≤ C) :
    ∀ᶠ i in (Q.Z.U : Filter ℕ), ∀ a j, D.distance i a j ^ 2 ≤ distanceCap S width ε t ^ 2 := by
  have h : ∀ᶠ i in (Q.Z.U : Filter ℕ), ∀ a j,
      (f.withDistances D.distance).distance i a j ^ 2 ≤ distanceCap S width ε t ^ 2 := by
    refine D.bounded (B := B) (R := R) hε hf hs hu hv hb ?_
    intro c hc U hU hi hz z hg
    obtain ⟨p, _⟩ := hD c hc U hU hi hz z hg H
    exact ⟨p⟩
  filter_upwards [h] with i hi a j
  rw [← D.withDistances_distance]
  exact hi a j

end
end SectionConjecture.LogBound.JointPlan.Frame.LayerDistances
