import SectionConjecture.LogBound.BoundaryCosts.PairedSlices
import SectionConjecture.LogBound.JointPlan.Centres.MovingReset

/-!
# Change the final moving alphabet on the calibrated disk

Trwindow 92–116. Put the marking after both grade operations. Keep
the original input gates and scalar data, and prepare the resulting
packet in this order from the start.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice
open scoped Grid Alphabet

local instance : InterpolationSystem := recovery.sky

variable {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
  {k η J ε G : ℝ} {M : ℕ}

variable [OriginalSpaceLaws] [Arena.Facts] {e : ℝ}
  {w : Regime} {U : Ultrafilter ℕ} {τ : ℕ → ℕ}
  {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
  (a : ThermalSamples.Sample k U τ T) [a.c.fuel.Policy]
  [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]

open JointPlan.Centres

namespace Moving

variable (v : Moving ι k J ε) (r : AddAut v.Y)

/-- The same inputs and grades in a different final marking.
The template and the price cloud are fixed. -/
def post : Moving ι k J ε :=
  { v with m := ⟨v.m.src, v.m.pat.post r⟩}

omit [OriginalSpaceLaws] in
/-- The final change acts on the entire sample, after the two
successive grade operations. -/
theorem post_sample {A : Arena} (t : ℝ) (song : BlockStates ι v.R A) :
    (v.post r).m.sample t song = run r.toEquiv (v.m.sample t song) :=
  v.m.pat.eval_post r _

variable {v} {d : ThermalData k} {I : d.c.fuel.SynchronizedShift d.c.fuel.A}
    {song : Spin → BlockStates ι v.R d.c.fuel.A}

/-- Transport the calibration without changing the price, slice,
loop or shear data on any of the wires. -/
def Calibration.post (h : v.Calibration d I song η G M) (r : AddAut v.Y) :
    (v.post r).Calibration d I song η G M :=
  ⟨h.L, h.D, h.δ, h.pos, ⟨h.ready.one, h.ready.fits, h.ready.plan, h.ready.reset⟩,
    h.price, h.paid, h.restrict, h.modulus, h.loops, h.vertical⟩

end Moving

namespace Paired

variable {a} {I : a.c.fuel.SynchronizedShift a.c.fuel.A}
  (v : Paired a ι I w η J ε e G M) (r : AddAut v.moving.Y)

/-- Install the final moving permutation on this same disk and keep
the entire scalar preparation at the original endpoints. -/
def post : Paired a ι I w η J ε e G M :=
  { v with
    moving := v.moving.post r
    y := fun z => run r.toEquiv (v.y z)
    geom := MarkedFibre.spec_run r v.geom (fun _ _ _ _ => v.moving.post_sample r _ _)
    move := v.move.post r }

/-- The arithmetic family is unchanged at every replica and phase. -/
theorem post_gates : (v.post r).move.gates = v.move.gates := rfl

end Paired
end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice
