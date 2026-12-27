import SectionConjecture.LogBound.SeedEstimates.Program
import SectionConjecture.LogBound.BoundaryCosts.PhysicalCalibration

/-!
# Both preparations at the same depth

Pojoin lines 19–37 and trcal 114–189. Install the two issued
programs on the same sample and shift. Their full evaluation tables
and chosen preparations remain visible in the resulting seeds.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice
open scoped Grid Alphabet

local instance : InterpolationSystem := recovery.sky

variable [OriginalSpaceLaws] [Arena.Facts] {k η J ε e : ℝ}
  {w : Regime} {U : Ultrafilter ℕ} {τ : ℕ → ℕ}
  {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
  (a : ThermalSamples.Sample k U τ T) [a.c.fuel.Policy]
  [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]

/-- Use the thermal data of the retained sample itself. -/
def retained : ThermalData k where
  c := a.c
  policy := inferInstanceAs a.c.fuel.Policy
  flagTemplateLaws := a.laws
  matchedTemperature := a.matched
  east := a.east

/-- Inputs before choosing the calendar, phases, cast or private
roots. In particular the seed estimates themselves are conclusions. -/
structure Paired (I : a.c.fuel.SynchronizedShift a.c.fuel.A) (w : Regime)
    (η J ε e : ℝ) where
  moving : Program k η J ε
  η' : ℝ
  scalar : Program k η' J ε
  power : moving.ℓ.S true = k ^ e
  exponent : e ≤ w.βmax
  span : Lengths.span ((moving.N : ℝ) * moving.N) moving.temp.width J (ε/4) ≤ w.L
  state : ℂ → ℝ → BlockStates moving.ι moving.R a.c.fuel.A
  arg : Spin → ℝ
  sector : Set ℝ
  angle : ∀ θ, arg θ ∈ sector
  y : ℂ → a.c.fuel.A moving.Y
  geom : SpecAt moving.temp.width k (moving.ℓ.S true) w.C (ε/16)
    (fun z u => moving.m.sample moving.temp.width (state z u)) y sector
  defect : ∀ θ, (Budget.phases (moving.ℓ.S true) state arg θ).Still moving.temp.width
    (moving.budget.η * Real.log k)
  move : moving.Calibration (retained a) I (Budget.phases (moving.ℓ.S true) state arg)
  paths : ∀ z, CuspPath.Family scalar.P scalar.o scalar.d (band scalar.ι scalar.p z)
  cusp : scalar.mesh = tateMesh paths
  song : Spin → BlockStates scalar.ι scalar.R a.c.fuel.A
  y' : a.c.fuel.A scalar.Y
  height : 0 ≤ scalar.ℓ.S true
  cap : Caps 0 scalar.temp.width y'
  circle : ∀ θ, dist y' (scalar.m.sample scalar.temp.width (song θ)) ≤ ε/16 * √(Real.log k)
  still : ∀ θ, (song θ).Still scalar.temp.width (scalar.budget.η * Real.log k)
  fixed : scalar.Calibration (retained a) I song

namespace Paired

variable {a} {I : a.c.fuel.SynchronizedShift a.c.fuel.A} (v : Paired a I w η J ε e)
  (he : 0 < ε)
  (inner : ∀ β ≤ w.βmax, ∀ z : ℂ, ‖z‖ ≤ Real.exp (-w.C * k) → z ∈ specDom (k ^ β))

include he inner in
/-- Use the moving and constant estimates without altering their
marked operands, coefficient embeddings, or phase tables. -/
def seed : Seeds I (melodies k η) w ε where
  Y := v.moving.Y
  P := v.moving.p.inputsOf v.moving.ι
  K := v.moving.K
  ℓ := v.moving.ℓ
  σ := v.moving.place
  g := v.moving.gates
  d := v.moving.prep
  q := v.moving.q
  J := J
  t := v.moving.t
  y := v.y
  Y' := v.scalar.Y
  P' := v.scalar.p.inputsOf v.scalar.ι
  K' := v.scalar.K
  ℓ' := v.scalar.ℓ
  σ' := v.scalar.place
  M' := melodies k v.η'
  g' := v.scalar.gates
  d' := v.scalar.prep
  q' := v.scalar.q
  J' := J
  t' := v.scalar.t
  y' := v.y'
  moving := v.moving.budget.moving he v.move.pos v.moving.temp.width_nonneg
    v.move.ready v.move.room v.power v.exponent inner v.move.verified.1
    v.defect v.move.verified.2 v.angle v.geom v.span
  fixed := v.scalar.budget.scalar he v.fixed.pos v.scalar.temp.width_nonneg v.height
    v.fixed.ready v.fixed.room v.fixed.verified.1 v.still v.fixed.verified.2 v.cap v.circle

omit [Arena.Facts] in
/-- Every scalar page is private. This is a property of the
original arithmetic gates, so it holds before the board is sampled. -/
theorem private_scalar (n : ℕ) :
    ∀ x x' : Torus, x false = x' false →
      ∀ z, act v.scalar.ℓ v.scalar.place v.scalar.gates I x n z =
        act v.scalar.ℓ v.scalar.place v.scalar.gates I x' n z := by
  apply Physical.private_of_tate
  unfold Program.gates
  rw [v.cusp]
  exact tate_slot v.paths v.fixed.field.cover k v.η' n

/-- The sampling properties of these exact seeds, including the
issued horizontal exponent and both continuity bounds. -/
theorem sampling : Physical.SamplingData (a := a) (v.seed he inner) e :=
  ⟨v.power, v.move.verified.1, v.fixed.verified.1, v.private_scalar⟩

end Paired
end
end SectionConjecture.LogBound.SeedEstimates
