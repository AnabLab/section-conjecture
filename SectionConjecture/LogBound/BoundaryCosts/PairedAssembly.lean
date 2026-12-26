import SectionConjecture.LogBound.BoundaryCosts.Paired
import SectionConjecture.LogBound.SeedEstimates.DiskChange

/-!
# Choosing the paired preparations at one height index

Part of #2098 (row S5) and #2721. The fields of `Paired` that follow from what is already
proved are derived here; the others are named inputs.

* The sector is the range of the phase argument, so every argument is permitted.
* The scalar song is the recentred state of the actual scalar flags at each phase, and the
  split scalar `y'` is the sample of the constant comparison flags. The cap and the circle
  bound at accuracy `ε / 16` are `HodgeState.scalar`, from equal markings and close rolls
  (row S7).
* The Tate mesh of the scalar program is an input together with its paths (`cusp`).

The moving program, the geometric estimate `geom` (row S2 at this index), the defects
`defect` and `still` (from `SeedEstimates.still` at the same outer height index), and the
two calibrations `move` and `fixed` (rows S4 and S4v) are inputs. At the outer height index
`s` of the log scale, `k = K.height s` and the arena is the fuel arena of the retained sample;
all eventual estimates are intersected before this choice is made.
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
  {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
  [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
  {I : a.c.fuel.SynchronizedShift a.c.fuel.A}

namespace Paired

/-- **Row S5 at one height index.** The paired preparations from the moving data, the scalar
program with its Tate paths, and the actual scalar flags `x θ` with a constant comparison `f`
of the same marking and close rolls. The sector is the range of `arg`; the song, the split
scalar, its cap and its circle bound are derived. -/
def assemble [a.c.fuel.A.FlagInterpolation] [a.c.fuel.A.Fold]
    (moving : Program k η J ε) (η' : ℝ) (scalar : Program k η' J ε)
    (power : moving.ℓ.S true = k ^ e) (exponent : e ≤ w.βmax)
    (span : Lengths.span ((moving.N : ℝ) * moving.N) moving.temp.width J (ε / 4) ≤ w.L)
    (state : ℂ → ℝ → BlockStates moving.ι moving.R a.c.fuel.A) (arg : Spin → ℝ)
    (y : ℂ → a.c.fuel.A moving.Y)
    (geom : SpecAt moving.temp.width k (moving.ℓ.S true) w.C (ε / 16)
      (fun z u => moving.m.sample moving.temp.width (state z u)) y (Set.range arg))
    (defect : ∀ θ, (Budget.phases (moving.ℓ.S true) state arg θ).Still moving.temp.width
      (moving.budget.η * Real.log k))
    (move : moving.Calibration (retained a) I (Budget.phases (moving.ℓ.S true) state arg))
    (paths : ∀ z, CuspPath.Family scalar.P scalar.o scalar.d (band scalar.ι scalar.p z))
    (cusp : scalar.mesh = tateMesh paths)
    [∀ b, Fintype (scalar.ι b)] [∀ b, DecidableEq (scalar.ι b)]
    (ω : ℤ → ComplexState a.c.fuel.A scalar.temp Unit)
    (x : Spin → HodgeState.Flags scalar.ι scalar.R) (f : HodgeState.Flags scalar.ι scalar.R)
    {δ : ℝ} (hd : 0 ≤ δ)
    (mark : ∀ θ b r g, (f b r g).m = (x θ b r g).m)
    (close : ∀ θ b r g, dist ((f b r g).roll ω) ((x θ b r g).roll ω) ≤ δ)
    (room : √(Nat.card scalar.m.src.J : ℝ) * δ ≤ ε / 16 * √(Real.log k))
    (height : 0 ≤ scalar.ℓ.S true)
    (still : ∀ θ, (HodgeState.states ω (x θ)).Still scalar.temp.width
      (scalar.budget.η * Real.log k))
    (fixed : scalar.Calibration (retained a) I (fun θ => HodgeState.states ω (x θ))) :
    Paired a I w η J ε e where
  moving := moving
  η' := η'
  scalar := scalar
  power := power
  exponent := exponent
  span := span
  state := state
  arg := arg
  sector := Set.range arg
  angle θ := ⟨θ, rfl⟩
  y := y
  geom := geom
  defect := defect
  move := move
  paths := paths
  cusp := cusp
  song θ := HodgeState.states ω (x θ)
  y' := scalar.m.sample scalar.temp.width (HodgeState.states ω f)
  height := height
  cap := (HodgeState.scalar ω scalar.m mark close hd room).1
  circle θ := (HodgeState.scalar ω scalar.m mark close hd room).2 θ
  still := still
  fixed := fixed

end Paired
end
end SectionConjecture.LogBound.SeedEstimates
