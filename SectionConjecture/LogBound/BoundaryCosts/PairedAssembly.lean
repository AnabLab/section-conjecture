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
def assemble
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

omit [Arena.Facts] in
/-- **Row S5, eventually.** Along a filter `F` of height indices (the outer height index of
the log scale, with `ks s = K.height s` and the fuel arena of the retained sample `smp s`),
if every estimate holds eventually, then eventually there is a choice of `Paired` with these
programs, states and calibrations (`Paired.assemble`). The disk estimate `geom` has the form
of the descent `DiskDescent.eventually_spec`: eventually some field `y` with `SpecAt`.
The eventual sets are intersected before the index is chosen. For recentred blocks, `defect` and `still` are the conclusions
of `HodgeState.still` (MarkedBlocks.lean): `HodgeState.states (fun j => W j s) (x s θ)` is
by definition `HodgeState.blocks W R x s θ`. -/
theorem eventually_paired {ι : Type} {F : Filter ι} {ks : ι → ℝ} {Us : ι → Ultrafilter ℕ}
    {τs : ι → ℕ → ℕ} {Ts : ∀ s i, Thermal (VolumeComparison.tick (τs s i))}
    (smp : ∀ s, ThermalSamples.Sample (ks s) (Us s) (τs s) (Ts s))
    [∀ s, (smp s).c.fuel.Policy] [∀ s, Fact (FlagTests.FlagTemplateLaws (smp s).c.fuel.C)]
    (Is : ∀ s, (smp s).c.fuel.SynchronizedShift (smp s).c.fuel.A)
    (moving : ∀ s, Program (ks s) η J ε) (η' : ι → ℝ) (scalar : ∀ s, Program (ks s) (η' s) J ε)
    (exponent : e ≤ w.βmax)
    (state : ∀ s, ℂ → ℝ → BlockStates (moving s).ι (moving s).R (smp s).c.fuel.A)
    (arg : ι → Spin → ℝ)
    (move : ∀ s, (moving s).Calibration (retained (smp s)) (Is s)
      (Budget.phases ((moving s).ℓ.S true) (state s) (arg s)))
    (paths : ∀ s z, CuspPath.Family (scalar s).P (scalar s).o (scalar s).d
      (band (scalar s).ι (scalar s).p z))
    (cusp : ∀ s, (scalar s).mesh = tateMesh (paths s))
    [∀ s b, Fintype ((scalar s).ι b)] [∀ s b, DecidableEq ((scalar s).ι b)]
    (ω : ∀ s, ℤ → ComplexState (smp s).c.fuel.A (scalar s).temp Unit)
    (x : ∀ s, Spin → HodgeState.Flags (scalar s).ι (scalar s).R)
    (f : ∀ s, HodgeState.Flags (scalar s).ι (scalar s).R) (δ : ι → ℝ)
    (fixed : ∀ s, (scalar s).Calibration (retained (smp s)) (Is s)
      (fun θ => HodgeState.states (ω s) (x s θ)))
    (power : ∀ᶠ s in F, (moving s).ℓ.S true = ks s ^ e)
    (span : ∀ᶠ s in F,
      Lengths.span (((moving s).N : ℝ) * (moving s).N) (moving s).temp.width J (ε / 4) ≤ w.L)
    (geom : ∀ᶠ s in F, ∃ y : ℂ → (smp s).c.fuel.A (moving s).Y,
      SpecAt (moving s).temp.width (ks s) ((moving s).ℓ.S true) w.C (ε / 16)
        (fun z u => (moving s).m.sample (moving s).temp.width (state s z u)) y
        (Set.range (arg s)))
    (defect : ∀ᶠ s in F, ∀ θ, (Budget.phases ((moving s).ℓ.S true) (state s) (arg s) θ).Still
      (moving s).temp.width ((moving s).budget.η * Real.log (ks s)))
    (hd : ∀ᶠ s in F, 0 ≤ δ s)
    (mark : ∀ᶠ s in F, ∀ θ b r g, (f s b r g).m = (x s θ b r g).m)
    (close : ∀ᶠ s in F, ∀ θ b r g, dist ((f s b r g).roll (ω s)) ((x s θ b r g).roll (ω s)) ≤ δ s)
    (room : ∀ᶠ s in F,
      √(Nat.card (scalar s).m.src.J : ℝ) * δ s ≤ ε / 16 * √(Real.log (ks s)))
    (height : ∀ᶠ s in F, 0 ≤ (scalar s).ℓ.S true)
    (still : ∀ᶠ s in F, ∀ θ, (HodgeState.states (ω s) (x s θ)).Still (scalar s).temp.width
      ((scalar s).budget.η * Real.log (ks s))) :
    ∀ᶠ s in F, Nonempty (Paired (smp s) (Is s) w η J ε e) := by
  filter_upwards [power, span, geom, defect, hd, mark, close, room, height, still]
    with s p sp ⟨y, g⟩ de d m c r he st
  exact ⟨assemble (moving s) (η' s) (scalar s) p exponent sp (state s) (arg s) y g de
    (move s) (paths s) (cusp s) (ω s) (x s) (f s) d m c r he st (fixed s)⟩

end Paired
end
end SectionConjecture.LogBound.SeedEstimates
