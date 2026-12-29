import SectionConjecture.LogBound.BoundaryCosts.PairedSlices
import SectionConjecture.LogBound.SeedEstimates.DiskChange

/-!
# Choosing both preparations along the height filter

Pojoin 19–37 and trcal 114–189. Keep the moving labels, coordinate
types, tariff bound and stamped entry fixed. The seating, list of
issued wires and calibrated angular scale may depend on the height.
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
  {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
  [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
  {I : a.c.fuel.SynchronizedShift a.c.fuel.A}

namespace Paired

/-- Choose the sector of actual phases and use the comparison flags
for the split scalar. Equal markings and close rolls pay its cap and
circle bound at the same height. -/
def assemble
    (moving : Moving ι k J ε) (η' : ℝ) (scalar : Program k η' J ε)
    (power : moving.ℓ.S true = k ^ e) (exponent : e ≤ w.βmax)
    (span : Lengths.span ((moving.N : ℝ) * moving.N) moving.temp.width J (ε / 4) ≤ w.L)
    (state : ℂ → ℝ → BlockStates ι moving.R a.c.fuel.A) (arg : Spin → ℝ)
    (y : ℂ → a.c.fuel.A moving.Y)
    (geom : SpecAt moving.temp.width k (moving.ℓ.S true) w.C (ε / 16)
      (fun z u => moving.m.sample moving.temp.width (state z u)) y (Set.range arg))
    (defect : ∀ θ, (Budget.phases (moving.ℓ.S true) state arg θ).Still moving.temp.width
      (moving.budget.η * Real.log k))
    (move : moving.Calibration (retained a) I (Budget.phases (moving.ℓ.S true) state arg) η G M)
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
    Paired a ι I w η J ε e G M where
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
/-- Intersect all the estimates before selecting the height. Use the
same moving coordinates at each height and the same paid entry for
every family. -/
theorem eventually_paired {α : Type} {F : Filter α} {ks : α → ℝ} {Us : α → Ultrafilter ℕ}
    {τs : α → ℕ → ℕ} {Ts : ∀ s i, Thermal (VolumeComparison.tick (τs s i))}
    (smp : ∀ s, ThermalSamples.Sample (ks s) (Us s) (τs s) (Ts s))
    [∀ s, (smp s).c.fuel.Policy] [∀ s, Fact (FlagTests.FlagTemplateLaws (smp s).c.fuel.C)]
    (Is : ∀ s, (smp s).c.fuel.SynchronizedShift (smp s).c.fuel.A)
    (ηs : α → ℝ) (moving : ∀ s, Moving ι (ks s) J ε)
    (η' : α → ℝ) (scalar : ∀ s, Program (ks s) (η' s) J ε)
    (exponent : e ≤ w.βmax)
    (state : ∀ s, ℂ → ℝ → BlockStates ι (moving s).R (smp s).c.fuel.A)
    (arg : α → Spin → ℝ)
    (move : ∀ᶠ s in F, Nonempty ((moving s).Calibration (retained (smp s)) (Is s)
      (Budget.phases ((moving s).ℓ.S true) (state s) (arg s)) (ηs s) G M))
    (paths : ∀ s z, CuspPath.Family (scalar s).P (scalar s).o (scalar s).d
      (band (scalar s).ι (scalar s).p z))
    (cusp : ∀ s, (scalar s).mesh = tateMesh (paths s))
    [∀ s b, Fintype ((scalar s).ι b)] [∀ s b, DecidableEq ((scalar s).ι b)]
    (ω : ∀ s, ℤ → ComplexState (smp s).c.fuel.A (scalar s).temp Unit)
    (x : ∀ s, Spin → HodgeState.Flags (scalar s).ι (scalar s).R)
    (f : ∀ s, HodgeState.Flags (scalar s).ι (scalar s).R) (δ : α → ℝ)
    (fixed : ∀ᶠ s in F, Nonempty ((scalar s).Calibration (retained (smp s)) (Is s)
      (fun θ => HodgeState.states (ω s) (x s θ))))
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
    ∀ᶠ s in F, Nonempty (Paired (smp s) ι (Is s) w (ηs s) J ε e G M) := by
  filter_upwards [power, span, geom, defect, hd, mark, close, room, height, still, move, fixed]
    with s p sp ⟨y, g⟩ de d m c r he st ⟨mv⟩ ⟨fx⟩
  exact ⟨assemble (moving s) (η' s) (scalar s) p exponent sp (state s) (arg s) y g de
    mv (paths s) (cusp s) (ω s) (x s) (f s) d m c r he st fx⟩

/-- Install and sample the paired preparations at all sufficiently
late indices on which the inner disk condition holds. -/
theorem eventually_seeds {α : Type} {F : Filter α} {ks : α → ℝ} {Us : α → Ultrafilter ℕ}
    {τs : α → ℕ → ℕ} {Ts : ∀ s i, Thermal (VolumeComparison.tick (τs s i))}
    (smp : ∀ s, ThermalSamples.Sample (ks s) (Us s) (τs s) (Ts s))
    [∀ s, (smp s).c.fuel.Policy] [∀ s, Fact (FlagTests.FlagTemplateLaws (smp s).c.fuel.C)]
    (Is : ∀ s, (smp s).c.fuel.SynchronizedShift (smp s).c.fuel.A) (ηs : α → ℝ)
    (he : 0 < ε)
    (inner : ∀ᶠ s in F, ∀ β ≤ w.βmax, ∀ z : ℂ,
      ‖z‖ ≤ Real.exp (-w.C * ks s) → z ∈ specDom (ks s ^ β))
    (paired : ∀ᶠ s in F, Nonempty (Paired (smp s) ι (Is s) w (ηs s) J ε e G M)) :
    ∀ᶠ s in F, ∃ v : Seeds (Is s) (melodies (ks s) (ηs s)) w ε,
      Physical.SamplingData (a := smp s) v e := by
  filter_upwards [inner, paired] with s hs ⟨v⟩
  exact ⟨v.seed he hs, v.sampling he hs⟩

end Paired
end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice
