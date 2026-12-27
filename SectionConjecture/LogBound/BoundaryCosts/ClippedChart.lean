import SectionConjecture.LogBound.BoundaryCosts.Tate

/-!
# Install a clipped seed disk at the physical board

Proof-NativePanel §4, Supplement 3, Proposition 15. Carry the
clipped disk into the chart by a map preserving centres, prices
and lattice operations. Use the same map and cast for the boundary
expression, the disk, and the target at zero.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.BoundaryCosts

noncomputable section

open Filter Topology MeasureTheory OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost
open Construction JointPlan Flags Flags.PhaseTests
open VolumeComparison HodgeBounds.DiagramBounds
open ProductDisks

local instance : InterpolationSystem := recovery.sky


open HodgeBounds
open scoped Alphabet

variable [Digit] [OriginalSpaceLaws]
    {Y : Type} [PeriodBounds.Alphabet Y] [AddCommGroup Y] {P : SeedTable}
    {k : ℝ} {c : GateScale k}
    [c.fuel.Policy] [Fact (FlagTests.FlagTemplateLaws c.fuel.C)]
    {K : Type} [Field K] {ℓ : PrescribedBranch K} {σ : K →+* ℂ} {M : ℕ → Reg ℕ}
    {g : ∀ n, (counter k M n).GateEvaluation P (Fleet Bool K)}
    {d : SeedPreparation P Y} {q : Probe Y} {J t : ℝ}
    {I : c.fuel.SynchronizedShift c.fuel.A}
    {y : ℂ → c.fuel.A Y} {ε : ℝ}
    {b : (fest I M).Cast}
    {w : Regime} {n m p : ℕ}

variable {ι : Type} {F : Pod ι} {r : Pitch F} [Mask.Full r.m]
  {s : r.Stock} {X : Safe F.C.mood}

/-- Install a disk and the same strip centre in the chosen factor.
The specialization estimate is given on a closed ball. -/
theorem disk_input (a : SeedEstimates.Disk ℓ σ g d q J t I y w.L w.C ε b)
    (put : (fest I M).hall d b.n → s.P X) (hw : WMap put)
    {C : ℝ} (hb : Supply.Bills put C) :
    ∃ D, DiskInput (ℓ.S true) w.L (signal k b.n) (put ∘ a.f) D := by
  obtain ⟨D, hD⟩ := a.strip
  exact ⟨put D, (a.holo.map hw).mono Metric.ball_subset_closedBall,
    fun z hz => hb.strip_iff.mpr (hD z (Metric.ball_subset_closedBall hz))⟩

/-- The remaining sampling data before the moving disk is installed.
The common register, phases and arithmetic expression are fixed. -/
structure Sampling (w : Regime) (k S R : ℝ) (p n : ℕ) where
  ready : w.Ready k
  H : ℝ
  θ : ℝ
  β : ℝ
  large : w.lo ≤ H
  positive : 0 < θ
  narrow : θ ≤ w.hi
  exponent : β ≤ w.βmax
  power : S = k ^ β
  ι : Type
  F : Pod ι
  r : Pitch F
  [full : Mask.Full r.m]
  axes : HasAxes r.l.Radius
  s : r.Stock
  X : Safe F.C.mood
  board : Board ι
  fits : board.Fits k S R H θ F.b.U F.b.t
  many : Tendsto board.N F.b.U atTop
  window : Fin p ≃ Fin board.P
  τ : ι → Circle
  α : UnitAddTorus (Fin n) → Circle
  turn : Continuous α
  f : UnitAddTorus (Fin n) → Circle → s.P X
  cont : Continuous (Function.uncurry f)
  A : UnitAddTorus (Fin n) → s.P (board.Belt F ◇ X)
  expression (z) : Built s X board (fun i => α z * τ i) (f z) (A z)
  v : r.Stock
  u : r.Stock
  join : Couple s v u
  Y : Safe F.C.mood
  scalar : UnitAddTorus (Fin n) → v.P Y
  varies : Continuous scalar
  split : v.P Y

namespace Sampling

attribute [local instance] full

variable (a : SeedEstimates.Disk ℓ σ g d q J t I y w.L w.C ε b)
  (v : Sampling w k (ℓ.S true) (signal k b.n) p n)
  (put : (fest I M).hall d b.n → v.s.P v.X) (hw : WMap put)
  {C : ℝ} (hb : Supply.Bills put C)

/-- Choose the strip centre but leave every sampled value fixed. -/
def chart : ProductDisks.Chart w k p n where
  ready := v.ready
  H := v.H
  θ := v.θ
  β := v.β
  S := ℓ.S true
  R := signal k b.n
  large := v.large
  positive := v.positive
  narrow := v.narrow
  exponent := v.exponent
  power := v.power
  signal := signal_pos (lt_of_lt_of_le (by norm_num) c.large) _
  ι := v.ι
  F := v.F
  c := v.r
  axes := v.axes
  s := v.s
  X := v.X
  G := put ∘ a.f
  D := (disk_input a put hw hb).choose
  disk := (disk_input a put hw hb).choose_spec
  w := v.board
  fits := v.fits
  many := v.many
  window := v.window
  τ := v.τ
  α := v.α
  turn := v.turn
  f := v.f
  cont := v.cont
  A := v.A
  expression := v.expression
  target := put ((fest I M).target d J b (y 0))
  v := v.v
  u := v.u
  join := v.join
  Y := v.Y
  scalar := v.scalar
  varies := v.varies
  split := v.split

variable {u : Roots n m} {j : Fin m}

/-- Every motion can use its own private root, even when its
coordinates are shared by the scalar calculation. -/
def install (hm : ∀ x : UnitAddTorus (Fin n) × Circle,
    v.f x.1 x.2 = put (Aface ℓ σ g d q J t I b.n (angles u j x))) :
    Install (v.chart a put hw hb) a u j :=
  ⟨rfl, rfl, put, hb.iso, fun _ => rfl, rfl, hm⟩

end Sampling
end
end SectionConjecture.LogBound.BoundaryCosts
