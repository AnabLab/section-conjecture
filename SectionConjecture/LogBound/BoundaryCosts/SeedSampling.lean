import SectionConjecture.LogBound.BoundaryCosts.GroupedCharts
import SectionConjecture.LogBound.BoundaryCosts.PriceSampling

/-!
# The marked chart from the seed preparations and arithmetic mesh

Proof-NativePanel §4 and addendum Proposition 15. Install the two
preparations in their own stocks of the same thermal sample. The
rotation of the board and the marking's private root translations
are allowed to depend on the original phase. The scalar register
uses its own private root with the auxiliary angle held fixed.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.BoundaryCosts.Physical

noncomputable section

open Filter Topology MeasureTheory OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost
open Construction JointPlan Flags Flags.PhaseTests
open VolumeComparison HodgeBounds.DiagramBounds
open ProductDisks PriceBounds Schanuel.ThermalPrice

local instance : InterpolationSystem := recovery.sky

open HodgeBounds
open scoped Alphabet
attribute [local instance] mask_full

variable [Digit] [OriginalSpaceLaws] {k e ε : ℝ} {w : Regime}
  {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
  (a : ThermalSamples.Sample k U τ T) [a.c.fuel.Policy]
  [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
  {I : a.c.fuel.SynchronizedShift a.c.fuel.A} {M : ℕ → Reg ℕ}
  (s : Seeds I M w ε) {n : ℕ}

/-- The angle and continuity data on one marking. Its shift, root
coordinates and windings are those used to sample the actual gates. -/
structure Phases (n : ℕ) where
  τ : ℕ → Circle
  α : UnitAddTorus (Fin n) → Circle
  turn : Continuous α
  m : ℕ
  u : Roots n m
  j : Fin m
  shift : Continuous fun θ => u.shift θ j
  m' : ℕ
  u' : Roots n m'
  j' : Fin m'
  θ : Circle

/-- The moving and scalar terms used in the estimate are continuous
as functions of the phase at every replica. -/
theorem continuous_face {c : GateScale k} [c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws c.fuel.C)]
    {I : c.fuel.SynchronizedShift c.fuel.A}
    {Y : Type} [PeriodBounds.Alphabet Y] [AddCommGroup Y] {P : SeedTable}
    {K : Type} [Field K] {ℓ : PrescribedBranch K} {σ : K →+* ℂ}
    {g : ∀ n, (counter k M n).GateEvaluation P (Fleet Bool K)}
    {d : SeedPreparation P Y} {q : Probe Y} {J t : ℝ}
    (h : ScaledContinuity c ℓ σ g d q J t) (m : ℕ) :
    Continuous fun x => put c (Aface ℓ σ g d q J t I m x) :=
  (wmap (c := c) (X := (fest I M).table m (Y × d.W) d.pile)).continuous.comp
    ((AuxiliaryCompletion.isometry_put c.fuel.Bin).continuous.comp (h.continuous m))

/-- Use the rounded counts and a full expression on that exact belt.
The inputs are the two angular families already placed in their stocks. -/
def sampleBoard (v : WindowCalendar w k e) (r : ℕ)
    {S : ℝ} (power : S = k ^ e) {m : ℕ} (hb : m = r + 3) (φ : Phases n)
    {X Y : Safe a.c.pod.C.mood}
    (f : UnitAddTorus (Fin n) → Circle → (stock a.c).P X)
    (hf : Continuous (Function.uncurry f))
    (scalar : UnitAddTorus (Fin n) → (stock a.c).P Y) (hs : Continuous scalar)
    (split : (stock a.c).P Y) :
    Sampling w k S (signal k m) (a.priceBoard v r).board.P n := by
  let ρ (x) (i) := φ.α x * φ.τ i
  have built (x) := exists_array (s := stock a.c) (X := X) (ρ := ρ x)
    (board := (a.priceBoard v r).board) (cheap a v r)
    (show Continuous (f x) from hf.comp ((continuous_const (y := x)).prodMk continuous_id))
  exact {
    ready := v.ready
    H := w.lo
    θ := w.hi
    β := e
    large := le_rfl
    positive := w.thresholds.choose_spec.choose_spec.2.1
    narrow := le_rfl
    exponent := v.exponent
    power := power
    ι := ℕ
    F := a.c.pod
    r := pitch a.c
    full := inferInstanceAs (Mask.Full a.c.fuel.Bin)
    axes := axes a.c
    s := stock a.c
    X := X
    board := (a.priceBoard v r).board
    fits := by rw [power, hb]; exact a.fits v r
    many := (a.priceBoard v r).many
    window := Equiv.refl _
    τ := φ.τ
    α := φ.α
    turn := φ.turn
    f := f
    cont := hf
    A := fun x => (built x).choose
    expression := fun x => (built x).choose_spec
    v := stock a.c
    u := total a.c
    join := couple a.c
    Y := Y
    scalar := scalar
    varies := hs
    split := split
  }

set_option maxHeartbeats 400000 in
/-- The physical board at this replica. Both the number of windows
and the number of modes per window come from the price calendar. -/
def realize (v : WindowCalendar w k e) (r : ℕ)
    (b : (fest I M).Cast) (hb : b.n = r + 3) (φ : Phases n)
    (power : s.ℓ.S true = k ^ e)
    (move : ScaledContinuity a.c s.ℓ s.σ s.g s.d s.q s.J s.t)
    (fixed : ScaledContinuity a.c s.ℓ' s.σ' s.g' s.d' s.q' s.J' s.t')
    (priv : ∀ x x' : Torus, x false = x' false →
      ∀ z, act s.ℓ' s.σ' s.g' I x b.n z = act s.ℓ' s.σ' s.g' I x' b.n z) :
    s.Realized b (a.priceBoard v r).board.P n := by
  let X := (fest I M).table b.n (s.Y × s.d.W) s.d.pile
  let Y := (fest I s.M').table b.n (s.Y' × s.d'.W) s.d'.pile
  let f := fun (x : UnitAddTorus (Fin n)) (θ : Circle) =>
    put a.c (X := X) (Aface s.ℓ s.σ s.g s.d s.q s.J s.t I b.n (angles φ.u φ.j (x, θ)))
  have hf : Continuous (Function.uncurry f) :=
    (continuous_face (I := I) move b.n).comp (continuous_angles φ.u φ.j φ.shift)
  let g := fun x => put a.c (X := Y) (Aface s.ℓ' s.σ' s.g' s.d' s.q' s.J' s.t' I b.n
    (angles φ.u' φ.j' (x, φ.θ)))
  have hg : Continuous g :=
    (continuous_face (I := I) fixed b.n).comp (continuous_fixed φ.u' φ.j' φ.θ)
  let z := sampleBoard a v r power hb φ (X := X) (Y := Y) f hf g hg
    (put a.c (X := Y) ((fest I s.M').target s.d' s.J' b s.y'))
  exact ⟨z, put a.c (X := X), wmap (c := a.c) (X := X), 0, bills (c := a.c) (X := X),
    φ.m, φ.u, φ.j, fun _ => rfl, put a.c (X := Y), 0, bills (c := a.c) (X := Y),
    φ.m', φ.u', φ.j', φ.θ, rfl, fun _ => rfl, priv⟩

end
end SectionConjecture.LogBound.BoundaryCosts.Physical
