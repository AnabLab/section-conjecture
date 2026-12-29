import SectionConjecture.LogBound.SeedEstimates.SeatedIssue

/-!
# What the scalar reading keeps from issuance

Trchoice 348–425 and trcal 82–94. The scalar estimates apply to the
program of the booked tag, including its budget and its grid. The
invoice inequalities of the day alone do not identify this data.
-/

set_option autoImplicit false

noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates
open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice DigitWindows LimitStates
open Construction BoundaryCosts Schanuel.ThermalPrice HodgeState Transport.PeriodCalibration
open CircleSeed OrdinaryTree LeafSeat MarkedWires Grid Groups JointPlan.DiskCentre
open Nonstandard Matrix MarkedCharts MovingGates MumfordTate.Spec ArchSlice Wire.Letters
open RootedSweep PassiveWindows ProductDisks TourFormats
open scoped Grid Alphabet UpperHalfPlane
open Arith

/-- Data used to recover the wire cost and to transport the scalar
grid of a reservation through a choice of presentation. -/
structure ScalarSeat (J ε : ℝ) where
  B : Type
  [labels : Fintype B]
  ι : B → Type
  [finite : ∀ j, Finite (ι j)]
  N : ℕ
  temp : Therm
  A : ℝ
  budget : Budget ι N temp.width J A ε

variable {k η J ε : ℝ}

/-- This projection is independent of the measured embedding. -/
def Program.scalarSeat (x : Program k η J ε) : ScalarSeat J ε where
  B := x.B
  ι := x.ι
  N := x.N
  temp := x.temp
  A := x.A
  budget := x.budget

variable {v : TourFormats} {h d : ℕ} {b : Scales.Band} {δ Bc L : ℝ}
    {hδ : 0 < δ} {hB : 0 ≤ Bc} {s : ScalarFormats}
    {R : v.Reservation h d b hδ hB L} (inv : TourFormats.ScalarBills R s)

local notation "acc₁" => Book.accuracy (PassiveWindows.allowance (δ / 100) Bc / 4 / 2)
  (5 * Request.count h d)

/-- Use exactly the prescribed scalar invoice of the request. -/
def TourFormats.ScalarBills.scalarSeat (z : s.Z) : ScalarSeat R.J (acc₁) where
  B := s.B z
  ι := s.ι z
  N := R.count
  temp := s.temp z
  A := wireAmplitude (s.ι z) R.count R.J (s.temp z)
  budget := inv.bill z

/-- The scalar price and the pool set at issue. The grid is applied at
this tag and the packet chart is tested at the actual scalar depth and
exponent. The two prescribed depths may coincide. -/
def TourFormats.ScalarBills.Registered (z : s.Z) (x : Program k η R.J (acc₁))
    (height C power limit : ℝ) (jets depth : ℕ) : Prop :=
  η = height ∧ x.scalarSeat = inv.scalarSeat z ∧
  Nat.card x.m.src.J = Nat.card (s.page z).J ∧
  x.P.tax ≤ 10 * (jets + 1) ∧ x.d ≤ depth ∧
  (∀ σ : qbar →+* ℂ, x.P.w.s (Emb.ofCompleted none σ) ≤ limit) ∧
  x.ℓ.d = x.P.e ∧ ↑x.o.2.1 ⊆ Set.range x.φ ∧
  k ^ power ≤ x.ℓ.S true ∧ x.ℓ.S true ≤ x.ℓ.S false ∧ x.ℓ.S false ≤ C * k

/-- The axes and passive slots used by the reading plan. This is fixed
before the mark count is transported to the selected key. -/
def ArchSlice.DayRoute.AtDepths {F : ArchSlice.OccurrenceFormat} {A : Type}
    {x : A → F.Entry k J ε} (r : DayRoute F x)
    (height C power : ℝ) (order : ℕ+) (ordinary : ℕ) : Prop :=
  F.η = height ∧
  (∀ l, order = (x l).data.moving.ℓ.d) ∧
  (∀ l t b, let e := x l
    r.S (e.chart.wire t ((e.data.moving.r t).axis b)) = if b then k ^ power else C * k) ∧
  ∀ l t (b : (x l).data.moving.Passive t),
    (r.slot ((x l).chart.wire t b.val)).val < ordinary

end SectionConjecture.LogBound.SeedEstimates
end
