import SectionConjecture.LogBound.TorusSelection.ScheduledSource
import SectionConjecture.LogBound.TraceCharts.OrderedSeat
import SectionConjecture.LogBound.TraceCharts.JointSeat

/-!
# Prices on the actual ordered seat

Trmark 189–220 and trchoice 348–425. The scalar stops, occupied
moving wires and the single test of the menu need not be nonempty
simultaneously. Record each comparison separately. At any two used
wires this gives the common schedule comparison on their actual data.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors Polynomial LegendreBlock
open VolumeComparison Puiseux MovingGates
open scoped TensorProduct

variable {k : Type} [Field k] [CharZero k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} {C : D.OnCover s z σ}

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport

open SeedEstimates SeedEstimates.ArchSlice SeedEstimates.RootedSweep
open Matrix
open HodgeBounds.PuiseuxBounds (Room)
open Schanuel Presentation CAT Circuit Seating Arena SeedCompilation
open SeedEstimates.HodgeState ArchSlice.Wire.Letters
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Transport.PeriodCalibration SeedEstimates.CircleSeed.GeometricTree.Ordinary
open scoped Grid Alphabet

local instance scheduledSeatDigit : Digit := ⟨2, Nat.prime_two⟩

namespace SeedLines

variable [IsAlgClosed k]

variable {S : Type} {J I H : S → Type} {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {C : (Centre.Paths.jointPaths D).OnCover s z σ} (a : SeedLines C)
  (F : ∀ t, SeedFrames (a.line t).cage.W)
  [Fintype S] (levels : S → ℕ)
  (e₀ : ℕ+) (he₀ : ∀ i, Nat.card (GL (F i).I (ZMod (2 ^ levels i))) ∣ e₀.val)

variable [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]

open TorusLevels.PreparedPlan.DirectCommon
open TorusLevels ProductDisks PassiveWindows
local instance scheduledSeatArena : Arena.Facts := Arena.Facts.holds

variable [Tangent.Current] (u : AtOrder.joint a F levels e₀ he₀ →+* qbar)
    (Fp : FramePages) {hr dr : ℕ} {bb : Scales.Band} {δ₀ Bc₀ L₀ : ℝ}
    {hδ₀ : 0 < δ₀} {hB₀ : 0 ≤ Bc₀}
    (res : Fp.formats.Reservation hr dr bb hδ₀ hB₀ L₀)
    (tag : Fp.Z) {n det₀ : ℕ} (large : ∀ b, Fp.N tag b ≤ n ∧ Fp.bound tag b ≤ det₀)
    (hmax : ℕ)

variable {K₀ : OccurrenceFormat} {w : ℕ}
    {x : K₀.Entry ((w ^ 2 : ℕ) : ℝ) res.J
      (Book.accuracy (PassiveWindows.allowance (δ₀ / 100) Bc₀ / 4 / 2) (5 * Request.count hr dr))}
    (reg : OccurrenceTicket F levels x)


open TorusSelection.Coverage
namespace OrderedSeat

variable {a F levels e₀ he₀ u Fp res tag large hmax reg}
    (s : a.OrderedSeat F levels e₀ he₀ u Fp res tag large hmax reg)

local notation "page₀" => s.assigned.issue
local notation "table₀" => s.assigned.issue.table

set_option maxHeartbeats 400000 in
/-- Select the starting vertex of each actual excursion at the
original precision. Both ends of the room comparison are those
of the issued table. -/
def MarkedBy (shift : a.TicketShift F levels e₀ he₀) : Prop :=
  ∀ b g h, (s.source.bin b g h).Selected shift ∧
    ((table₀).point b g h).n = levels (s.source.line b) ∧
    g.r.len ≤ ((table₀).point b g h).n

set_option genInjectivity false in
set_option genSizeOfSpec false in
set_option maxHeartbeats 400000 in
/-- Each occupied wire keeps its own entry floor, separately from the
precision of its visible band. The scalar mesh and its row actions are
fixed on this same seat. The terminal and the fee use one menu index. -/
structure Booking (S₀ : ScheduleTemplates) (j letters : ℕ) where
  scalar : S₀.Sources (page₀).scalar
  floor : ∀ b (g : Bin (page₀).R b), Occupied (page₀).plan b g → ℕ
  moving : ∀ b g h, ∃ i, ((table₀).written b g h).r.n ≤ S₀.length i ∧
    ((table₀).written b g h).C ≤ S₀.jets i ∧ floor b g h ≤ S₀.level i
  test : S₀.Test j
  fits : letters ≤ S₀.letters j test
  terminal : ℝ
  cost : terminal ≤ S₀.terminal j test

variable {s} {S₀ : ScheduleTemplates} {j letters : ℕ}
omit [Tangent.Current] in

set_option maxHeartbeats 400000 in
/-- Apply the booked comparison to a physical row. The fee predicate
is supplied at the actual use, so it may inspect the gates of the
measured cloud. Its index, the terminal bound and the letters already
belong to the same booking. -/
theorem Booking.realizes (q : s.Booking S₀ j letters)
    (paid : MarkedWindows.ReceiverFees → Prop) (hp : paid (S₀.fees j q.test))
    (z : (page₀).scalar.B × Fin (page₀).scalar.N)
    (b : (page₀).B) (g : Bin (page₀).R b) (h : Occupied (page₀).plan b g) :
    S₀.Realizes j
      (fun t => t.Used (q.scalar.source z).route
        (band (page₀).scalar.ι (page₀).scalar.p z) (page₀).scalar.temp
        (q.scalar.source z).frame (q.scalar.source z).weight)
      ((table₀).written b g h).r.n ((table₀).written b g h).C
      (q.floor b g h) letters q.terminal paid :=
  ⟨⟨(q.scalar.source z).booked, (q.scalar.source z).used⟩, q.moving b g h,
    q.test, q.fits, q.cost, hp⟩

end OrderedSeat
end SeedLines
end SectionConjecture.LogBound.TraceCharts
end
