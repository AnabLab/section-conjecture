import SectionConjecture.LogBound.TraceCharts.OpeningReceipt
import SectionConjecture.LogBound.TraceCharts.TicketShift
import SectionConjecture.LogBound.SeedEstimates.SeatReturn

/-!
# The original sheet in the graph of a selected seat

Trmark 194–212 and 370–395. Both the graph and the recentering
read the opening of the specified bin at the original joint point.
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
  {T : Type} [CommRing T] {p : B.ring[X] →+* T} {q : T →+* B.ring}
  {P : PuncturedLineData B.ring} {Q : PuncturedLineData T}

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport


open SeedEstimates SeedEstimates.ArchSlice SeedEstimates.RootedSweep
open Matrix
open HodgeBounds.PuiseuxBounds (Room)
open Schanuel Presentation CAT Circuit Seating Arena SeedCompilation
open SeedEstimates.HodgeState ArchSlice.Wire.Letters
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Transport.PeriodCalibration SeedEstimates.CircleSeed.GeometricTree.Ordinary
open scoped Grid Alphabet

local instance jointSeatDigit : Digit := ⟨2, Nat.prime_two⟩

namespace SeedLines

variable [IsAlgClosed k]

variable {S : Type} {J I H : S → Type} {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {C : (Centre.Paths.jointPaths D).OnCover s z σ} (a : SeedLines C)
  (F : ∀ t, SeedFrames (a.line t).cage.W)
  [Fintype S] (levels : S → ℕ)
  (e₀ : ℕ+) (he₀ : ∀ i, Nat.card (GL (F i).I (ZMod (2 ^ levels i))) ∣ e₀.val)

variable [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]




variable (u : AtOrder.joint a F levels e₀ he₀ →+* qbar)

variable [Tangent.Current] {B₀ : Type} [Fintype B₀] {ι₀ : B₀ → Type}
    [∀ b, DecidableEq (ι₀ b)] [∀ b, Fintype (ι₀ b)]
    {R : B₀ → ℕ → Type} {slots n₀ det : ℕ}
    {Fc : ∀ b, FrameCover (ι₀ b) n₀ det} {p₀ : Plan R slots}
    {ℓ : PrescribedBranch ℂ} {σ₀ : qbar →+* ℂ} (table : TicketTable Fc p₀ ℓ σ₀)


open Availability Tangent Groups
variable {a F levels e₀ he₀ u table}
    {i : S} {b : B₀} {g : Bin R b} {h : Occupied p₀ b g}
    (m : a.IssuedBin F levels e₀ he₀ u table i b g h)
    {H₀ : Hall} {d : SectionPorts H₀ (Fc b).O} {q₀ : EmbeddingReturn H₀} {σ : qbar →+* ℂ}
    {raw : Wire.Ticket (LetterTable.write (table.wire b g h) (table.point b g h).rows)}
    {B' G' : GL (ι₀ b) ℤ_[2]}

/-- At the zero vertex of an already normalized row there is no
further ticket step. The comparison is the original instruction
on the whole ledger, before reduction to the visible band. -/
def IssuedBin.Selected (shift : a.TicketShift F levels e₀ he₀) : Prop :=
  m.step = 1 ∧ m.change (m.pr 0) = shift.raw u i (m.pr 0)

omit [Fintype B₀] in
set_option maxHeartbeats 400000 in
/-- Recover the seed factor of the normalized column on this sheet. -/
theorem IssuedBin.selected_projection {shift : a.TicketShift F levels e₀ he₀}
    (hs : m.Selected shift) {x₀ : H₀.Mark}
    (o : d.OpeningOn (F := Fc b) (table.point b g h) x₀ σ m.room m.δ m.overRoom raw
      (table.ticket b g h) B' G') :
    HEq (ArithmeticSystem.toDigitRing (table.point b g h).n G') (shift.raw u i (m.pr 0)) := by
  exact (m.projected o).trans (heq_of_eq (by rw [hs.1, one_mul, hs.2]))

set_option maxHeartbeats 400000 in
/-- Supply the graph with the very same opening used in
`selected_projection`. The measured change is the turn at zero
on the actual expansion return. -/
def IssuedBin.seat
    (o : d.OpeningOn (F := Fc b) (table.point b g h) q₀.x σ m.room m.δ m.overRoom raw
      (table.ticket b g h) B' G')
    (shot : EmbeddingReturn H₀ → PointComparison (ι₀ b)) (z : EmbeddingReturn H₀)
    (P : ℤ → GL (ι₀ b) ℤ_[2])
    (tr : SeedEstimates.CircleSeed.GeometricTree.Motion.liftTurn ((Fc b).A.tr (d.route q₀)) = (shot q₀).move 0)
    (showing : SeedEstimates.CircleSeed.GeometricTree.Motion.Shows shot 1 z q₀ P) :
    SectionPorts.SeatReturn (F := Fc b) d q₀ σ (table.point b g h)
      (table.ticket b g h) shot (P 0) B' G' :=
  ⟨m.room, m.δ, m.overRoom, raw, o, z, P, tr, showing, rfl⟩

end SeedLines
end SectionConjecture.LogBound.TraceCharts
