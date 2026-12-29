import SectionConjecture.LogBound.TraceCharts.OpeningReceipt
import SectionConjecture.LogBound.TorusLevels.SeatedEntries

/-!
# The ordered ticket and the seat of an ordinary occurrence

Trmark 189–220 and trchoice 348–425. The seat, the registration
and the ordered sheet are over the very same table. This retains
the level and the map of its blocks to the joint ledger.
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

local instance receiptSeatDigit : Digit := ⟨2, Nat.prime_two⟩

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
local instance receiptSeatArena : Arena.Facts := Arena.Facts.holds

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

set_option genInjectivity false in
set_option genSizeOfSpec false in
set_option maxHeartbeats 400000 in
/-- Both copies of the ticket use the named ledger on the given sheet. -/
structure OrderedSeat where
  assigned : SeedEstimates.M5.SeatRecord (F₀ := K₀) (w := w) Fp res tag large hmax x
  source : a.IssuedTable F levels e₀ he₀ u assigned.issue.table
  same : PLift (HEq reg.table assigned.issue.table)
  line : PLift (HEq reg.line source.line)

variable {a F levels e₀ he₀ u Fp res tag large hmax reg}

omit [Tangent.Current] in
set_option maxHeartbeats 400000 in
/-- Recover the hole bound of this format, without replacing it by
the uniform maximum over all formats. -/
theorem OrderedSeat.holes_le (c : a.OrderedSeat F levels e₀ he₀ u Fp res tag large hmax reg)
    {n₀ : ℕ} (h : ∀ b, (Fp.frames tag b).C.holes.card ≤ n₀) :
    ∀ b g occ, (c.assigned.issue.table.written b g occ).S.C.holes.card ≤ n₀ := by
  let Bound := fun z : SeatFormat res.J
    (Book.accuracy (PassiveWindows.allowance (δ₀ / 100) Bc₀ / 4 / 2) (5 * Request.count hr dr)) =>
    ∀ b, (z.cover b).C.holes.card ≤ n₀
  have hh := (congrArg Bound c.assigned.seated).mpr h
  exact fun b g occ => (c.source.bin b g occ).holes.le.trans (hh b)

end SeedLines
end SectionConjecture.LogBound.TraceCharts
end
