import SectionConjecture.LogBound.SeedEstimates.PreparedIssue
import SectionConjecture.LogBound.SeedEstimates.SeatFormat

/-!
# The issue of an ordinary occurrence at its reserved seat

Trchoice 6–28 and 348–425. The format of a seat is reserved first: its blocks, columns,
count, flag and determinant bounds, frame cover and moving budget (`FramePages.seatFormat`).
The occurrence is issued after that, on a page prepared at this format, and the sample comes
last. An issue is *seated* at the tag `z` if its price record is the reserved format of `z`,
including the cover and the budget, so that the price and grid tests of the reserved format
apply to the issue along one equality of records.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.M5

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

local instance seatedIssueInterpolationSystem : InterpolationSystem := recovery.sky
local instance seatedIssueOriginalSpaceLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance seatedIssueArenaFacts : Arena.Facts := Arena.Facts.holds

variable [Tangent.Current] {F₀ : ArchSlice.OccurrenceFormat} {w : ℕ}

/-- **The issue of one ordinary occurrence before its band is read** (trchoice 348–425,
trmark 189–220): the data of `PreparedIssue` that are fixed at issue, that is everything
except the identification of the band of the occurrence with the region wire and the scalar
chart. The page is prepared from the recipe and the central seats, with the plan, budget,
probe, pattern and finite ticket table; the moving program of the occurrence is that page
and its chart goes through the table. -/
structure IssueAtSeat {J ε : ℝ} (x : F₀.Entry ((w ^ 2 : ℕ) : ℝ) J ε) where
  /-- The index type of the leaves of the page. -/
  Λ : Type
  /-- The block of each leaf. -/
  n : Λ → FI
  recipe : SourceRecipe Λ
  band : CentralBand
  grade : ℕ
  D : FI
  B : Type
  [fin : Fintype B]
  I : B → FI
  R : B → ℕ → Type
  seats : ∀ l, LeafSeat I R (fun _ : ℕ => band.preimage w) (n l)
  pick : ∀ j, R j (band.preimage w).len
  picked : ∀ l, (seats l).grade grade = pick (seats l).block
  U : Type
  home : U → ∀ j (K : Region), R j K.len → ℂ → ℝ → Smooth (cols I j)
  central : U → ∀ j (K : Region), R j K.len → ℂ → ℝ → Smooth (cols I j)
  request : U
  m : ℕ
  plan : Plan R m
  budget : Budget (cols I) m GridInputs.cap.width J
    (wireAmplitude (cols I) m J GridInputs.cap) ε
  probe : Probe (Band.regionWire (band.band w) D).X
  t : ℝ
  pattern : Pattern (recipe.stdWire (band.preimage w)
      (fun l => pageWire (n l) (band.preimage w))).X
    (Band.regionWire (band.preimage w) D).X
  ℓ : PrescribedBranch ℂ
  σ : qbar →+* ℂ
  N : ℕ
  det : ℕ
  cover : ∀ j, FrameCover (cols I j) N det
  table : TicketTable cover plan ℓ σ
  η' : ℝ
  scalar : Program ((w ^ 2 : ℕ) : ℝ) η' J ε
  [scalarFin : ∀ j, Fintype (scalar.ι j)]
  [scalarDec : ∀ j, DecidableEq (scalar.ι j)]
  data : x.data = entryPrograms (table.prepared budget band w D
    (recipe.page (band.preimage w) (fun l => LeafSeat.page (seats l) grade))
    pattern probe t) scalar
  chart : (table.prepared budget band w D
    (recipe.page (band.preimage w) (fun l => LeafSeat.page (seats l) grade))
    pattern probe t).Chart F₀.Y
  chart_eq : HEq x.chart chart
  onChart : table.OnChart rfl chart

attribute [instance] IssueAtSeat.fin IssueAtSeat.scalarFin IssueAtSeat.scalarDec

/-- The issue with its band read: the band of the occurrence is identified with the region
wire of the central band by `eM`, and its scalar band with the scalar chart by `eA`. -/
def IssueAtSeat.prepared {J ε : ℝ} {x : F₀.Entry ((w ^ 2 : ℕ) : ℝ) J ε} (s : IssueAtSeat x)
    {X X' : Type} [AddCommGroup X] [AddCommGroup X']
    (eM : X ≃+ (Band.regionWire (s.band.band w) s.D).X) (eA : X' ≃+ s.scalar.Y) :
    PreparedIssue x X X' where
  Λ := s.Λ
  n := s.n
  recipe := s.recipe
  band := s.band
  grade := s.grade
  D := s.D
  B := s.B
  I := s.I
  R := s.R
  seats := s.seats
  pick := s.pick
  picked := s.picked
  U := s.U
  home := s.home
  central := s.central
  request := s.request
  m := s.m
  plan := s.plan
  budget := s.budget
  probe := s.probe
  t := s.t
  pattern := s.pattern
  ℓ := s.ℓ
  σ := s.σ
  N := s.N
  det := s.det
  cover := s.cover
  table := s.table
  η' := s.η'
  scalar := s.scalar
  data := s.data
  chart := s.chart
  chart_eq := s.chart_eq
  onChart := s.onChart
  eM := eM
  eA := eA

variable (P : FramePages) {h d : ℕ} {b : Scales.Band} {δ Bc L : ℝ} {hδ : 0 < δ} {hB : 0 ≤ Bc}
  (res : P.formats.Reservation h d b hδ hB L)

local notation "acc" => Book.accuracy (PassiveWindows.allowance (δ / 100) Bc / 4 / 2)
  (5 * Request.count h d)

/-- **The issue at its reserved seat** (trchoice 6–28 and 348–425): the price record of the
issue, its blocks, columns, count, bounds, frame cover and moving budget, is the format
reserved for the tag `z` before the sample. -/
def PreparedIssue.Seated {x : F₀.Entry ((w ^ 2 : ℕ) : ℝ) res.J acc} {X X' : Type}
    [AddCommGroup X] [AddCommGroup X'] (iss : PreparedIssue x X X') (z : P.Z) {N det : ℕ}
    (large : ∀ j, P.N z j ≤ N ∧ P.bound z j ≤ det) : Prop :=
  (⟨iss.B, iss.I, iss.m, iss.N, iss.det, iss.cover, iss.budget⟩ : SeatFormat res.J acc) =
    P.seatFormat res z large

/-- **The issue at its reserved seat, before its band is read**: as `PreparedIssue.Seated`,
the price record of the issue is the format reserved for the tag `z` before the sample. -/
def IssueAtSeat.Seated {x : F₀.Entry ((w ^ 2 : ℕ) : ℝ) res.J acc} (s : IssueAtSeat x) (z : P.Z)
    {N det : ℕ} (large : ∀ j, P.N z j ≤ N ∧ P.bound z j ≤ det) : Prop :=
  (⟨s.B, s.I, s.m, s.N, s.det, s.cover, s.budget⟩ : SeatFormat res.J acc) =
    P.seatFormat res z large

omit [Tangent.Current] in
/-- Reading the band does not change the price record. -/
theorem IssueAtSeat.prepared_seated {x : F₀.Entry ((w ^ 2 : ℕ) : ℝ) res.J acc}
    (s : IssueAtSeat x) {X X' : Type} [AddCommGroup X] [AddCommGroup X']
    (eM : X ≃+ (Band.regionWire (s.band.band w) s.D).X) (eA : X' ≃+ s.scalar.Y) (z : P.Z)
    {N det : ℕ} (large : ∀ j, P.N z j ≤ N ∧ P.bound z j ≤ det) :
    (s.prepared eM eA).Seated P res z large ↔ s.Seated P res z large :=
  Iff.rfl

/-- **The record of an ordinary seat at issue** (trchoice 6–28 and 348–425): the issue of the
occurrence `x` before its band is read, seated at the format reserved for the tag `z`, with the
bounds of the issued programs that only the seat can give. Its page has as many source blocks as
the reserved recipe of `z`, its scalar program is issued at the grid cap, and the written wires
of its ticket table have at most `hmax` holes and carry the first jets. The constants of the
pair (rank, exponent, disk constants, cost) are not part of the seat. -/
structure SeatRecord (z : P.Z) {N det : ℕ} (large : ∀ j, P.N z j ≤ N ∧ P.bound z j ≤ det)
    (hmax : ℕ) (x : F₀.Entry ((w ^ 2 : ℕ) : ℝ) res.J acc) where
  /-- The issue of the occurrence, before its band is read. -/
  issue : IssueAtSeat x
  /-- Its price record is the format reserved for `z`. -/
  seated : issue.Seated P res z large
  /-- The page has as many source blocks as the reserved recipe of `z`. -/
  blocks : Nat.card (issue.recipe.shape (fun l => LeafSeat.shape (issue.n l))).J =
    Nat.card ((P.formats.recipe z).shape (P.formats.shape z)).J
  /-- The scalar program is issued at the grid cap. -/
  temp : issue.scalar.temp = GridInputs.cap
  /-- The written wires of the issued table have at most `hmax` holes. -/
  holes : ∀ j l occ, (issue.table.written j l occ).S.C.holes.card ≤ hmax
  /-- The written wires of the issued table carry the first jets. -/
  deep : ∀ j l occ, Moving.firstJets ≤ (issue.table.written j l occ).C

end SectionConjecture.LogBound.SeedEstimates.M5
