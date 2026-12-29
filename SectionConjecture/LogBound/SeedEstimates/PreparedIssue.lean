import SectionConjecture.LogBound.SeedEstimates.PreparedPair
import SectionConjecture.LogBound.TorusLevels.IssuedDay

/-!
# The issue of one ordinary occurrence on a prepared page

Trchoice 348–425 and 407–421, trmark 189–220, 298–318 and 370–395, trsync 125–131.
At issue, an ordinary occurrence is written on a page prepared from the central seats:
the recipe and the seats with their grade, the plan, the budget, the probe, the
pattern and the finite ticket table, with the chart through that table. Its moving
program is the page prepared on the table (`TicketTable.prepared`) and its scalar
program is the issued one. The band of the occurrence is identified with the region
wire of the central band by a fixed chart change. All of this precedes the sample,
the day and the reading.

The premises of the paired reading (`prepared_pair`) are then sorted by the time at
which they are fixed: the bounds of the issued programs (`PairAdmission`), the
estimates of the sample (`PairSample`) and the measured inputs of the actual reading
(`PairMeasured`). `PreparedIssue.pair` gives the pair with the programs of the reading
and both chart maps.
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
open RootedSweep
open scoped Grid Alphabet UpperHalfPlane

local instance preparedIssueInterpolationSystem : InterpolationSystem := recovery.sky
local instance preparedIssueOriginalSpaceLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance preparedIssueArenaFacts : Arena.Facts := Arena.Facts.holds

/-- **The constants of one paired reading**: the exponent of the branch, the
amplitude, price and pairing constants, the depths, the disk constants and the
issue constants of the wires. They are fixed before the sample. -/
structure PairConstants where
  e : ℝ
  η : ℝ
  G : ℝ
  err : ℝ
  ρ : ℝ
  H : ℝ
  Hc : ℝ
  C : ℝ
  κ : ℝ
  ξ : ℝ
  δ : ℝ
  D₀ : ℝ
  H₀ : ℝ
  u₀ : ℝ
  t₀ : ℝ
  C₀ : ℝ
  L : ℕ
  M : ℕ
  rank : ℕ
  m₀ : ℕ
  n₀ : ℕ
  jets : ℕ
  h : ℕ
  c : ℕ

/-- The constants with the exponent `e`, the calibration `η`, the cost `G`, the size `M` and
the tolerance `ξ` replaced: the ones that the consumer of the pair fixes. -/
abbrev PairConstants.fix (K : PairConstants) (e η G : ℝ) (M : ℕ) (ξ : ℝ) : PairConstants :=
  { K with e := e, η := η, G := G, M := M, ξ := ξ }

variable [Tangent.Current] {F₀ : ArchSlice.OccurrenceFormat} {w : ℕ} {J ε : ℝ}

/-- **The issue of one ordinary occurrence** (trchoice 348–425, trmark 189–220,
298–318 and 370–395). The page is prepared from the recipe and the central seats at
the grade `grade`, with the plan, budget, probe, pattern and finite ticket table
fixed at issue. The moving program of the occurrence is that prepared page, its
scalar program is `scalar`, and its chart goes through the table. The band of the
occurrence is identified with the region wire of the central band by `eM`, and its
scalar band with the scalar chart by `eA`. -/
structure PreparedIssue (x : F₀.Entry ((w ^ 2 : ℕ) : ℝ) J ε) (X X' : Type)
    [AddCommGroup X] [AddCommGroup X'] where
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
  eM : X ≃+ (Band.regionWire (band.band w) D).X
  eA : X' ≃+ scalar.Y

attribute [instance] PreparedIssue.fin PreparedIssue.scalarFin PreparedIssue.scalarDec

namespace PreparedIssue

variable {x : F₀.Entry ((w ^ 2 : ℕ) : ℝ) J ε} {X X' : Type} [AddCommGroup X]
    [AddCommGroup X'] (iss : PreparedIssue x X X')

/-- The page of the issue, prepared from the recipe and the central seats. -/
abbrev page := iss.recipe.page (iss.band.preimage w)
  (fun l => LeafSeat.page (iss.seats l) iss.grade)

/-- The moving program of the issue: the page prepared on the ticket table. -/
abbrev moving : Moving (cols iss.I) ((w ^ 2 : ℕ) : ℝ) J ε :=
  iss.table.prepared iss.budget iss.band w iss.D iss.page iss.pattern iss.probe iss.t

/-- The page of the issue on a ticket table of its plan, as written by `Moving.ofPage`. -/
abbrev onTable {ℓ' : PrescribedBranch ℂ} {σ' : qbar →+* ℂ}
    (s : TicketTable iss.cover iss.plan ℓ' σ') :=
  Moving.ofPage iss.budget iss.band w iss.D iss.page iss.plan iss.pattern iss.probe iss.t
    s.rows

/-- **A reading of the prepared program** (trchoice 348–425): a branch and an
embedding with new depths and phases of every wire, read on the chart of the issue,
including at the two axes. -/
structure Read (ℓ' : PrescribedBranch ℂ) (σ' : qbar →+* ℂ) (S : F₀.Y → ℝ) where
  hd : ℓ'.d = iss.ℓ.d
  W : ∀ z, (iss.moving.r z).A → ℝ
  hW : ∀ z u, W z ((iss.moving.r z).axis u) = ℓ'.S u
  phase : ∀ z, (iss.moving.r z).A → Circle
  ψ : F₀.Y → Circle
  hS : ∀ z, S ∘ iss.chart.wire z = W z
  hψ : ∀ z u, phase z u = ψ (iss.chart.wire z u)

variable {iss} {ℓ' : PrescribedBranch ℂ} {σ' : qbar →+* ℂ} {S : F₀.Y → ℝ}

/-- The observed ticket table of a reading: the issued tickets on the coordinates of
the observation (`OnChart.observed`). -/
abbrev Read.observed (rd : iss.Read ℓ' σ' S) : TicketTable iss.cover iss.plan ℓ' σ' :=
  iss.onChart.observed ℓ' σ' rd.hd S rd.ψ rd.W rd.hW rd.hS

/-- The re-read moving program of a reading. -/
abbrev Read.moving (rd : iss.Read ℓ' σ' S) :=
  HRead.moving (Moving.reread iss.moving ℓ' σ' rd.hd rd.W rd.hW rd.phase)

/-- The re-read scalar program of a reading: the issued one at the new embedding
(`HRead.scalar`). -/
abbrev Read.scalar (_rd : iss.Read ℓ' σ' S) : Program ((w ^ 2 : ℕ) : ℝ) iss.η' J ε :=
  { iss.scalar with σ := σ' }

omit [Tangent.Current] in
/-- **The prepared page of the observed table is the re-read program**
(`TicketTable.prepared_at`). -/
theorem Read.prepared_eq (rd : iss.Read ℓ' σ' S) :
    rd.observed.prepared iss.budget iss.band w iss.D iss.page iss.pattern iss.probe iss.t =
      rd.moving :=
  iss.table.prepared_at iss.budget iss.band w iss.D iss.page iss.pattern iss.probe iss.t
    iss.onChart ℓ' σ' rd.hd S rd.ψ rd.W rd.hW rd.phase rd.hS rd.hψ

omit [Tangent.Current] in
/-- The blocks of the occurrence are those of the issue. -/
theorem blocks_eq (iss : PreparedIssue x X X') : x.data.B = iss.B := by
  rw [iss.data]
  rfl

omit [Tangent.Current] in
/-- The coordinate types of the occurrence are those of the issue. -/
theorem columns_heq (iss : PreparedIssue x X X') : HEq x.data.ι (cols iss.I) := by
  rw [iss.data]
  exact HEq.rfl

omit [Tangent.Current] in
/-- A reading of an occurrence whose programs are `entryPrograms mv sc` and whose chart is
`c` is a reading of `mv` on `c`, with the same programs. -/
private theorem read_of_eq {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {η' : ℝ} {mv : Moving ι ((w ^ 2 : ℕ) : ℝ) J ε} {sc : Program ((w ^ 2 : ℕ) : ℝ) η' J ε}
    (x : F₀.Entry ((w ^ 2 : ℕ) : ℝ) J ε) (c : mv.Chart F₀.Y)
    (h : x.data = entryPrograms mv sc) (hc : HEq x.chart c)
    {ℓ' : PrescribedBranch ℂ} {S : F₀.Y → ℝ} (ρ : ArchSlice.ReadAt x ℓ' S)
    (phases : ∀ z u, ρ.phase z u = ρ.ψ (x.chart.wire z u)) (σ' : qbar →+* ℂ) :
    ∃ (hd : ℓ'.d = mv.ℓ.d) (W : ∀ z, (mv.r z).A → ℝ)
      (hW : ∀ z u, W z ((mv.r z).axis u) = ℓ'.S u) (phase : ∀ z, (mv.r z).A → Circle)
      (_ : ∀ z, S ∘ c.wire z = W z) (_ : ∀ z u, phase z u = ρ.ψ (c.wire z u)),
      HEq W ρ.W ∧ HEq phase ρ.phase ∧
      ρ.programs σ' = entryPrograms (HRead.moving (Moving.reread mv ℓ' σ' hd W hW phase))
        ({ sc with σ := σ' } : Program ((w ^ 2 : ℕ) : ℝ) η' J ε) := by
  cases x with
  | mk data left right digits warm chart axes terminal reset =>
  subst h
  obtain rfl := eq_of_heq hc
  exact ⟨ρ.hd, ρ.W, ρ.hW, ρ.phase, ρ.hS, phases, HEq.rfl, HEq.rfl, rfl⟩

omit [Tangent.Current] in
/-- **Every reading of the occurrence is a reading of its issue** (trchoice 348–425).
A reading `ρ` of the occurrence, with its phases on the chart of the occurrence, has
the same depths, phases and chart phase as a reading `rd` of the prepared program, and
the same programs. -/
theorem exists_read (iss : PreparedIssue x X X') {ℓ' : PrescribedBranch ℂ} {S : F₀.Y → ℝ}
    (ρ : ArchSlice.ReadAt x ℓ' S) (phases : ∀ z u, ρ.phase z u = ρ.ψ (x.chart.wire z u))
    (σ' : qbar →+* ℂ) :
    ∃ rd : iss.Read ℓ' σ' S, rd.ψ = ρ.ψ ∧ HEq rd.W ρ.W ∧ HEq rd.phase ρ.phase ∧
      ρ.programs σ' = entryPrograms rd.moving rd.scalar := by
  obtain ⟨hd, W, hW, phase, hS, hψ, hW', hphase, hprog⟩ :=
    read_of_eq x iss.chart iss.data iss.chart_eq ρ phases σ'
  exact ⟨⟨hd, W, hW, phase, ρ.ψ, hS, hψ⟩, rfl, hW', hphase, hprog⟩

end PreparedIssue

open PreparedIssue

variable {x : F₀.Entry ((w ^ 2 : ℕ) : ℝ) J ε} {X X' : Type} [AddCommGroup X]
    [AddCommGroup X']

/-- **The issue-time bounds of the paired reading** (trchoice 348–425, trcal 114–189):
the regime bounds of the scale, the span, the rank, the width and sample bounds of the
issued programs, the disk constants, and the hole and jet bounds of the written
wires. -/
structure PairAdmission (iss : PreparedIssue x X X') (reg : Regime) (K : PairConstants) :
    Prop where
  pos : 0 < ε
  nonneg : 0 ≤ J
  exponent : K.e ≤ reg.βmax
  inner : ∀ β ≤ reg.βmax, ∀ s : ℂ, ‖s‖ ≤ Real.exp (-reg.C * ((w ^ 2 : ℕ) : ℝ)) →
    s ∈ specDom (((w ^ 2 : ℕ) : ℝ) ^ β)
  span : Lengths.span ((iss.m : ℝ) * iss.m) GridInputs.cap.width J (ε / 4) ≤ reg.L
  card : ∀ j, Fintype.card (cols iss.I j) ≤ K.rank
  bound : √(Nat.card (iss.onTable iss.table).m.src.J : ℝ) *
      (4 * Real.exp (-((w ^ 2 : ℕ) : ℝ) / 4)) ≤ ε / 32 * √(Real.log ((w ^ 2 : ℕ) : ℝ))
  lower : ((K.c + 3 : ℕ) : ℝ) ≤ K.C
  upper : K.C ≤ reg.C
  cost : K.κ ≤ K.ξ / 512 * ScaleCap.width
  movingWidth : GridInputs.cap.width ≤ ScaleCap.width
  scalarWidth : iss.scalar.temp.width ≤ ScaleCap.width
  holes : ∀ j l occ, (iss.table.written j l occ).S.C.holes.card ≤ K.h
  deep : ∀ j l occ, Moving.firstJets ≤ (iss.table.written j l occ).C

variable {Uf : Ultrafilter ℕ} {τ : ℕ → ℕ} {A : ∀ i, Thermal (VolumeComparison.tick (τ i))}

/-- **The estimates of the sample for the paired reading** (trcal 114–189, trmark
189–220): the price of the issued bill, the grades and pairing bounds and the grid
estimate on the frame cover, for the sample `a` and its grid `W`. -/
structure PairSample (iss : PreparedIssue x X X')
    (a : ThermalSamples.Sample ((w ^ 2 : ℕ) : ℝ) Uf τ A) [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    (W : GridW (retained a) GridInputs.cap) (K : PairConstants) : Prop where
  rate : 0 < K.ρ
  small : GridInputs.cap.width * (2 * wireBound (cols iss.I) iss.m J + GridInputs.cap.width) *
      (2 * √(wireBound (cols iss.I) iss.m J) * K.ρ) ≤
    (((iss.onTable iss.table).bill K.L K.H K.M).e / 2) ^ 2
  price : Paired.PricedEntry (cols iss.I) ((iss.onTable iss.table).bill K.L K.H K.M) K.η K.G
    (wireAmplitude (cols iss.I) iss.m J GridInputs.cap)
    (J + GridInputs.cap.width) K.err K.D₀ K.H₀ K.u₀ K.t₀ K.C₀ K.m₀ K.n₀ K.jets K.h
    (Wire.formatRows (cols iss.I) iss.det) a.c.fuel
  grades : AllGrades (cols iss.I) W iss.N iss.budget.η
  pair : ∀ c : TensorBand, Fintype.card c.n ≤ K.rank →
    ∀ P : Pairing c.n, P.L < iss.N → PairingBounds c P W K.H (K.err * K.η) K.h
  large : K.H ≤ K.Hc
  grid : OnGrid (cols iss.I) iss.m W J ((iss.onTable iss.table).bill K.L K.H K.M).e K.ρ
    (Located (ι := cols iss.I) (fun j : Σ c, (iss.cover c).Tag => (iss.cover j.1).G.chart)
      (fun j : Σ c, (iss.cover c).Tag => (iss.cover j.1).V j.2) K.Hc ((w ^ 2 : ℕ) : ℝ))

/-- **The measured inputs of one paired reading** (trchoice 407–421, trmark 298–318 and
370–395, trsync 125–131). For the reading `rd` with its observed table: the disk `y`
admitted at the prescribed pattern and at the nominated point `pt` through the fixed
chart change `eM`; the fits of the home flags; the readiness of the page on the
observed table; the registered rows of the measured changes `d₀`, `d` and flags
`paid`, with the same measured `d₀` in the recentred central flags; the branch
exponent; the issue data of the observed wires; and the calibrated scalar reading with
its cusp paths. -/
structure PairMeasured (iss : PreparedIssue x X X')
    (a : ThermalSamples.Sample ((w ^ 2 : ℕ) : ℝ) Uf τ A) [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    (shift : a.c.fuel.SynchronizedShift a.c.fuel.A)
    (W : GridW (retained a) GridInputs.cap) (K : PairConstants)
    {ℓ' : PrescribedBranch ℂ} {σ' : qbar →+* ℂ} {S : F₀.Y → ℝ} (rd : iss.Read ℓ' σ' S)
    (pt : a.c.fuel.A X) where
  y : ℂ → a.c.fuel.A (Band.regionWire (iss.band.band w) iss.D).X
  admits : AdmitsUsing iss.recipe (fun l => LeafSeat.page (iss.seats l) iss.grade) iss.band w
    iss.D W iss.central ℓ' K.C ε K.κ (run iss.eM.toEquiv pt) iss.pattern y
  fits : ∀ ν j θ,
    let z := iss.home ν j (iss.band.preimage w) (iss.pick j) (swirl (ℓ'.S true) θ)
      (rootAngle ℓ' θ)
    z.Regular ∧ z.B.L < iss.N
  ready : Ready ((w ^ 2 : ℕ) : ℝ) (iss.onTable rd.observed).m iss.plan
  d₀ : ∀ j (l : Bin iss.R j), Occupied iss.plan j l → GL (cols iss.I j) ℤ_[2]
  d : ∀ j (l : Bin iss.R j), Occupied iss.plan j l → GL (cols iss.I j) ℤ_[2]
  paid : ∀ j (l : Bin iss.R j), Occupied iss.plan j l → Spin → Smooth (cols iss.I j)
  rows : ∀ j l h, RegisteredRow iss.plan iss.cover rd.observed.wire rd.observed.point
    rd.observed.ticket W K.H K.L
    ((iss.onTable rd.observed).marks (homeFlags iss.band w iss.home iss.pick iss.request
      iss.plan) (rootAngle ℓ')) j l h (d₀ j l h) (d j l h) (paid j l h)
  same : ∀ z : ℂ, ‖z‖ = Real.exp (-ℓ'.S true) → ∀ α ∈ Set.range (rootAngle ℓ'),
    ∀ l, let j := (iss.seats l).block
      ∀ h : Occupied iss.plan j ⟨iss.band.preimage w, iss.pick j⟩,
        recenter (iss.central iss.request j (iss.band.preimage w) (iss.pick j) z α) W
            (iss.band.preimage w) =
          recenter (placed (d₀ j ⟨iss.band.preimage w, iss.pick j⟩ h)
            (iss.home iss.request j (iss.band.preimage w) (iss.pick j) z α)) W
            (iss.band.preimage w)
  power : ℓ'.S true = ((w ^ 2 : ℕ) : ℝ) ^ K.e
  issue : ∀ j l occ, (rd.observed.written j l occ).Issued ((w ^ 2 : ℕ) : ℝ) K.D₀ K.H₀ K.u₀
    K.t₀ K.C₀ K.m₀ K.n₀ K.jets
  holes : ∀ j l occ, (rd.observed.written j l occ).S.C.holes.card ≤ K.h
  deep : ∀ j l occ, Moving.firstJets ≤ (rd.observed.written j l occ).C
  paths : ∀ z, CuspPath.Family rd.scalar.P rd.scalar.o rd.scalar.d
    (band rd.scalar.ι rd.scalar.p z)
  cusp : rd.scalar.mesh = tateMesh paths
  ω : ℤ → ComplexState a.c.fuel.A rd.scalar.temp Unit
  z : Spin → HodgeState.Flags rd.scalar.ι rd.scalar.R
  f : HodgeState.Flags rd.scalar.ι rd.scalar.R
  nonneg : 0 ≤ K.δ
  mark : ∀ θ j r g, (f j r g).m = (z θ j r g).m
  close : ∀ θ j r g, dist ((f j r g).roll ω) ((z θ j r g).roll ω) ≤ K.δ
  room : √(Nat.card rd.scalar.m.src.J : ℝ) * K.δ ≤ ε / 16 * √(Real.log ((w ^ 2 : ℕ) : ℝ))
  height : 0 ≤ rd.scalar.ℓ.S true
  still : ∀ θ, (HodgeState.states ω (z θ)).Still rd.scalar.temp.width
    (rd.scalar.budget.η * Real.log ((w ^ 2 : ℕ) : ℝ))
  fixed : rd.scalar.Calibration (retained a) shift (fun θ => HodgeState.states ω (z θ))

set_option maxHeartbeats 400000 in
/-- **The paired reading of an issued occurrence** (trchoice 348–425 and 407–421,
trmark 189–220 and 298–318, trcal 114–189). From the issue-time bounds, the estimates of
the sample and the measured inputs of a reading, there is a pair whose programs are the
re-read programs of the issue, with both chart maps of the issue and the moving disk
within `ξ / 512` of the nominated point `pt`. -/
theorem PreparedIssue.pair {iss : PreparedIssue x X X'} {reg : Regime} {K : PairConstants}
    {a : ThermalSamples.Sample ((w ^ 2 : ℕ) : ℝ) Uf τ A} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {shift : a.c.fuel.SynchronizedShift a.c.fuel.A} {W : GridW (retained a) GridInputs.cap}
    {ℓ' : PrescribedBranch ℂ} {σ' : qbar →+* ℂ} {S : F₀.Y → ℝ} {rd : iss.Read ℓ' σ' S}
    {pt : a.c.fuel.A X}
    (adm : PairAdmission iss reg K) (smp : PairSample iss a W K)
    (meas : PairMeasured iss a shift W K rd pt)
    {B' : Type} [Fintype B'] {ι' : B' → Type} [∀ j, Finite (ι' j)]
    (blocks : iss.B = B') (columns : HEq (cols iss.I) ι') :
    ∃ q' : ArchSlice.Paired a ι' shift reg K.η J ε K.e K.G K.M,
      entryPrograms q'.moving q'.scalar = entryPrograms rd.moving rd.scalar ∧
      ∃ (j : X ≃+ q'.moving.Y) (j' : X' ≃+ q'.scalar.Y),
        HEq j iss.eM ∧ HEq j' iss.eA ∧
        q'.moving.temp.width ≤ ScaleCap.width ∧ q'.scalar.temp.width ≤ ScaleCap.width ∧
        dist (q'.y 0) (run j.toEquiv pt) ≤
          K.ξ / 512 * (ScaleCap.width * √(Real.log ((w ^ 2 : ℕ) : ℝ))) := by
  exact prepared_pair iss.recipe iss.band w iss.grade iss.D iss.seats shift reg W iss.home
    iss.central ℓ' K.C ε K.κ iss.cover (H := K.H) (L := K.L) pt iss.eM adm.pos meas.admits
    iss.pick iss.picked meas.fits iss.request iss.plan iss.budget iss.probe iss.t rd.observed
    meas.ready adm.bound meas.d₀ meas.d meas.paid meas.rows meas.same (e := K.e) (η := K.η)
    (G := K.G) (err := K.err) (ρ := K.ρ) (Hc := K.Hc) (M := K.M) (rank := K.rank)
    (D₀ := K.D₀) (H₀ := K.H₀) (u₀ := K.u₀) (t₀ := K.t₀) (C₀ := K.C₀) (m₀ := K.m₀)
    (n₀ := K.n₀) (jets := K.jets) (h := K.h)
    adm.nonneg meas.power adm.exponent adm.inner adm.span smp.rate smp.small smp.price smp.grades
    adm.card smp.pair smp.large smp.grid meas.issue meas.holes meas.deep (c := K.c) (ξ := K.ξ)
    adm.lower adm.upper adm.cost iss.η' rd.scalar meas.paths meas.cusp meas.ω meas.z meas.f
    meas.nonneg meas.mark meas.close meas.room meas.height meas.still meas.fixed
    adm.movingWidth adm.scalarWidth iss.eA (entryPrograms rd.moving rd.scalar)
    (congrArg (fun v => entryPrograms v rd.scalar) rd.prepared_eq) blocks columns

end SectionConjecture.LogBound.SeedEstimates.M5
