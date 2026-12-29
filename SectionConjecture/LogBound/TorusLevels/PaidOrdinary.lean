import SectionConjecture.LogBound.TorusLevels.Admissible
import SectionConjecture.LogBound.TorusLevels.OrdinaryDay
import SectionConjecture.LogBound.CatalogueLevels.LinkExact
import SectionConjecture.LogBound.CatalogueLevels.PreparedCharts

/-!
# The ordinary pick from the paid marked pairs

Trmark 155–220 and trchoice 348–425. Use the reading at the
issued address, with the two charts on the original split.

For the day of `IssuedDayCondition` the paid charts come from the issues of the ordinary
occurrences (`SeedEstimates.M5.PreparedIssue`): every ordinary reading of the day is the
reading of an issued occurrence (`ReadingOrder.at_mark`), hence of its prepared page
(`PreparedIssue.exists_read`), and the paired reading of the issue
(`PreparedIssue.pair`) is a paid pair with both band charts.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusLevels
noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {σ ρ : Type} {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {α : Rate T.forms} {K : IntermediateField ℚ k} {e : ℕ}
  {A : MarkedJets.Preparation T z} {H : D.ListOnOpen z A.rate A.field A.exponent}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t i : ℕ}
  {q : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open MarkedCentres PriceRows Scales TorusCharts
attribute [local instance] Minors.field Minors.number Minors.finite

variable {τ : Type} {V : TorusCharts.Values l.T τ} {F : V.Presentation u}
  {L : RationalRows.ListBound H (F.slots ρ f.π.a)} {hv : V.Fits B}
  [Finite σ] [Finite ρ] [Finite τ]
attribute [local instance] TorusSamples.finite
open MeasureTheory VolumeComparison ReceiverCost
open scoped EmbeddingLaw
open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling
attribute [local instance] Packet.positive probability

variable [NumberField f.π.F] [Algebra f.π.F ℂ]
attribute [local instance] Model.space Model.prob Model.aux Model.markov
open RowLaws PadicSchanuel.LocalWeights VolumeComparison.PriceSelection
attribute [local instance] Observation.space JointPlan.Source.finite
open RowAssembly PriceBounds CostedLists MarkedSelection
open RowExtension ThermalSamples MarkedCatalogue CatalogueLevels
local instance registeredPickLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance registeredPickDigit : Digit := ⟨2, Nat.prime_two⟩
local instance registeredPickArena : Arena.Facts := Arena.Facts.holds

variable {O : ℕ → Opens D} {w : ∀ j, Working (O j)}

open JointInputs Flags Realization RetainedTests CalibratedSides ChosenModes

open PhysicalLayer
attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric

namespace PriceSequence
variable {ha : r.Affine} {z₀ : Regime}

  {U₁ : Type} [CommRing U₁] [IsDomain U₁] {mult : ℕ+}
  {Δ : Type} [Fintype Δ] {r₀ : ℕ} {charge : ℝ}
  {V₀ : IntermediateField ℚ qbar} [FiniteDimensional ℚ V₀]
  (design₀ : GateSequence.CommonDesign r E B t d Y H w z₀ U₁ mult Δ r₀ charge V₀)
  (origin : design₀.Origins)
  (φ₀ : design₀.direct.framed.issue.PhysicalMatching L hv place pair he)

open SeedEstimates.ArchSlice
open scoped Classical
open JointPlan.Centres Groups MarkedWires MeasuredFlags ProbeProducts
open OAI.NumberTheory.Transcendence PeriodBounds NominatedFrames Restriction
attribute [local instance] MarkedWires.Family.first MarkedWires.Family.second
local notation "seq₀" => design₀.direct.framed.issue
set_option quotPrecheck false in
local notation "prices₀" => (seq₀).priced L hv place pair he ((seq₀).toMatching φ₀)
set_option quotPrecheck false in
local notation "tables₀" => (seq₀).registers φ₀

local notation "RQ" => Request (2 * f.π.a) d

variable (q : Selected (design₀.direct.framed.issue.priced L hv place pair he
    (design₀.direct.framed.issue.toMatching φ₀)).data) {sel : ℕ → ℕ → ℕ → ℕ}
  (u₀ : ((design ha q.costs z₀).plan.experiments sel).s.Schedule)
  (M : ∀ i, (design₀.direct.framed.issue.priced L hv place pair he
    (design₀.direct.framed.issue.toMatching φ₀)).modesAt q u₀ i)
  {N l₀ : ℕ} (y : PhysicalLayer u₀ N l₀)
  {systems : MarkedWires.Systems} {width δ Bc : ℝ} {R₀ t₀ : ℕ}
  {slope : ℕ → ℝ} {fr : JointPlan.Frame systems.shape (2 * f.π.a) d}
  {D₀ : fr.LayerDistances (ThermalSamples.input u₀ y.V y.free) y.g
    width r.window.lambda₀ slope t₀}

variable (book : ∀ i, (design₀.direct.framed.issue.priced L hv place pair he
    (design₀.direct.framed.issue.toMatching φ₀)).Receipt q u₀ i (M i))
  (α σ : ℕ → ℚ) (mode : ℕ → ℕ)
  (refineAtIndex : ∀ i, Request (2 * f.π.a) d → Fin (design₀.lists (u₀.depth (i + 2))).plan.extra)
  {Z : Type}

local notation "keys" => termsAt (prices₀) (tables₀) q u₀ M book
local notation "placed" => Indexed (prices₀) (tables₀) q u₀ M book α σ mode refineAtIndex
open scoped Classical

variable (raw : Tags (design₀.direct.framed.issue.priced L hv place pair he
    (design₀.direct.framed.issue.toMatching φ₀)) (design₀.direct.framed.issue.registers φ₀) q u₀ M book Z)

open HodgeBounds HodgeBounds.DiagramBounds
open OAI.AlgebraicGeometry.ZilberPink
open Grid ValuedLattice DigitWindows
open scoped Grid Alphabet

local instance : InterpolationSystem := recovery.sky
local instance : GlobalRecentering := GlobalRecentering.holds
attribute [local instance] Wires.mainA Wires.mainB Wires.arcA Wires.arcB

variable {a₁ s₁ : ℝ} {ready : ℕ → ℚ → ℚ → ℕ → Prop}
  (v : (Register.retained u₀ r.round).RetainedPair r.window.toBand y.L ready a₁ s₁)
  {D₁ : fr.LayerDistances (ThermalSamples.input u₀ y.V y.free) y.g
    width r.window.lambda₀ (fun i => (v.σ i : ℝ)) t₀}
  {A₁ : Z → Type} [∀ j, Fintype (A₁ j)] {ι : ∀ j, A₁ j → Type} [∀ j b, Finite (ι j b)]
  {J H₁ : ℝ} {η : ℕ → ℝ} {size : Z → ℕ}
  {n : ℕ → Request (2 * f.π.a) d → Bool → ℕ+}
  {entry : ∀ i ν (j : Test), fr.Γ i → Fin (n i ν (decide (j = .H))) → Z}
  (h : OrdinaryData D₁ δ Bc)

local notation "rows" => Layout (prices₀) (tables₀) q u₀ M book v.α v.σ mode refineAtIndex raw fr.Γ n entry
local notation "address" => slot (prices₀) (tables₀) q u₀ M book v.α v.σ mode refineAtIndex fr.Γ
local notation "acc" => Book.accuracy (PassiveWindows.allowance (δ / 100) Bc / 4 / 2)
  (5 * Request.count (2 * f.π.a) d)

variable {vT : SeedEstimates.TourFormats} {sF : SeedEstimates.ScalarFormats}
  {bd : Scales.Band} {L₀ : ℝ} {hδ : 0 < δ} {hB : 0 ≤ Bc}
  {Rv : vT.Reservation (2 * f.π.a) d bd hδ hB L₀}
  (pB : SeedEstimates.TourFormats.ScalarBills Rv sF)

local notation "Day" => IssuedDay (prices₀) (tables₀) q u₀ M y book mode refineAtIndex raw v (n := n)
  (entry := entry) (J := J) (δ := δ) (Bc := Bc) (η := η) (pB := pB)


set_option quotPrecheck false in
local notation "base₀" i:max => (retained u₀ i).basePoint (thin u₀ i) (result u₀ i)
namespace Admissible

variable (radius : ℕ) (left right : ∀ i, fr.Γ i → LongBlocks systems)
  (chosen : ∀ i, DayChoice design₀ φ₀ q u₀ (fr := fr) (n := n) vT sF i)

local notation "ValidDay" => Admissible design₀ origin φ₀ q u₀ M y book mode refineAtIndex
  raw v (ι := ι) (n := n) (entry := entry) (J := J) (δ := δ) (Bc := Bc)
  (η := η) (pB := pB) radius left right D₁

local notation "ProgramEquality" => IssuedRead (prices₀) (tables₀) q u₀ M y book mode
  refineAtIndex raw v h (n := n) (entry := entry) (J := J) (δ := δ) (Bc := Bc)
  (ι := ι) (H₁ := H₁) (η := η) (size := size) (pB := pB)

set_option maxHeartbeats 400000 in
/-- The reading uses the original placement. The declared format is
identified with the one on the issued occurrence before packaging the reading. -/
def PaidCharts (hday : ∀ i, Day i → Prop) : Prop :=
  ∀ᶠ i in y.L.toFilter, ∀ (s : Day i), ValidDay (chosen i) s → hday i s →
    ∀ (_hs : seedDomain (u := u₀) (z := z₀) i) (ν : RQ) (j : Test), j ≠ .H →
      ∀ (x : fr.Γ i) (b : Fin (n i ν (decide (j = .H)))),
        letI := (y.V i).c.fuel.regular
        letI := (y.V i).laws
        let l := (address s.layout.choose ν j 0).symm (x, b)
        let t := (s.occ ν j l).data
        t.B = A₁ (entry i ν j x b) → HEq t.ι (ι (entry i ν j x b)) →
        ∃ p : SeedEstimates.ArchSlice.Paired (y.V i) (ι (entry i ν j x b))
            (y.V i).c.fuel.ink z₀ (η i)
            J acc (v.σ i) H₁ (size (entry i ν j x b)),
          entryPrograms p.moving p.scalar = (s.read ν j l).programs (base₀ i).2.2.1 ∧
          Nonempty (BandCharts y v systems width radius i fr.common (left i x) p
            (PassiveWindows.allowance (δ / 100) Bc))

set_option maxHeartbeats 400000 in
/-- Use the occurrence corresponding to the original lift and
marking. The same pair witnesses the exact program equality. -/
theorem ordinary_of_charts (hday : ∀ i, Day i → Prop)
    (pay : PaidCharts design₀ origin φ₀ q u₀ M y book mode refineAtIndex raw v (pB := pB)
      (D₁ := D₁) (n := n) (entry := entry) (J := J) (δ := δ) (Bc := Bc)
      (ι := ι) (H₁ := H₁) (η := η) (size := size) radius left right chosen hday) :
    OrdinaryPick design₀ origin φ₀ q u₀ M y book mode refineAtIndex raw v h (pB := pB)
      (n := n) (entry := entry) (J := J) (δ := δ) (Bc := Bc)
      (ι := ι) (H₁ := H₁) (η := η) (size := size) radius left right chosen hday := by
  filter_upwards [pay] with i use s hs issued h₀ ν j hj x b
  let regular := (y.V i).c.fuel.regular
  let laws := (y.V i).laws
  let l := (address s.layout.choose ν j 0).symm (x, b)
  have format : (s.occ ν j l).data.B = A₁ (entry i ν j x b) ∧
      HEq (s.occ ν j l).data.ι (ι (entry i ν j x b)) := by
    rw [s.layout.choose_spec ν j x b]
    exact hs.format ν j x b
  have pair := use s hs issued h₀ ν j hj x b format.1 format.2
  refine pair.elim fun p rp => ?_
  obtain ⟨t, ht⟩ := SlotData.link_exact (entry := entry) (ν := ν) (j := j) (g := x) (b₀ := b)
    (ι := ι) (J := J) (H := H₁) (η := η) (M := size)
    h h₀ hs.seats.1 hj p rp.2.some
  refine ⟨t, ?_⟩
  change entryPrograms t.1.moving t.1.scalar = (s.read ν j l).programs (base₀ i).2.2.1
  rw [ht]
  exact rp.1

set_option quotPrecheck false in
local notation "original" i:max => design₀.common (u₀.depth (i + 2))
  (q.lists.index (u₀.index (i + 2)) (u₀.depth (i + 2)))
  (book i).start (book i).accurate (retained u₀ i).pkt (book i).centres
set_option quotPrecheck false in
local notation "k₀" i:max => ((((Register.schedule u₀ r.round).scale i) ^ 2 : ℕ) : ℝ)
set_option quotPrecheck false in
local notation "levels₀" => (systems.shape.format width).levels r.window.lambda₀
set_option quotPrecheck false in
local notation "bandX" i:max => (ProbeProducts.bandWireAt (sch := Register.schedule u₀ r.round)
  fr.common levels₀ systems.moving i).X
set_option quotPrecheck false in
local notation "scalarX" i:max => (ProbeProducts.bandWireAt (sch := Register.schedule u₀ r.round)
  fr.common levels₀ (ActiveRegister.scalar systems) i).X
/- The nominated moving point of the band of a slot, before the chart change
(`movingTarget`). -/
set_option quotPrecheck false in
local notation "nominated" i:max B₀:max =>
  ((ThermalSamples.input u₀ y.V y.free).engine i).arena.shift
    (LongBlocks.movingPoint B₀ (y.g.sheet i) radius ((Register.retained u₀ r.round).k i)
      (v.σ i : ℝ) ((fr.common.labels levels₀ (Register.schedule u₀ r.round).scale).region i))
    (-ScaleCap.l)
/- The constants of the pair at a mark of tag `tag`. -/
set_option quotPrecheck false in
local notation "fixed" K:max i:max tag:max =>
  SeedEstimates.M5.PairConstants.fix K (v.σ i : ℝ) (η i) H₁ (size tag)
    (PassiveWindows.allowance (δ / 100) Bc)

attribute [local instance] OAI.AlgebraicGeometry.ZilberPink.Tangent.Edge.current

set_option maxHeartbeats 400000 in
/-- The ordinary slot at its issued address, with both charts on the original split. -/
def PaidSlotFromIssues : Prop :=
  ∀ {Sd : Type} {hall : Sd → MarkedSystems.Hall}
    {frames : ∀ s, MarkedCharts.SeedFrames (hall s)} {levels : ∀ _ : ℕ, _}
    {reserved : ∀ _ : ℕ, _}
    (entries : ∀ i, (original i).IssuedEntries (k₀ i) J acc frames (levels i) (reserved i))
    (atH : ∀ i, DayChoice design₀ φ₀ q u₀ (fr := fr) (n := n) vT sF i → Day i → Prop)
    (issue : ∀ i ν alt (j : Test) (hj : j ≠ .H) l,
      SeedEstimates.M5.PreparedIssue (((entries i).reading ν alt j hj (base₀ i).2.1).occ l)
        (bandX i) (scalarX i))
    (consts : ∀ i (ν : RQ) alt (j : Test), j ≠ .H →
      Fin ((keys i).marks 0 ν alt) → SeedEstimates.M5.PairConstants)
    (grid : ∀ i, letI := (y.V i).c.fuel.regular
      letI := (y.V i).laws
      OAI.AlgebraicGeometry.ZilberPink.Transport.PeriodCalibration.GridW
        (SeedEstimates.retained (y.V i)) GridInputs.cap)
    (i : ℕ)
    (adm : ∀ ν alt (j : Test) (hj : j ≠ .H) l₁
      (h : ((keys i).marks 0 ν alt : ℕ) = (original i).table.marks 0 ν alt),
      SeedEstimates.M5.PairAdmission (issue i ν alt j hj (Fin.cast h l₁)) z₀
        (fixed (consts i ν alt j hj l₁) i (raw i ν alt j l₁)))
    (smp : letI := (y.V i).c.fuel.regular
      letI := (y.V i).laws
      ∀ ν alt (j : Test) (hj : j ≠ .H) l₁
        (h : ((keys i).marks 0 ν alt : ℕ) = (original i).table.marks 0 ν alt),
        SeedEstimates.M5.PairSample (issue i ν alt j hj (Fin.cast h l₁)) (y.V i) (grid i)
          (fixed (consts i ν alt j hj l₁) i (raw i ν alt j l₁)))
    (meas : ∀ s : Day i, ValidDay (chosen i) s →
      IssuedDayCondition design₀ φ₀ q u₀ M y book mode refineAtIndex raw v (pB := pB) chosen
        entries atH i s →
      ∀ ν (j : Test) (hj : j ≠ .H) (x₀ : fr.Γ i) (b : Fin (n i ν (decide (j = .H)))),
        letI := (y.V i).c.fuel.regular
        letI := (y.V i).laws
        let l₁ := (address s.layout.choose ν j 0).symm (x₀, b)
        ∀ (h : ((keys i).marks 0 ν (s.alt ν) : ℕ) = (original i).table.marks 0 ν (s.alt ν))
          {ℓ' : HodgeBounds.FourierGates.PrescribedBranch ℂ} {S},
          ℓ' = SeedEstimates.ArchSlice.issuedBranch (base₀ i).2.2.1 (s.orders ν j) s.depths
            (k₀ i) (v.σ i) →
          S = ((entries i).reading ν (s.alt ν) j hj (base₀ i).2.1).route.S →
          ∀ (σ : SeedEstimates.ArchSlice.ReadAt
            (((entries i).reading ν (s.alt ν) j hj (base₀ i).2.1).occ (Fin.cast h l₁)) ℓ' S),
          HEq σ (s.read ν j l₁) →
          ∀ rd : (issue i ν (s.alt ν) j hj (Fin.cast h l₁)).Read ℓ' (base₀ i).2.2.1 S,
            rd.ψ = σ.ψ → HEq rd.W σ.W → HEq rd.phase σ.phase →
            Nonempty (SeedEstimates.M5.PairMeasured (issue i ν (s.alt ν) j hj (Fin.cast h l₁))
              (y.V i) (y.V i).c.fuel.ink (grid i)
              (fixed (consts i ν (s.alt ν) j hj l₁) i (raw i ν (s.alt ν) j l₁)) rd
              (nominated i (left i x₀))))
    (s : Day i) (valid : ValidDay (chosen i) s)
    (hday : IssuedDayCondition design₀ φ₀ q u₀ M y book mode refineAtIndex raw v (pB := pB)
      chosen entries atH i s)
    (ν : RQ) (j : Test) (hj : j ≠ .H) (x₀ : fr.Γ i) (b : Fin (n i ν (decide (j = .H)))),
    letI := (y.V i).c.fuel.regular
    letI := (y.V i).laws
    let l := (address s.layout.choose ν j 0).symm (x₀, b)
    let t := (s.occ ν j l).data
    t.B = A₁ (entry i ν j x₀ b) → HEq t.ι (ι (entry i ν j x₀ b)) →
    ∃ p : SeedEstimates.ArchSlice.Paired (y.V i) (ι (entry i ν j x₀ b))
        (y.V i).c.fuel.ink z₀ (η i)
        J acc (v.σ i) H₁ (size (entry i ν j x₀ b)),
      entryPrograms p.moving p.scalar = (s.read ν j l).programs (base₀ i).2.2.1 ∧
      Nonempty (BandCharts y v systems width radius i fr.common (left i x₀) p
        (PassiveWindows.allowance (δ / 100) Bc))

set_option maxHeartbeats 400000 in
/-- **The paid charts at one slot, from its issue** (trchoice 348–425 and 407–421, trmark
189–220 and 298–318, trcal 114–189): the step of `paidCharts_of_issues` at the slot
`(ν, j, x₀, b)` of a day `s` of `IssuedDayCondition`, with the hypotheses of
`paidCharts_of_issues` at the index `i`.

Route of the proof (an attempt checked up to the last step):
* from `hday.1 ν j hj`, the count equation `h` and the equality `same` of the reading orders;
  then `ReadingOrder.at_mark same l (s.read ν j l) (valid.phases ν j hj l)` gives the data
  equality and a reading `σ` of the issued occurrence `Fin.cast h l`;
* `raw i ν (s.alt ν) j l = entry i ν j x₀ b` from `valid.seats` and `address … l = (x₀, b)`;
* `(issue …).exists_read` at `σ` gives `rd`, and `meas … h rfl rfl σ …` the measured inputs;
* `PhysicalLayer.BandCharts.of_issue` at the issue, `consts`, `adm`, `smp` and the measured
  inputs gives the pair `pr`, with blocks and columns from `blocks_eq` and `columns_heq`;
* the programs equality is `pr`'s, through `rd` and `σ` (`Read.prepared_eq`, `at_mark`).

Notes: the band charts of `pr` and of the goal are the abbreviation `BandCharts` at five
arguments written differently (the lists `a`, two proofs, `ε` and `ρ`). Each pair is quickly
defeq, but `exact` compares the unfolded abbreviations and does not finish; compare the
arguments instead (`convert … using 2 <;> rfl`). As a separate declaration,
`obtain ⟨h, same⟩ := hday.1 ν j hj` reached the heartbeat limit; `have one := hday.1 ν j hj`
with `one.choose_spec`, keeping `one.choose` implicit, avoids eliminating the day. -/
theorem paidSlot_of_issues :
    PaidSlotFromIssues design₀ origin φ₀ q u₀ M y book mode refineAtIndex raw v (pB := pB)
      (D₁ := D₁) (n := n) (entry := entry) (J := J) (δ := δ) (Bc := Bc)
      (ι := ι) (H₁ := H₁) (η := η) (size := size) radius left right chosen := by
  intro Sd hall frames levels reserved entries atH issue consts grid i adm smp meas
    s valid hday ν j hj x₀ b
  letI := (y.V i).c.fuel.regular
  letI := (y.V i).laws
  let l := (address s.layout.choose ν j 0).symm (x₀, b)
  refine fun hB hι => ?_
  have tag : raw i ν (s.alt ν) j l = entry i ν j x₀ b := by
    have seat := (valid.seats.2 ν j l).1
    have slot_eq : address s.layout.choose ν j 0 l = (x₀, b) :=
      Equiv.apply_symm_apply _ _
    simp only [slot_eq] at seat
    exact seat.symm
  have one := hday.1 ν j hj
  let iss := issue i ν (s.alt ν) j hj (Fin.cast one.choose l)
  obtain ⟨data, σ, same, phases, programs⟩ :=
    ReadingOrder.at_mark one.choose_spec l (s.read ν j l) (valid.phases ν j hj l)
  obtain ⟨rd, hψ, hW, hphase, read⟩ := iss.exists_read σ phases (base₀ i).2.2.1
  have measured := meas s valid hday ν j hj x₀ b one.choose rfl rfl σ same rd hψ hW hphase
  have blocks := iss.blocks_eq.symm.trans ((congrArg EntryPrograms.B data.symm).trans hB)
  have columns := iss.columns_heq.symm.trans ((congr_arg_heq EntryPrograms.ι data.symm).trans hι)
  have pr := BandCharts.of_issue (a := q.lists) (ha := ha) (hc := q.costs) (u := u₀)
    (Y := y) (q := v) (W := systems) (width := width) (P := radius) (i := i)
    (J := J) (ε := acc) (ρ := PassiveWindows.allowance (δ / 100) Bc)
    (η := η i) (H := H₁) (B' := A₁ (entry i ν j x₀ b)) (ι' := ι (entry i ν j x₀ b))
    fr.common (left i x₀) iss (consts i ν (s.alt ν) j hj l)
    (congrArg size tag) (grid i) (rd := rd) (adm ν (s.alt ν) j hj l one.choose)
    (smp ν (s.alt ν) j hj l one.choose) measured.some blocks columns
  refine ⟨pr.choose, pr.choose_spec.1.trans
    (read.symm.trans (programs (base₀ i).2.2.1).1.symm), ?_⟩
  convert pr.choose_spec.2 using 2 <;> rfl

set_option maxHeartbeats 400000 in
/-- The issue, admission, sample and measured data shared by the two conclusions about
an ordinary day. Both conclusions use the same entries and the same H condition. -/
def FromOrdinaryIssues (goal : (∀ i, Day i → Prop) → Prop) : Prop :=
  ∀ {Sd : Type} {hall : Sd → MarkedSystems.Hall}
    {frames : ∀ s, MarkedCharts.SeedFrames (hall s)} {levels : ∀ _ : ℕ, _}
    {reserved : ∀ _ : ℕ, _}
    (entries : ∀ i, (original i).IssuedEntries (k₀ i) J acc frames (levels i) (reserved i))
    (atH : ∀ i, DayChoice design₀ φ₀ q u₀ (fr := fr) (n := n) vT sF i → Day i → Prop)
    (issue : ∀ i ν alt (j : Test) (hj : j ≠ .H) l,
      SeedEstimates.M5.PreparedIssue (((entries i).reading ν alt j hj (base₀ i).2.1).occ l)
        (bandX i) (scalarX i))
    (consts : ∀ i (ν : RQ) alt (j : Test), j ≠ .H →
      Fin ((keys i).marks 0 ν alt) → SeedEstimates.M5.PairConstants)
    (grid : ∀ i, letI := (y.V i).c.fuel.regular
      letI := (y.V i).laws
      OAI.AlgebraicGeometry.ZilberPink.Transport.PeriodCalibration.GridW
        (SeedEstimates.retained (y.V i)) GridInputs.cap)
    (adm : ∀ᶠ i in y.L.toFilter, ∀ ν alt (j : Test) (hj : j ≠ .H) l₁
      (h : ((keys i).marks 0 ν alt : ℕ) = (original i).table.marks 0 ν alt),
      SeedEstimates.M5.PairAdmission (issue i ν alt j hj (Fin.cast h l₁)) z₀
        (fixed (consts i ν alt j hj l₁) i (raw i ν alt j l₁)))
    (smp : ∀ᶠ i in y.L.toFilter, letI := (y.V i).c.fuel.regular
      letI := (y.V i).laws
      ∀ ν alt (j : Test) (hj : j ≠ .H) l₁
        (h : ((keys i).marks 0 ν alt : ℕ) = (original i).table.marks 0 ν alt),
        SeedEstimates.M5.PairSample (issue i ν alt j hj (Fin.cast h l₁)) (y.V i) (grid i)
          (fixed (consts i ν alt j hj l₁) i (raw i ν alt j l₁)))
    (meas : ∀ᶠ i in y.L.toFilter, ∀ s : Day i, ValidDay (chosen i) s →
      IssuedDayCondition design₀ φ₀ q u₀ M y book mode refineAtIndex raw v (pB := pB) chosen
        entries atH i s →
      ∀ ν (j : Test) (hj : j ≠ .H) (x₀ : fr.Γ i) (b : Fin (n i ν (decide (j = .H)))),
        letI := (y.V i).c.fuel.regular
        letI := (y.V i).laws
        let l₁ := (address s.layout.choose ν j 0).symm (x₀, b)
        ∀ (h : ((keys i).marks 0 ν (s.alt ν) : ℕ) = (original i).table.marks 0 ν (s.alt ν))
          {ℓ' : HodgeBounds.FourierGates.PrescribedBranch ℂ} {S},
          ℓ' = SeedEstimates.ArchSlice.issuedBranch (base₀ i).2.2.1 (s.orders ν j) s.depths
            (k₀ i) (v.σ i) →
          S = ((entries i).reading ν (s.alt ν) j hj (base₀ i).2.1).route.S →
          ∀ (σ : SeedEstimates.ArchSlice.ReadAt
            (((entries i).reading ν (s.alt ν) j hj (base₀ i).2.1).occ (Fin.cast h l₁)) ℓ' S),
          HEq σ (s.read ν j l₁) →
          ∀ rd : (issue i ν (s.alt ν) j hj (Fin.cast h l₁)).Read ℓ' (base₀ i).2.2.1 S,
            rd.ψ = σ.ψ → HEq rd.W σ.W → HEq rd.phase σ.phase →
            Nonempty (SeedEstimates.M5.PairMeasured (issue i ν (s.alt ν) j hj (Fin.cast h l₁))
              (y.V i) (y.V i).c.fuel.ink (grid i)
              (fixed (consts i ν (s.alt ν) j hj l₁) i (raw i ν (s.alt ν) j l₁)) rd
              (nominated i (left i x₀)))),
    goal
      (IssuedDayCondition design₀ φ₀ q u₀ M y book mode refineAtIndex raw v (pB := pB) chosen
        entries atH)

set_option maxHeartbeats 400000 in
/-- **The paid charts from the issues of the ordinary occurrences** (trchoice 348–425 and
407–421, trmark 189–220 and 298–318, trcal 114–189). For the day of
`IssuedDayCondition`, assume for every ordinary issued occurrence its issue `issue`
(prepared page, ticket table, chart and both band maps), constants `consts`, issue-time
bounds `adm` and sample estimates `smp` at the grid `grid`, and, at every slot of an
admissible day, the measured inputs `meas` of the reading of the issued occurrence that is
the day's reading, at the nominated point of the slot. Then the paid charts hold. -/
theorem paidCharts_of_issues :
    FromOrdinaryIssues design₀ origin φ₀ q u₀ M y book mode refineAtIndex raw v (pB := pB)
      (D₁ := D₁) (n := n) (entry := entry) (J := J) (δ := δ) (Bc := Bc)
      (ι := ι) (H₁ := H₁) (η := η) (size := size) radius left right chosen
      (PaidCharts design₀ origin φ₀ q u₀ M y book mode refineAtIndex raw v (pB := pB)
        (D₁ := D₁) (n := n) (entry := entry) (J := J) (δ := δ) (Bc := Bc)
        (ι := ι) (H₁ := H₁) (η := η) (size := size) radius left right chosen) := by
  intro Sd hall frames levels reserved entries atH issue consts grid adm smp meas
  have pay := paidSlot_of_issues design₀ origin φ₀ q u₀ M y book mode refineAtIndex raw v (pB := pB)
    (D₁ := D₁) (n := n) (entry := entry) (J := J) (δ := δ) (Bc := Bc)
    (ι := ι) (H₁ := H₁) (η := η) (size := size) radius left right chosen
    (Sd := Sd) (hall := hall) (frames := frames) (levels := levels) (reserved := reserved)
    entries atH issue consts grid
  unfold PaidCharts
  exact (adm.and (smp.and meas)).mono fun i ok s valid hday _ =>
    pay i ok.1 ok.2.1 ok.2.2 s valid hday

set_option maxHeartbeats 400000 in
/-- **The ordinary pick for the day of `IssuedDayCondition`** (trchoice 348–425 and 407–421,
trmark 189–220): from the issues of the ordinary occurrences, as in `paidCharts_of_issues`,
the chosen ordinary seat of every slot carries a moving entry with the exact program
equality. -/
theorem ordinaryPick_of_issues :
    FromOrdinaryIssues design₀ origin φ₀ q u₀ M y book mode refineAtIndex raw v (pB := pB)
      (D₁ := D₁) (n := n) (entry := entry) (J := J) (δ := δ) (Bc := Bc)
      (ι := ι) (H₁ := H₁) (η := η) (size := size) radius left right chosen
      (OrdinaryPick design₀ origin φ₀ q u₀ M y book mode refineAtIndex raw v h (pB := pB)
        (n := n) (entry := entry) (J := J) (δ := δ) (Bc := Bc)
        (ι := ι) (H₁ := H₁) (η := η) (size := size) radius left right chosen) := by
  intro Sd hall frames levels reserved entries atH issue consts grid adm smp meas
  have paid := paidCharts_of_issues design₀ origin φ₀ q u₀ M y book mode refineAtIndex raw v
    (pB := pB)
    (D₁ := D₁) (n := n) (entry := entry) (J := J) (δ := δ) (Bc := Bc)
    (ι := ι) (H₁ := H₁) (η := η) (size := size) radius left right chosen
    (Sd := Sd) (hall := hall) (frames := frames) (levels := levels) (reserved := reserved)
    entries atH issue consts grid adm smp meas
  exact ordinary_of_charts design₀ origin φ₀ q u₀ M y book mode refineAtIndex raw v h (pB := pB)
    (D₁ := D₁) (n := n) (entry := entry) (J := J) (δ := δ) (Bc := Bc)
    (ι := ι) (H₁ := H₁) (η := η) (size := size) radius left right chosen
    (IssuedDayCondition design₀ φ₀ q u₀ M y book mode refineAtIndex raw v (pB := pB) chosen
      entries atH) paid

end Admissible
end PriceSequence
end
end SectionConjecture.LogBound.TorusLevels
