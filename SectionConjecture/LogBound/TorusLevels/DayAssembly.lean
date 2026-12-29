import SectionConjecture.LogBound.TorusLevels.OrderReading
import SectionConjecture.LogBound.TorusLevels.RequestPacket

/-!
# Assemble the registered day and both trials

Trchoice 407–416 and trsync 100–176. First pay the issued ordinary
banks at a successful replica, then use one common day for both picks.
The request comparisons apply to that same planted reading.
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
local instance assembledTrialLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance assembledTrialDigit : Digit := ⟨2, Nat.prime_two⟩
local instance assembledTrialArena : Arena.Facts := Arena.Facts.holds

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
    (design₀.direct.framed.issue.toMatching φ₀)) (design₀.direct.framed.issue.registers φ₀)
    q u₀ M book Z)

open HodgeBounds HodgeBounds.DiagramBounds
open OAI.AlgebraicGeometry.ZilberPink
open Grid ValuedLattice DigitWindows
open scoped Grid Alphabet

local instance assembledDayInterpolation : InterpolationSystem := recovery.sky
local instance assembledDayRecentering : GlobalRecentering := GlobalRecentering.holds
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

variable {vT : SeedEstimates.TourFormats} {sF : SeedEstimates.ScalarFormats}
  {bd : Scales.Band} {L₀ : ℝ} {hδ : 0 < δ} {hB : 0 ≤ Bc}
  {Rv : vT.Reservation (2 * f.π.a) d bd hδ hB L₀}
  (pB : SeedEstimates.TourFormats.ScalarBills Rv sF)

local notation "Day" =>
  IssuedDay (prices₀) (tables₀) q u₀ M y book mode refineAtIndex raw v (n := n)
  (entry := entry) (J := J) (δ := δ) (Bc := Bc) (η := η) (pB := pB)

local notation "acc" => Book.accuracy (PassiveWindows.allowance (δ / 100) Bc / 4 / 2)
  (5 * Request.count (2 * f.π.a) d)

set_option quotPrecheck false in
local notation "base₀" i:max => (retained u₀ i).basePoint (thin u₀ i) (result u₀ i)
set_option quotPrecheck false in
local notation "original" i:max => design₀.common (u₀.depth (i + 2))
  (q.lists.index (u₀.index (i + 2)) (u₀.depth (i + 2)))
  (book i).start (book i).accurate (retained u₀ i).pkt (book i).centres
set_option quotPrecheck false in
local notation "source₀" i:max => origin (u₀.depth (i + 2))
  (q.lists.index (u₀.index (i + 2)) (u₀.depth (i + 2)))
  (book i).start (book i).accurate (retained u₀ i).pkt (book i).centres
set_option quotPrecheck false in
local notation "calendar₀" i:max => ((tables₀) (u₀.depth (i + 2))
  (q.lists.index (u₀.index (i + 2)) (u₀.depth (i + 2)))
  (book i).start (book i).accurate (retained u₀ i).pkt (book i).centres).2

namespace Admissible

variable (radius : ℕ) (left right : ∀ i, fr.Γ i → LongBlocks systems)
  (chosen : ∀ i, DayChoice design₀ φ₀ q u₀ (fr := fr) (n := n) vT sF i)

local notation "ValidDay" => Admissible design₀ origin φ₀ q u₀ M y book mode refineAtIndex
  raw v (ι := ι) (n := n) (entry := entry) (J := J) (δ := δ) (Bc := Bc)
  (η := η) (pB := pB) radius left right D₁

local notation "ProgramEquality" => IssuedRead (prices₀) (tables₀) q u₀ M y book mode
  refineAtIndex raw v h (n := n) (entry := entry) (J := J) (δ := δ) (Bc := Bc)
  (ι := ι) (H₁ := H₁) (η := η) (size := size) (pB := pB)

local notation "atDay" => DayExists design₀ origin φ₀ q u₀ M y book mode refineAtIndex
  raw v (n := n) (entry := entry) (J := J) (δ := δ) (Bc := Bc) (ι := ι)
  (η := η) (pB := pB) radius left right chosen (D₁ := D₁)
local notation "atOrdinary" => OrdinaryPick design₀ origin φ₀ q u₀ M y book mode refineAtIndex
  raw v h (n := n) (entry := entry) (J := J) (δ := δ) (Bc := Bc) (ι := ι) (H₁ := H₁)
  (η := η) (size := size) (pB := pB) radius left right chosen
local notation "atH" => HPick design₀ origin φ₀ q u₀ M y book mode refineAtIndex
  raw v h (n := n) (entry := entry) (J := J) (δ := δ) (Bc := Bc) (ι := ι) (H₁ := H₁)
  (η := η) (size := size) (pB := pB) radius left right chosen

set_option quotPrecheck false in
local notation "level₀" i:max => ((((Register.schedule u₀ r.round).scale i) ^ 2 : ℕ) : ℝ)
local notation "PlanAt" => ReadingPlan design₀ φ₀ q u₀ M y book mode refineAtIndex raw v
  (n := n) (entry := entry) (J := J) (δ := δ) (Bc := Bc) (η := η) pB chosen

local notation "sameOrder" => Follows design₀ φ₀ q u₀ M y book mode refineAtIndex raw v
  (entry := entry) (η := η) pB chosen

local notation "passive₀" => PassiveAt design₀ φ₀ q u₀ M y book mode refineAtIndex raw v
  (entry := entry) (η := η) (J := J) (δ := δ) (Bc := Bc) (pB := pB)

local notation "phases₀" => ChartPhases design₀ φ₀ q u₀ M y book mode refineAtIndex raw v
  (entry := entry) (η := η) (J := J) (δ := δ) (Bc := Bc) (pB := pB)

set_option quotPrecheck false in
local notation "date₀" i:max => (thin u₀ i ∘ (result u₀ i).index)
local notation "atRep" => AtReplica design₀ origin φ₀ q u₀ M y book mode refineAtIndex
  raw v (entry := entry) (η := η) (J := J) (δ := δ) (Bc := Bc) (pB := pB)

set_option maxHeartbeats 400000 in
/-- Keep the original input of the ordinary reset compilation at the actual
alternative and label. The single heterogeneous equality compares all the data
of one reading order, including the chart route on the given occurrences. -/
def RegisteredOrder
    {Sd : Type} {hall : Sd → MarkedSystems.Hall}
    {frames : ∀ s, MarkedCharts.SeedFrames (hall s)}
    {levels : ∀ _ : ℕ, _} {reserved : ∀ _ : ℕ, _}
    (source : ∀ i, (original i).IssuedEntries (level₀ i) J acc frames (levels i) (reserved i))
    {i : ℕ} (p : PlanAt i) : Prop :=
  ∀ (ν : RQ) (j : Test) (hj : j ≠ .H),
    let issued := (source i).reading ν (p.alt ν) j hj (base₀ i).2.1
    ((keys i).marks 0 ν (p.alt ν) : ℕ) = (original i).table.marks 0 ν (p.alt ν) ∧
    HEq (⟨p.form ν j, p.occ ν j, p.route ν j⟩ :
      Σ F : OccurrenceFormat, Σ x : Fin ((keys i).marks 0 ν (p.alt ν)) →
        F.Entry (level₀ i) J acc, DayRoute F x)
      (⟨issued.form, issued.occ, issued.route⟩ :
      Σ F : OccurrenceFormat, Σ x : Fin ((original i).table.marks 0 ν (p.alt ν)) →
        F.Entry (level₀ i) J acc, DayRoute F x)

local notation "order₀" => RegisteredOrder design₀ φ₀ q u₀ M y book mode refineAtIndex
  raw v (entry := entry) (η := η) pB chosen

/-- An extension at the original marking remains an extension when the same
number is written as the total number of planted slots. The order of the
points within each window stays unchanged. -/
theorem extension_at_count {k J α : ℝ} {a b c d L W m n : ℕ}
    [NeZero W] {sizes : ℕ → ℕ} [∀ z, NeZero (sizes z)]
    (size : L = d * W) (zero : a = c) (now : d = c) (issued : d = b)
    {x : Σ F : OccurrenceFormat, Σ u : Fin a → F.Entry k J α, DayRoute F u}
    {y : Σ F : OccurrenceFormat, Σ u : Fin b → F.Entry k J α, DayRoute F u}
    (hx : HEq x y)
    (u : ResetExtension (Equiv.refl _) y.2.1 y.2.2 m n W sizes
      (Plant.Readings.packetOrder size issued)) :
    ∃ v : ResetExtension (finCongr zero.symm) x.2.1 x.2.2 m n W sizes
        (Plant.Readings.packetOrder size now), HEq u.bank v.bank := by
  subst a
  subst c
  subst b
  cases eq_of_heq hx
  exact ⟨u, HEq.rfl⟩

set_option maxHeartbeats 400000 in
private theorem day_order
    {Sd : Type} {hall : Sd → MarkedSystems.Hall}
    {frames : ∀ s, MarkedCharts.SeedFrames (hall s)}
    {levels : ∀ _ : ℕ, _} {reserved : ∀ _ : ℕ, _}
    (entries : ∀ i, (original i).IssuedEntries (level₀ i) J acc frames (levels i) (reserved i))
    {i : ℕ} (p : PlanAt i) (s : Day i)
    (reading : sameOrder p s) (issued : order₀ entries p)
    (ν : RQ) (j : Test) (hj : j ≠ .H) :
    let issued := (entries i).reading ν (s.alt ν) j hj (base₀ i).2.1
    HEq (⟨s.form ν j, s.occ ν j, s.route ν j⟩ :
      Σ F : OccurrenceFormat, Σ x : Fin ((keys i).marks 0 ν (s.alt ν)) →
        F.Entry (level₀ i) J acc, DayRoute F x)
      (⟨issued.form, issued.occ, issued.route⟩ :
      Σ F : OccurrenceFormat, Σ x : Fin ((original i).table.marks 0 ν (s.alt ν)) →
        F.Entry (level₀ i) J acc, DayRoute F x) := by
  let lab := (base₀ i).2.1
  -- Keep the format, list of occurrences and route together when changing the alternative.
  let pack := fun a =>
    let z := (entries i).reading ν a j hj lab
    (⟨z.form, z.occ, z.route⟩ : Σ F : OccurrenceFormat,
      Σ u : Fin ((original i).table.marks 0 ν a) → F.Entry (level₀ i) J acc, DayRoute F u)
  have same : HEq (pack (p.alt ν)) (pack (s.alt ν)) := by rw [reading.1]
  exact ((reading.2 ν j).trans (issued ν j hj).2).trans same

set_option maxHeartbeats 400000 in
/-- Transport just one issued extension. The retention and cost conditions
are independent of this comparison of two ways to index the same bank. -/
private theorem transport_issued
    {Sd : Type} {hall : Sd → MarkedSystems.Hall}
    {frames : ∀ s, MarkedCharts.SeedFrames (hall s)}
    {levels : ∀ _ : ℕ, _} {reserved : ∀ _ : ℕ, _}
    (entries : ∀ i, (original i).IssuedEntries (level₀ i) J acc frames (levels i) (reserved i))
    {i : ℕ} (s : Day i) (m rawDay : ℕ) (hn : (original i).counts.start m ≤ rawDay)
    (ν : RQ) (j : Test) (hj : j ≠ .H)
    (eq : let issued := (entries i).reading ν (s.alt ν) j hj (base₀ i).2.1
      HEq (⟨s.form ν j, s.occ ν j, s.route ν j⟩ :
        Σ F : OccurrenceFormat, Σ x : Fin ((keys i).marks 0 ν (s.alt ν)) →
          F.Entry (level₀ i) J acc, DayRoute F x)
        (⟨issued.form, issued.occ, issued.route⟩ :
        Σ F : OccurrenceFormat, Σ x : Fin ((original i).table.marks 0 ν (s.alt ν)) →
          F.Entry (level₀ i) J acc, DayRoute F x)) :
    let alt := s.alt ν
    let cal := ((calendar₀ i) alt.1).raw m
    let order := Plant.Readings.packetOrder
      (L := (original i).counts.len rawDay m ν alt)
      (W := (cal.window rawDay : ℕ)) rfl (s.layout.choose.2.2.2 m ν j)
    let indexed := finCongr ((s.layout.choose.2.2.2 0 ν j).symm)
    ∃ u : ResetExtension indexed (s.occ ν j) (s.route ν j) m rawDay (cal.window rawDay : ℕ)
        (fun t => (cal.size t : ℕ)) order,
      HEq ((entries i).actual rawDay m ν alt j hj (base₀ i).2.1) u.bank := by
  intro alt cal order indexed
  let lab := (base₀ i).2.1
  let z := (entries i).reading ν alt j hj lab
  obtain ⟨u, hu⟩ := extension_at_count
    (k := level₀ i) (J := J) (α := acc) (m := m) (n := rawDay)
    (a := (keys i).marks 0 ν alt) (b := (original i).table.marks 0 ν alt)
    (c := Fintype.card (fr.Γ i) * (n i ν (decide (j = .H)) : ℕ))
    (d := (keys i).marks m ν alt)
    (L := (original i).counts.len rawDay m ν alt) (W := (cal.window rawDay : ℕ))
    (sizes := fun t => (cal.size t : ℕ))
    (x := ⟨s.form ν j, s.occ ν j, s.route ν j⟩) (y := ⟨z.form, z.occ, z.route⟩)
    rfl (s.layout.choose.2.2.2 0 ν j) (s.layout.choose.2.2.2 m ν j)
    (z.marks m) eq ((entries i).ext rawDay m hn ν alt j hj lab)
  exact ⟨u, ((entries i).bank rawDay m hn ν alt j hj lab).trans hu⟩

set_option maxHeartbeats 400000 in
private theorem extension_at_day
    {Sd : Type} {hall : Sd → MarkedSystems.Hall}
    {frames : ∀ s, MarkedCharts.SeedFrames (hall s)}
    {levels : ∀ _ : ℕ, _} {reserved : ∀ _ : ℕ, _}
    (entries : ∀ i, (original i).IssuedEntries (level₀ i) J acc frames (levels i) (reserved i))
    {i : ℕ} (p : PlanAt i) (s : Day i)
    (reading : sameOrder p s) (issued : order₀ entries p)
    (banks : (source₀ i).actual = (entries i).actual)
    (m l₁ : ℕ)
    (held : ∃ hn : (original i).counts.start m ≤ (date₀ i) l₁,
      ∀ (ν : RQ) (j : Test) (hj : j ≠ .H),
        let a := s.alt ν
        let lab := (base₀ i).2.1
        let costs := (source₀ i).offsets m ν a j lab
        (original i).Retained hn ν a j ((source₀ i).actual ((date₀ i) l₁) m ν a j hj lab)
          costs.1 costs.2) :
    atRep s m l₁ := by
  refine held.elim fun hn kept => ⟨hn, ?_⟩
  intro ν j hj alt cal order indexed
  let rawDay := (date₀ i) l₁
  have eq := day_order design₀ φ₀ q u₀ M y book mode refineAtIndex raw v
    (n := n) (entry := entry) (η := η) pB chosen entries p s reading issued ν j hj
  have h := transport_issued design₀ φ₀ q u₀ M y book mode refineAtIndex raw v
    (n := n) (entry := entry) (η := η) (pB := pB) entries s m rawDay hn ν j hj eq
  have same := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun
    (congrFun banks rawDay) m) ν) alt) j) hj) (base₀ i).2.1
  exact h.elim fun u hu => ⟨u, kept ν j hj, (heq_of_eq same).trans hu⟩

set_option maxHeartbeats 400000 in
/-- Retain the selected bank on the cloud of each successful replica
(trchoice 407–416, trcal 82–94, trsync 100–131). Apply `retained_cloud`
at a fixed replica. Then use `entries.ext` and `entries.bank` at that day,
label and alternative. Transport the entire dependent reading order using
the mark count and `RegisteredOrder`, and reindex the extension by the inverse
count equality from `s.layout`. Both packet orders preserve the ordinal and
the same window. Use `extension_at_count` above with the two marked orders and
`entries.ext`. Compose the resulting bank comparison with `entries.bank`.
It helps to prove the pointwise implication at a fixed day first.
This supplies the extensions field in `day_of_plan`. -/
theorem retained_extensions
    {Sd : Type} {hall : Sd → MarkedSystems.Hall}
    {frames : ∀ s, MarkedCharts.SeedFrames (hall s)}
    {levels : ∀ _ : ℕ, _} {reserved : ∀ _ : ℕ, _}
    (entries : ∀ i, (original i).IssuedEntries (level₀ i) J acc frames (levels i) (reserved i))
    {i : ℕ} (p : PlanAt i) (s : Day i)
    (reading : sameOrder p s) (issued : order₀ entries p)
    (banks : (source₀ i).actual = (entries i).actual)
    (common : (original i).CommonOnTail (source₀ i).actual (source₀ i).offsets)
    (days : Tendsto (date₀ i) (result u₀ i).cloud atTop)
    (costs : ∀ᶠ m in atTop, (result u₀ i).success m →
      (original i).ObservedCosts (source₀ i).actual m (base₀ i).2.1 p.alt
        (result u₀ i).cloud (date₀ i)) :
    ∀ᶠ m in atTop, (result u₀ i).success m →
      ∀ᶠ l₁ in (result u₀ i).cloud, atRep s m l₁ := by
  filter_upwards [costs] with m hm success
  have keep := (original i).retained_cloud common m (base₀ i).2.1 p.alt days (hm success)
  rw [← reading.1] at keep
  filter_upwards [keep] with l₁ hl
  exact extension_at_day design₀ origin φ₀ q u₀ M y book mode refineAtIndex raw v pB chosen
    entries p s reading issued banks m l₁ hl

local notation "seats₀" => OriginalSeats design₀ φ₀ q u₀ M y book mode refineAtIndex
  raw v (entry := entry) (η := η) (J := J) (δ := δ) (Bc := Bc) (pB := pB)
  radius left right D₁

set_option maxHeartbeats 400000 in
/-- The original seats, the format of each marked wire and the H normalization
are verified on this order before choosing any planted pair. The ordinary banks
are priced on the cloud for each successful replica separately. -/
structure PaidOrder
    {Sd : Type} {hall : Sd → MarkedSystems.Hall}
    {frames : ∀ s, MarkedCharts.SeedFrames (hall s)}
    {levels : ∀ _ : ℕ, _} {reserved : ∀ _ : ℕ, _}
    (entries : ∀ i, (original i).IssuedEntries (level₀ i) J acc frames (levels i) (reserved i))
    (hday : ∀ i, Day i → Prop) {i : ℕ} (p : PlanAt i) : Prop where
  issued : order₀ entries p
  common : (original i).CommonOnTail (source₀ i).actual (source₀ i).offsets
  days : Tendsto (date₀ i) (result u₀ i).cloud atTop
  costs : ∀ᶠ m in atTop, (result u₀ i).success m →
    (original i).ObservedCosts (source₀ i).actual m (base₀ i).2.1 p.alt (result u₀ i).cloud (date₀ i)
  seats : ∀ s : Day i, sameOrder p s → seats₀ (chosen i) s
  format : ∀ ν j l, let z := raw i ν (p.alt ν) j l
    (p.occ ν j l).data.B = A₁ z ∧ HEq (p.occ ν j l).data.ι (ι z)
  marked : ∀ s : Day i, sameOrder p s → s.orders = (chosen i).orders →
    s.depths = (chosen i).depths → passive₀ s → phases₀ s → hday i s

variable {seeds : CompositeSeeds} (issue : CompositeIssue design₀ origin seeds J δ Bc)

set_option quotPrecheck false in
local notation "registered₀" => (fun i => (atIssue design₀ origin φ₀ q u₀ M book issue i).entries)
local notation "funded₀" => PaidOrder design₀ origin φ₀ q u₀ M y book mode refineAtIndex
  raw v (ι := ι) (entry := entry) (η := η) pB radius left right chosen registered₀ (D₁ := D₁)

set_option maxHeartbeats 400000 in
/-- One plan on the retained filter gives one day for both picks. The
alternative stays fixed across successful replicas and marked positions. -/
theorem day_of_plan (hday : ∀ i, Day i → Prop)
    (paid : ∀ᶠ i in y.L.toFilter, ∃ p : PlanAt i, funded₀ hday p) : atDay hday := by
  filter_upwards [paid] with i hpaid
  obtain ⟨p, hp⟩ := hpaid
  obtain ⟨s, same, bills, orders, depths, passive, phases⟩ :=
    read_plan design₀ φ₀ q u₀ M y book mode refineAtIndex raw v pB chosen p
  refine ⟨s, ⟨bills, orders, depths, hp.seats s same, passive, ?_, ?_, ?_⟩,
    hp.marked s same orders depths passive phases⟩
  · exact fun ν j _ => phases ν j
  · exact retained_extensions design₀ origin φ₀ q u₀ M y book mode refineAtIndex
      raw v pB chosen registered₀ p s same hp.issued
      (issue.bank _ _ _ _ _ _ _ _) hp.common hp.days hp.costs
  · exact format_of_plan design₀ φ₀ q u₀ M y book mode refineAtIndex raw v
      pB chosen p s same hp.format

set_option maxHeartbeats 400000 in
/-- The trial producer receives one simultaneous reading of the
registered occurrences. The alternative is fixed before testing any
successful replica in the two windows. The conclusion is the frame and
reading required by `PriceSequence.PaidExperiment` at this amplitude. -/
theorem trials_of_picks (hday : ∀ i, Day i → Prop) (hz : 1 - r.window.δ / 2 ≤ z₀.βmax)
    (paid : ∀ᶠ i in y.L.toFilter, ∃ p : PlanAt i, funded₀ hday p)
    (ordinary : atOrdinary hday) (inside : atH hday)
    (issued : ∀ i, (prices₀).Issued q u₀ i (M i))
    (hr : y.g.Readings (Register.retained u₀ r.round) r.window.toBand systems.shape
      (2 * f.π.a) d R₀ t₀ width r.window.lambda₀ (fun i => (v.σ i : ℝ)))
    (hh : Ranks.Hodge (2 * f.π.a) d R₀)
    (weight : ∀ i x, fr.law.weight i x = (Fintype.card (fr.Γ i) : ℝ)⁻¹)
    (room : radius + 1 ≤ N)
    (common : D₁.common = fr.commonProduct y.g radius (Register.retained u₀ r.round).k
      (fun i => (v.σ i : ℝ)) width r.window.lambda₀)
    (arc : D₁.arc = fr.arcProduct y.g radius (Register.retained u₀ r.round).k
      (fun i => (v.σ i : ℝ)) width r.window.lambda₀)
    (centres : D₁.HasCentres (Register.retained u₀ r.round).k
      (Register.retained u₀ r.round).depth r.window.toBand R₀)
    (run : ∀ R : JointReading D₁ δ Bc n (fun i _ _ => v.σ i),
      ∀ᶠ i in y.L.toFilter, ∀ (hi : i ∈ R.domain) (s : Day i),
        ValidDay (chosen i) s → hday i s →
        ∀ day : MovingDay ι J H₁ η size entry h i,
          R.planted i hi = movingPlant (h := h) (hs := day.inner) (entry := entry) day.pair →
          (∀ ν j x b, ProgramEquality s day.inner ν j x b (day.pair ν j x b)) →
          GateSequence.RequestTrialsAt (seq₀) φ₀ q u₀ M y book v.σ R hi s.alt) :
    let K := (Register.retained u₀ r.round).k
    ∃ (fr : JointPlan.Frame systems.shape (2 * f.π.a) d) (j : ℕ)
      (D₀ : fr.LayerDistances (ThermalSamples.input u₀ y.V y.free) y.g
        width r.window.lambda₀ (fun i => (v.σ i : ℝ)) t₀)
      (n : ℕ → Request (2 * f.π.a) d → Bool → ℕ+)
      (R : JointReading D₀ δ Bc n (fun i _ _ => (v.σ i : ℝ))),
      (∀ i x, fr.law.weight i x = (Fintype.card (fr.Γ i) : ℝ)⁻¹) ∧
      j + 1 ≤ N ∧
      D₀.common = fr.commonProduct y.g j K (fun i => (v.σ i : ℝ)) width r.window.lambda₀ ∧
      D₀.arc = fr.arcProduct y.g j K (fun i => (v.σ i : ℝ)) width r.window.lambda₀ ∧
      D₀.HasCentres K (Register.retained u₀ r.round).depth r.window.toBand R₀ ∧
      ∀ᶠ i in y.L.toFilter, ∃ hi : i ∈ R.domain,
        SameDay (ha := ha) (sel := sel) (z₀ := z₀) (prices₀) (tables₀) q u₀ M y
          v.α v.σ mode n R i hi := by
  have days := day_of_plan design₀ origin φ₀ q u₀ M y book mode refineAtIndex raw v
    (ι := ι) pB radius left right chosen issue (D₁ := D₁) hday paid
  obtain ⟨R, registered⟩ := of_picks design₀ origin φ₀ q u₀ M y book mode refineAtIndex
    raw v h pB radius left right chosen hday hz days ordinary inside
  refine ⟨fr, radius, D₁, n, R, weight, room, common, arc, centres, ?_⟩
  refine sameDays_of_windows (prices₀) (tables₀) q u₀ M y book v.α v.σ mode
    refineAtIndex R hr hh ?_
  filter_upwards [R.large, run R] with i hi runAt
  obtain ⟨s, valid, extra, day, planted, reads⟩ := registered i hi
  exact ⟨hi, s.alt, s.layout.choose, GateSequence.trials_windows (seq₀) φ₀ q u₀ M y book
    v.σ R hi (issued i) (GateSequence.trials_of_requests (seq₀) φ₀ q u₀ M y book v.σ R hi
      (runAt hi s valid extra day planted reads))⟩

end Admissible
end PriceSequence
end
end SectionConjecture.LogBound.TorusLevels
