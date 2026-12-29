import SectionConjecture.LogBound.TorusLevels.DayAssembly
import SectionConjecture.LogBound.TorusLevels.PaidExperiment

/-!
# The paid sample and its registered orders

Keep the price reservation, the stage, the selected retained pair and
the common amplitude fixed in the passage to the two windows.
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
local instance panelTrialLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance panelTrialDigit : Digit := ⟨2, Nat.prime_two⟩
local instance panelTrialArena : Arena.Facts := Arena.Facts.holds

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

open HodgeBounds HodgeBounds.DiagramBounds
open OAI.AlgebraicGeometry.ZilberPink
open Grid ValuedLattice DigitWindows
open scoped Grid Alphabet

local instance panelDayInterpolation : InterpolationSystem := recovery.sky
local instance panelDayRecentering : GlobalRecentering := GlobalRecentering.holds
attribute [local instance] Wires.mainA Wires.mainB Wires.arcA Wires.arcB

variable {a₁ s₁ : ℝ} {ready : ℕ → ℚ → ℚ → ℕ → Prop}
  (v : (Register.retained u₀ r.round).RetainedPair r.window.toBand y.L ready a₁ s₁)
variable {vT : SeedEstimates.TourFormats} {sF : SeedEstimates.ScalarFormats}
  {bd : Scales.Band} {L₀ : ℝ} {hδ : 0 < δ} {hB : 0 ≤ Bc}
  {Rv : vT.Reservation (2 * f.π.a) d bd hδ hB L₀}
  (pB : SeedEstimates.TourFormats.ScalarBills Rv sF)


open SeedEstimates
open Admissible
variable {seeds : CompositeSeeds} {J : ℝ}
  (issue : CompositeIssue design₀ origin seeds J δ Bc)
attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric

set_option genInjectivity false in
set_option genSizeOfSpec false in
set_option maxHeartbeats 400000 in
/-- The registered panel at one amplitude. Its choices precede the
day, and the positions in the two windows are read from that day. -/
inductive OrderPanel (systems : MarkedWires.Systems) (width : ℝ) (R₀ t₀ : ℕ)
    (mode : ℕ → ℕ) : Type 1 where
  | mk
      (book : ∀ i, (prices₀).Receipt q u₀ i (M i))
      (refineAtIndex : ∀ i, RQ → Fin (design₀.lists (u₀.depth (i + 2))).plan.extra)
      (Z : Type)
      (raw : Tags (prices₀) (tables₀) q u₀ M book Z)
      (fr : JointPlan.Frame systems.shape (2 * f.π.a) d)
      (radius : ℕ)
      (D₁ : fr.LayerDistances (ThermalSamples.input u₀ y.V y.free) y.g
        width r.window.lambda₀ (fun i => (v.σ i : ℝ)) t₀)
      (A₁ : Z → Type)
      [finite : ∀ j, Fintype (A₁ j)]
      (ι : ∀ j, A₁ j → Type)
      [columns : ∀ j b, Finite (ι j b)]
      (H₁ : ℝ)
      (η : ℕ → ℝ)
      (size : Z → ℕ)
      (n : ℕ → RQ → Bool → ℕ+)
      (entry : ∀ i ν (j : Test), fr.Γ i → Fin (n i ν (decide (j = .H))) → Z)
      (h : OrdinaryData D₁ δ Bc)
      (left : ∀ i, fr.Γ i → LongBlocks systems)
      (right : ∀ i, fr.Γ i → LongBlocks systems)
      (chosen : ∀ i, DayChoice design₀ φ₀ q u₀ (fr := fr) (n := n) vT sF i)
      (hday : ∀ i, IssuedDay (prices₀) (tables₀) q u₀ M y book mode refineAtIndex raw v
        (n := n) (entry := entry) (J := J) (δ := δ) (Bc := Bc) (η := η) (pB := pB) i → Prop)
      (paid : ∀ᶠ i in y.L.toFilter,
        ∃ p : ReadingPlan design₀ φ₀ q u₀ M y book mode refineAtIndex raw v
          (n := n) (entry := entry) (J := J) (δ := δ) (Bc := Bc) (η := η) pB chosen i,
          PaidOrder design₀ origin φ₀ q u₀ M y book mode refineAtIndex raw v
            (ι := ι) (entry := entry) (η := η) pB radius left right chosen
            (fun i => (atIssue design₀ origin φ₀ q u₀ M book issue i).entries) (D₁ := D₁) hday p)
      (ordinary : Admissible.OrdinaryPick design₀ origin φ₀ q u₀ M y book mode refineAtIndex raw v h
        (n := n) (entry := entry) (J := J) (δ := δ) (Bc := Bc) (ι := ι) (H₁ := H₁)
        (η := η) (size := size) (pB := pB) radius left right chosen hday)
      (inside : Admissible.HPick design₀ origin φ₀ q u₀ M y book mode refineAtIndex raw v h
        (n := n) (entry := entry) (J := J) (δ := δ) (Bc := Bc) (ι := ι) (H₁ := H₁)
        (η := η) (size := size) (pB := pB) radius left right chosen hday)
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
        ∀ᶠ i in y.L.toFilter, ∀ (hi : i ∈ R.domain)
          (s : IssuedDay (prices₀) (tables₀) q u₀ M y book mode refineAtIndex raw v
            (n := n) (entry := entry) (J := J) (δ := δ) (Bc := Bc) (η := η) (pB := pB) i),
          Admissible design₀ origin φ₀ q u₀ M y book mode refineAtIndex raw v
            (ι := ι) (n := n) (entry := entry) (J := J) (δ := δ) (Bc := Bc) (η := η) (pB := pB)
            radius left right D₁ (chosen i) s → hday i s →
          ∀ day : MovingDay ι J H₁ η size entry h i,
            R.planted i hi = movingPlant (h := h) (hs := day.inner) (entry := entry) day.pair →
            (∀ ν j x b, IssuedRead (prices₀) (tables₀) q u₀ M y book mode refineAtIndex raw v h
              (n := n) (entry := entry) (J := J) (δ := δ) (Bc := Bc) (ι := ι) (H₁ := H₁)
              (η := η) (size := size) (pB := pB) s day.inner ν j x b (day.pair ν j x b)) →
            GateSequence.RequestTrialsAt (seq₀) φ₀ q u₀ M y book v.σ R hi s.alt)

set_option maxHeartbeats 400000 in
/-- Pass to the common and arc readings at the retained amplitudes. -/
theorem OrderPanel.sample (mode : ℕ → ℕ)
    (panel : OrderPanel design₀ origin φ₀ q u₀ M y v pB issue systems width R₀ t₀ mode)
    (hz : 1 - r.window.δ / 2 ≤ z₀.βmax)
    (issued : ∀ i, (prices₀).Issued q u₀ i (M i))
    (hr : y.g.Readings (Register.retained u₀ r.round) r.window.toBand systems.shape
      (2 * f.π.a) d R₀ t₀ width r.window.lambda₀ (fun i => (v.σ i : ℝ))) :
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
  obtain ⟨book, refineAtIndex, Z, raw, fr, radius, D₁, A₁,
    ι, H₁, η, size, n, entry,
    h, left, right, chosen, hday, paid, ordinary, inside,
    hh, weight, room, common, arc, centres, run⟩ := panel
  exact Admissible.trials_of_picks design₀ origin φ₀ q u₀ M y book mode
    refineAtIndex raw v h pB radius left right
    chosen issue hday hz paid ordinary inside
    issued hr hh weight room common arc centres run

variable {r₁ : WireLimits} {tariff : r₁.Tariff} {bounds : vT.Bounds r₁}
  (orders : ∀ speed, TourFormats.Orders Rv bounds tariff speed)
  {rank : ℕ} (rates : GridInputs.CuspRates N rank)

set_option maxHeartbeats 400000 in
/-- Fix the common and arc tests on the booked sample. Only after both
calibrations and both payments succeed do we choose the order panel. -/
def PanelExperiment (systems : MarkedWires.Systems) (width : ℝ) (R₀ t₀ : ℕ)
    (ha : r.Affine) : Prop :=
  ∀ q : Selected (prices₀).data, ∀ sel, (design ha q.costs z₀).plan.Selected sel →
    ∀ u₀ : ((design ha q.costs z₀).plan.experiments sel).s.Schedule,
    ∀ M : ∀ i, (prices₀).modesAt q u₀ i, (∀ i, (prices₀).Issued q u₀ i (M i)) →
    ∃ (l₀ : ℕ) (L₀ : Ultrafilter ℕ), L₀.toFilter ≤ atTop ∧
    ∀ (y : PhysicalLayer u₀ N l₀), y.L = L₀ → y.rates = rates.rates →
      (∀ i, Companion Y (y.V i)) →
      ∃ (E₀ : Set ℝ) (A₀ : ℝ → Set ℝ) (common arc : ℕ → ℚ → ℚ → ℕ → Prop),
      E₀.Countable ∧ (∀ s, (A₀ s).Countable) ∧
      (∀ a s : ℚ, r.window.admits a s → ∀ n ≥ 2, ∀ᶠ i in y.L.toFilter, common i a s n) ∧
      (∀ a s : ℚ, r.window.admits a s → ∀ n ≥ 2, ∀ᶠ i in y.L.toFilter, arc i a s n) ∧
      ∀ s ∈ Active.interval r.window.toBand, s ∉ E₀ →
      ∀ a ∈ Set.Ioo r.window.lower r.window.upper, a ∉ A₀ s →
      ∀ v : (Register.retained u₀ r.round).RetainedPair r.window.toBand y.L
        (fun i a s m => (prices₀).Listed q u₀ i a s m ∧ PairedReady common arc i a s m) a s,
        let slope := fun i => (v.σ i : ℝ)
        y.g.Readings (Register.retained u₀ r.round) r.window.toBand systems.shape (2 * f.π.a) d R₀ t₀
          width r.window.lambda₀ slope →
        ∃ (a₀ c₀ : ℝ) (ha₀ : 0 ≤ a₀) (R : y.budget.Radii c₀)
          (T : y.budget.ListAt a₀ c₀) (len M₀ : sF.Z → ℕ)
          (depth : sF.Z → ℝ) (limit : ℝ),
        let scalar := pB.demands len depth M₀
        let P := y.region ha₀ R T
        ∀ A : P.fields.E.calibration.Amplitudes,
        (∀ᶠ i in y.L.toFilter, (prices₀).PairedAt q u₀ M common arc i (v.α i) (v.σ i) (A.m i)) →
        (∀ᶠ i in y.L.toFilter,
          Calibration.Usable (r := Register.schedule u₀ r.round) P.fields.ok i (A.m i)) →
        (∀ᶠ i in y.L.toFilter,
          Calibration.Usable (r := Register.schedule u₀ r.round)
            (impose P scalar).fields.ok i (A.m i)) →
        Tendsto (fun i => Amplitude.dyadic (A.m i) * Real.log ((Register.retained u₀ r.round).k i))
          y.L.toFilter atTop →
        y.AtOrders (orders y.rates.speed) A.m →
        ∀ allowance : sF.Z → ℝ, (∀ x, 0 < allowance x) →
        (∀ᶠ i in y.L.toFilter, ScalarDay z₀ limit (pB.cost len depth M₀)
          (y.thermalSeed i) (Amplitude.dyadic (A.m i)) allowance) →
        Nonempty (OrderPanel design₀ origin φ₀ q u₀ M y v pB issue systems width R₀ t₀ A.m)

set_option maxHeartbeats 400000 in
/-- The original book pays the orders in the registered experiment. -/
theorem PanelExperiment.paid (hz : 1 - r.window.δ / 2 ≤ z₀.βmax)
    (run : PanelExperiment design₀ origin φ₀ pB issue orders rates systems width R₀ t₀ ha) :
    (prices₀).PaidExperiment (tables₀) orders pB rates systems.shape width R₀ t₀ δ Bc ha := by
  intro q sel hs u₀ M issued
  obtain ⟨l₀, L₀, hL, pick⟩ := run q sel hs u₀ M issued
  refine ⟨l₀, L₀, hL, ?_⟩
  intro y hyl hyr companions
  obtain ⟨E₀, A₀, common, arc, hE, hA, hc, harc, use⟩ := pick y hyl hyr companions
  refine ⟨E₀, A₀, common, arc, hE, hA, hc, harc, ?_⟩
  intro s hs hse a ha hae v slope hr
  obtain ⟨a₀, c₀, ha₀, R, T, len, M₀, depth, limit, panels⟩ := use s hs hse a ha hae v hr
  refine ⟨a₀, c₀, ha₀, R, T, len, M₀, depth, limit, ?_⟩
  intro scalar P A paired valid extra big tour allow pos costs
  obtain ⟨p⟩ := panels A paired valid extra big tour allow pos costs
  exact OrderPanel.sample design₀ origin φ₀ q u₀ M y v pB issue A.m p hz issued hr

end PriceSequence
end
end SectionConjecture.LogBound.TorusLevels
