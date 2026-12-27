import SectionConjecture.LogBound.CatalogueLevels.IssuedBook
import SectionConjecture.LogBound.CatalogueLevels.JointReading
import SectionConjecture.LogBound.TorusLevels.PhysicalPrograms
import SectionConjecture.LogBound.TorusLevels.PairedInstallation
import SectionConjecture.LogBound.TorusLevels.IssuedCells

/-!
# One simultaneous choice for the arithmetic and geometric readings

Theorem 19.1, trchoice 348–405 and trsync 100–164. Fix the cap, clip length,
depth, packet entries and matching before selection. Read the list and the
five geometric probes at one retained pair and moving mode. Only then
take a tail of replicas at this height.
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
local instance jointCheckLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance jointCheckDigit : Digit := ⟨2, Nat.prime_two⟩
local instance jointCheckArena : Arena.Facts := Arena.Facts.holds

variable {O : ℕ → Opens D} {w : ∀ j, Working (O j)}

open JointInputs Flags Realization RetainedTests CalibratedSides ChosenModes

open PhysicalLayer
attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric

namespace PriceSequence

variable (g : PriceSequence r E B t d place pair L hv he w)
  (q : Selected g.data) {ha : r.Affine} {z₀ : Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  (u₀ : ((design ha q.costs z₀).plan.experiments sel).s.Schedule)

/-- Keep the witnesses of Issued as data. -/
structure Receipt (i : ℕ) (M : g.modesAt q u₀ i) where
  centres : ∀ a : (retained u₀ i).pkt.Label, Centre (retained u₀ i).pkt a H
  start : (g.data (u₀.depth (i + 2))).threshold ≤
    q.lists.index (u₀.index (i + 2)) (u₀.depth (i + 2))
  accurate : Accurate r D (g.data (u₀.depth (i + 2))).watch
    (q.lists.index (u₀.index (i + 2)) (u₀.depth (i + 2)))
  level : (g.data (u₀.depth (i + 2))).level _ start accurate (retained u₀ i).pkt centres =
    retained u₀ i
  order : HEq M ((g.plans (u₀.depth (i + 2))).modes (retained u₀ i).pkt start)
  matched : (g.data (u₀.depth (i + 2))).Matched (retained u₀ i) (thin u₀ i) (result u₀ i) centres

/-- Addresses and calendars of the list at the issuing centres. -/
abbrev Registers (z₀ : Regime) :=
  ∀ (j i : ℕ) (_ : (g.data j).threshold ≤ i) (_ : Accurate r D (g.data j).watch i)
    (P : Packet r E D B (O j).W t i (w j).w.q), (∀ a : P.Label, Centre P a H) →
      ProgramTerms (2 * f.π.a) d (g.plans j).Active ×
        ProgramModes.Calendars r.window.toBand (g.plans j).depth (r.round.k i) z₀

end PriceSequence

namespace GateSequence
variable {z₀ : Regime} (b₀ : GateSequence r E B t d Y H w z₀)
  (φ : b₀.PhysicalMatching L hv place pair he)

/-- Use exactly the terms and calendars of the invoiced blocks. -/
def registers : (b₀.priced L hv place pair he (b₀.toMatching φ)).Registers z₀ :=
  fun j i ht hw P C =>
    ⟨(b₀.entries j i ht hw P C).terms, (b₀.lists j).calendar i ht⟩

end GateSequence

namespace PriceSequence
variable {ha : r.Affine} {z₀ : Regime}
  (g : PriceSequence r E B t d place pair L hv he w) (tables : g.Registers z₀)
local notation "RQ" => Request (2 * f.π.a) d

variable (q : Selected g.data) {sel : ℕ → ℕ → ℕ → ℕ}
  (u₀ : ((design ha q.costs z₀).plan.experiments sel).s.Schedule)
  (M : ∀ i, g.modesAt q u₀ i)
  {N l₀ : ℕ} (y : PhysicalLayer u₀ N l₀)
  {S : MarkedWires.Shape} {width δ Bc : ℝ} {R₀ t₀ : ℕ}
  {slope : ℕ → ℝ} {fr : JointPlan.Frame S (2 * f.π.a) d}
  {D₀ : fr.LayerDistances (ThermalSamples.input u₀ y.V y.free) y.g
    width r.window.lambda₀ slope t₀}

set_option maxHeartbeats 400000 in
/-- Retain the actual issuing packet and positions. One refinement per request,
with no variation across the five readings, rotations, or embeddings. -/
def SameDay (α σ : ℕ → ℚ) (mode : ℕ → ℕ) (n : ℕ → RQ → Bool → ℕ+)
    (R : JointReading D₀ δ Bc n (fun i _ _ => slope i)) (i : ℕ) (hi : i ∈ R.domain) : Prop :=
  let j := u₀.depth (i + 2)
  let I := q.lists.index (u₀.index (i + 2)) j
  let V := retained u₀ i
  ∃ recpt : g.Receipt (ha := ha) (sel := sel) (z₀ := z₀) q u₀ i (M i),
    let B' := tables j I recpt.start recpt.accurate V.pkt recpt.centres
    let T := B'.1
    let counts := (g.plans j).packetCounts V.pkt recpt.start B'.2 T
    ∃ alt : RQ → (g.plans j).Active,
      (∀ ν, (alt ν).1.val.val = (α i, σ i, mode i)) ∧
      ∀ᶠ m in atTop, (result u₀ i).success m →
        (∀ ν (a : Test), (T.marks m ν (alt ν) : ℕ) =
          Fintype.card (fr.Γ i) * (n i ν (decide (a = .H)) : ℕ)) ∧
        letI := (y.V i).c.fuel.regular
        letI := (y.V i).laws
        Plant.Readings.IssuedReplica (Γ := fr.Γ) (i := i) (a := y.V i)
          (v := V.cloud.batch) (u := result u₀ i) (sel := thin u₀ i)
          (σ := δ / 100) (B := Bc) (k := (Register.schedule u₀ r.round).scale)
          (R.readings i hi) place V.reports
          (fr.presentation (Register.schedule u₀ r.round).scale width r.window.lambda₀)
          t₀ fr.good D₀.distance m alt (fun l => counts.len l m)
          (fun l ν a => counts.price l m ν (alt ν) a)

/-- Test for the preselected recipe. The four guards on the amplitude are
the simultaneous output of paired_mode. There is no replica assumption. -/
def SameExperiment (S : MarkedWires.Shape) (width : ℝ) (R₀ t₀ : ℕ) (δ Bc : ℝ)
    (ha : r.Affine) : Prop :=
  ∀ q : Selected g.data, ∀ sel, (design ha q.costs z₀).plan.Selected sel →
    ∀ u₀ : ((design ha q.costs z₀).plan.experiments sel).s.Schedule,
    ∀ M : ∀ i, g.modesAt q u₀ i, (∀ i, g.Issued q u₀ i (M i)) →
    ∃ (N l₀ : ℕ) (y : PhysicalLayer u₀ N l₀)
      (E₀ : Set ℝ) (A₀ : ℝ → Set ℝ) (common arc : ℕ → ℚ → ℚ → ℕ → Prop),
      E₀.Countable ∧ (∀ s, (A₀ s).Countable) ∧
      (∀ a s : ℚ, r.window.admits a s → ∀ n ≥ 2, ∀ᶠ i in y.L.toFilter, common i a s n) ∧
      (∀ a s : ℚ, r.window.admits a s → ∀ n ≥ 2, ∀ᶠ i in y.L.toFilter, arc i a s n) ∧
      ∀ s ∈ Active.interval r.window.toBand, s ∉ E₀ →
      ∀ a ∈ Set.Ioo r.window.lower r.window.upper, a ∉ A₀ s →
      ∀ v : (Register.retained u₀ r.round).RetainedPair r.window.toBand y.L
        (fun i a s m => g.Listed q u₀ i a s m ∧ PairedReady common arc i a s m) a s,
        let slope := fun i => (v.σ i : ℝ)
        y.g.Readings (Register.retained u₀ r.round) r.window.toBand S (2 * f.π.a) d R₀ t₀
          width r.window.lambda₀ slope →
        ∃ (a₀ c₀ : ℝ) (ha₀ : 0 ≤ a₀) (R : y.budget.Radii c₀)
          (T : y.budget.ListAt a₀ c₀) (π : ℕ → Demand),
        let P := y.region ha₀ R T
        ∀ A : P.fields.E.calibration.Amplitudes,
        (∀ᶠ i in y.L.toFilter, g.PairedAt q u₀ M common arc i (v.α i) (v.σ i) (A.m i)) →
        (∀ᶠ i in y.L.toFilter,
          Calibration.Usable (r := Register.schedule u₀ r.round) P.fields.ok i (A.m i)) →
        (∀ᶠ i in y.L.toFilter,
          Calibration.Usable (r := Register.schedule u₀ r.round) (impose P π).fields.ok i (A.m i)) →
        Tendsto (fun i => Amplitude.dyadic (A.m i) * Real.log ((Register.retained u₀ r.round).k i))
          y.L.toFilter atTop →
        let K := (Register.retained u₀ r.round).k
        ∃ (fr : JointPlan.Frame S (2 * f.π.a) d) (j : ℕ)
          (D₀ : fr.LayerDistances (ThermalSamples.input u₀ y.V y.free) y.g
            width r.window.lambda₀ slope t₀)
          (n : ℕ → Request (2 * f.π.a) d → Bool → ℕ+)
          (R : JointReading D₀ δ Bc n (fun i _ _ => slope i)),
          (∀ i x, fr.law.weight i x = (Fintype.card (fr.Γ i) : ℝ)⁻¹) ∧
          j + 1 ≤ N ∧
          D₀.common = fr.commonProduct y.g j K slope width r.window.lambda₀ ∧
          D₀.arc = fr.arcProduct y.g j K slope width r.window.lambda₀ ∧
          D₀.HasCentres K (Register.retained u₀ r.round).depth r.window.toBand R₀ ∧
          ∀ᶠ i in y.L.toFilter, ∃ hi : i ∈ R.domain,
            SameDay (ha := ha) (sel := sel) (z₀ := z₀) g tables q u₀ M y v.α v.σ A.m n R i hi

set_option maxHeartbeats 400000 in
/-- At one retained index, read all later successful replicas on this array. -/
theorem SameDay.native {α σ : ℕ → ℚ} {mode : ℕ → ℕ} {n : ℕ → RQ → Bool → ℕ+}
    {R : JointReading D₀ δ Bc n (fun i _ _ => slope i)} {i : ℕ} {hi : i ∈ R.domain}
    (day : SameDay g tables q u₀ M y α σ mode n R i hi)
    (hu : ∀ x, fr.law.weight i x = (Fintype.card (fr.Γ i) : ℝ)⁻¹) :
    ∀ᶠ m in atTop, (u₀.result (i + 2)).success m →
      NativeReplica place (retained u₀ i).reports (thin u₀ i) (result u₀ i) m
        (fr.presentation (Register.schedule u₀ r.round).scale width r.window.lambda₀)
        (Register.schedule u₀ r.round).scale t₀ fr.law fr.good D₀.distance i (δ / 100) Bc z₀ := by
  obtain ⟨receipt, alt, _, tail⟩ := day
  filter_upwards [tail] with m hm hsuccess
  let := (y.V i).c.fuel.regular
  let := (y.V i).laws
  exact Plant.Readings.IssuedReplica.native (i := i) (a := y.V i) (u := result u₀ i)
    (v := (retained u₀ i).cloud.batch) (sel := thin u₀ i)
    (k := (Register.schedule u₀ r.round).scale) (σ := δ / 100) (B := Bc)
    (R.readings i hi) place (retained u₀ i).reports
    (fr.presentation (Register.schedule u₀ r.round).scale width r.window.lambda₀)
    t₀ fr.good D₀.distance m alt _ _ (hm hsuccess).2
    (div_pos R.conditions.small (by norm_num))
    (JointPlan.Frame.sourceCap_nonneg.trans R.conditions.budget) fr.law hu

set_option maxHeartbeats 400000 in
/-- The two tails are used in order. No replica estimate is diagonalized. -/
theorem SameExperiment.installed
    (h : g.SameExperiment tables S width R₀ t₀ δ Bc ha)
    (hs : (design ha q.costs z₀).plan.Selected sel)
    (hi : ∀ i, g.Issued q u₀ i (M i)) :
    g.Installed q u₀ M S width R₀ t₀ δ Bc := by
  obtain ⟨N, l, y, E₀, A₀, common, arc, hE, hA, hc, ha', test⟩ := h q sel hs u₀ M hi
  refine g.installed_of_paired_mode q u₀ M y common arc hE hA hc ha' ?_
  intro s hs hse a ha hae v hv
  obtain ⟨a₀, c₀, ha₀, R, T, π, test⟩ := test s hs hse a ha hae v hv
  refine ⟨a₀, c₀, ha₀, R, T, π, ?_⟩
  intro P A hm hu hi ht
  obtain ⟨fr, _, D₀, _, w₀, uniform, _, _, _, centres, issued⟩ := test A hm hu hi ht
  refine ⟨fr, D₀, _, w₀.conditions.displays, D₀.productCaps_of_all w₀.conditions.products,
    w₀.conditions.speed, centres, ?_⟩
  filter_upwards [issued] with i ⟨_, day⟩
  exact SameDay.native g tables q u₀ M y day (uniform i)

end PriceSequence

/-- Intended existential at the physical recipe, with the budget chosen
before the regime and before the packet family. -/
def JointExperiment (ha : r.Affine) (E : IntermediateField f.π.F ℂ_[p])
    (B : Disk l.T ℂ_[p]) (t d : ℕ) (place : Reverse.Place p) (pair : Pair p Y)
    (L : RationalRows.ListBound H (F.slots ρ f.π.a)) (hv : V.Fits B)
    (he : A.rate.exponent + A.exponent ≤ C₁) (w : ∀ j, Working (O j))
    (S : MarkedWires.Shape) (width : ℝ) (R₀ t₀ : ℕ) {δ : ℝ} (hδ : 0 < δ) : Prop :=
  ∃ (Bc D₀ C : ℝ) (hB : JointPlan.Frame.sourceCap S width r.window.lambda₀ t₀ ≤ Bc)
    (hl : 0 < D₀) (hc : 0 < C),
    let z₀ := PhysicalPrograms.regime r.window.toBand (2 * f.π.a) d hδ
      (JointPlan.Frame.sourceCap_nonneg.trans hB) hl hc
    ∃ (b₀ : GateSequence r E B t d Y H w z₀) (φ : b₀.PhysicalMatching L hv place pair he),
      (b₀.priced L hv place pair he (b₀.toMatching φ)).SameExperiment (b₀.registers φ) S width R₀ t₀ δ Bc ha

variable {ha : r.Affine} {S : MarkedWires.Shape} {width δ : ℝ} {R₀ t₀ : ℕ}

/-- The simultaneous choice gives the original arithmetic and geometric target. -/
theorem JointExperiment.physical {hδ : 0 < δ}
    (h : JointExperiment ha E B t d place pair L hv he w S width R₀ t₀ hδ) :
    PhysicalPrograms ha E B t d place pair L hv he w S width R₀ t₀ hδ := by
  obtain ⟨Bc, D₀, C, hb, hl, hc, b₀, φ, test⟩ := h
  refine ⟨Bc, D₀, C, JointPlan.Frame.distanceCap_le_sourceCap.trans hb, hl, hc,
    b₀, b₀.toMatching φ, ?_⟩
  intro g q sel hs u₀ M hi
  exact test.installed _ _ q u₀ M hs hi

end
end SectionConjecture.LogBound.TorusLevels
