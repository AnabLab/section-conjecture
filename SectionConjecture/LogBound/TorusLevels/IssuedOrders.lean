import SectionConjecture.LogBound.OperandLetters.FibreTable
import SectionConjecture.LogBound.TorusLevels.JointExperiment

/-!
# Recovering both orders from the original issued packet

Trchoice 348–405. Use the matched centres and the programme positions
from one receipt. Select one active label for every request at the
paired mode. Read the degree at replica zero, even if that replica fails.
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
local instance receiptCheckLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance receiptCheckDigit : Digit := ⟨2, Nat.prime_two⟩
local instance receiptCheckArena : Arena.Facts := Arena.Facts.holds

variable {O : ℕ → Opens D} {w : ∀ j, Working (O j)}

open JointInputs Flags Realization RetainedTests CalibratedSides ChosenModes

open PhysicalLayer
attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric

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

/-- Fixed before any choices of sublists or phases. The replica can
change the number of windows, but not the underlying marked population. -/
def Registers.Fibres (lifts : ℕ+) : Prop :=
  ∀ j i ht hw P C,
    let T := (tables j i ht hw P C).1
    ∃ (B : OperandLetters.FibreTable (2 * f.π.a) d (g.plans j).Active)
      (delay : ℕ → ℕ) (hk : 1 < (r.round.k i : ℝ)),
      B.lifts = lifts ∧ T = B.terms delay hk

/-- Recover the issuing centres and position together. -/
theorem receipts (h : ∀ i, g.Issued q u₀ i (M i)) :
    Nonempty (∀ i, g.Receipt q u₀ i (M i)) := by
  refine ⟨fun i => Classical.choice ?_⟩
  obtain ⟨_, _, C, ⟨ht, hw, hl, ho⟩, hC⟩ := h i
  exact ⟨⟨C, ht, hw, hl, ho, hC⟩⟩

variable (book : ∀ i, g.Receipt q u₀ i (M i))

/-- The exact terms read from a retained receipt. -/
abbrev termsAt (i : ℕ) :=
  (tables (u₀.depth (i + 2)) (q.lists.index (u₀.index (i + 2)) (u₀.depth (i + 2)))
    (book i).start (book i).accurate (retained u₀ i).pkt (book i).centres).1

/-- The calendar and the terms are pulled from the same packet. -/
abbrev countsAt (i : ℕ) :=
  let entry := tables (u₀.depth (i + 2)) (q.lists.index (u₀.index (i + 2)) (u₀.depth (i + 2)))
    (book i).start (book i).accurate (retained u₀ i).pkt (book i).centres
  (g.plans (u₀.depth (i + 2))).packetCounts (retained u₀ i).pkt (book i).start entry.2 entry.1

variable {lifts : ℕ+} (hf : Registers.Fibres g tables lifts)

local notation "keys" => termsAt g tables q u₀ M book

/-- The number assigned to a slot is calculated on the table at replica
zero, without requiring that replica to succeed. -/
def perLift (i : ℕ) (ν : RQ) (a : (g.plans (u₀.depth (i + 2))).Active) : ℕ+ :=
  ⟨((keys i).marks 0 ν a : ℕ) / (lifts : ℕ), by
    obtain ⟨B, delay, hk, he, ht⟩ := hf _ _ (book i).start (book i).accurate
      (retained u₀ i).pkt (book i).centres
    change keys i = _ at ht
    rw [ht, ← he, B.recover]
    exact (B.degree ν a).pos⟩

/-- The arithmetic multiplicity at every replica is exactly the count
of the full plant. Neither an omitted lift nor a window changes it. -/
theorem perLift_spec {i : ℕ} {Γ : Type} [Fintype Γ] (hl : (lifts : ℕ) = Fintype.card Γ)
    (alt : RQ → (g.plans (u₀.depth (i + 2))).Active) (m : ℕ) (c : RQ × Test) :
    ((keys i).marks m c.1 (alt c.1) : ℕ) =
      Plant.Readings.count Γ (fun ν _ => g.perLift tables q u₀ M book hf i ν (alt ν)) c := by
  obtain ⟨B, delay, hk, he, ht⟩ := hf _ _ (book i).start (book i).accurate
    (retained u₀ i).pkt (book i).centres
  change keys i = _ at ht
  change _ = Fintype.card Γ * (((keys i).marks 0 c.1 (alt c.1) : ℕ) / (lifts : ℕ))
  rw [ht, ← hl, ← he, B.recover]
  rfl

/-- Recover the mode simultaneously with the two physical readiness
tests. The refinement is specified without any success information. -/
theorem paired_alternative {common arc : ℕ → ℚ → ℚ → ℕ → Prop}
    {i m : ℕ} {α σ : ℚ}
    (hp : g.PairedAt q u₀ M common arc i α σ m)
    (refineAt : RQ → Fin (g.plans (u₀.depth (i + 2))).extra) :
    ∃ alt : RQ → (g.plans (u₀.depth (i + 2))).Active,
      (∀ ν, (alt ν).1.val.val = (α, σ, m)) ∧
      (∀ ν, (alt ν).2 = refineAt ν) ∧ common i α σ m ∧ arc i α σ m := by
  obtain ⟨a, ha, _⟩ := (hp.2.2.2.2.2 m hp.2.1 le_rfl).2.2
  exact ⟨fun ν => (a, refineAt ν), fun _ => ha.1, fun _ => rfl, hp.2.2.2.1, hp.2.2.2.2.1⟩

open scoped Classical
open Schanuel

local notation "counts" => countsAt g tables q u₀ M book

/-- Both price identities are pointwise on the original packet, including
days outside the cell used to select the lengths. -/
theorem prices_at (i m l : ℕ) (ν : RQ) (a : (g.plans (u₀.depth (i + 2))).Active)
    (t : Test) :
    let n := thin u₀ i ((result u₀ i).index l)
    let T := keys i
    let p := T.pair n m ν a t
    let W := ((counts i).price n m ν a t : ℝ)
    let P := ((counts i).windows n m ν a t : ℕ)
    W = Output.Family.weight p.2.1 p.2.2 P ∧ W = Output.Family.weight p.2.2 p.2.1 P :=
  PricePlan.packetCounts.price _ (retained u₀ i).pkt (book i).start
    (tables _ _ (book i).start (book i).accurate (retained u₀ i).pkt (book i).centres).2
    (keys i) m ν a t _

variable (α σ : ℕ → ℚ) (mode : ℕ → ℕ)
  (refineAtIndex : ∀ i, Request (2 * f.π.a) d → Fin (g.plans (u₀.depth (i + 2))).extra)

/-- The label must give the actual paired triple and the prescribed
refinement. The marking counts are read back before any successful cell. -/
def Indexed (Γ : ℕ → Type) [∀ i, Fintype (Γ i)] (n : ℕ → RQ → Bool → ℕ+) (i : ℕ)
    (alt : RQ → (g.plans (u₀.depth (i + 2))).Active) : Prop :=
  (∀ ν, (alt ν).1.val.val = (α i, σ i, mode i)) ∧
  (∀ ν, (alt ν).2 = (refineAtIndex i) ν) ∧
  (∀ ν b, (n i ν b : ℕ) = ((keys i).marks 0 ν (alt ν) : ℕ) / Fintype.card (Γ i)) ∧
  ∀ m ν (a : Test), ((keys i).marks m ν (alt ν) : ℕ) =
    Fintype.card (Γ i) * (n i ν (decide (a = .H)) : ℕ)

include hf in
/-- One sequence of multiplicities suffices for every successful replica.
Off the domain of the moving mode the default value is never read. -/
theorem issued_orders (Γ : ℕ → Type) [∀ i, Fintype (Γ i)]
    (hl : ∀ i, (lifts : ℕ) = Fintype.card (Γ i))
    {common arc : ℕ → ℚ → ℚ → ℕ → Prop}
    (hp : ∀ᶠ i in y.L.toFilter, g.PairedAt q u₀ M common arc i (α i) (σ i) (mode i)) :
    ∃ n : ℕ → RQ → Bool → ℕ+, ∀ᶠ i in y.L.toFilter,
      ∃ alt, Indexed g tables q u₀ M book α σ mode refineAtIndex Γ n i alt := by
  let ok i := g.PairedAt q u₀ M common arc i (α i) (σ i) (mode i)
  have he i (h : ok i) := paired_alternative g q u₀ M h (refineAtIndex i)
  let n (i : ℕ) (ν : RQ) (_ : Bool) :=
    if h : ok i then g.perLift tables q u₀ M book hf i ν ((he i h).choose ν) else 1
  refine ⟨n, ?_⟩
  filter_upwards [hp] with i h
  obtain ⟨ht, hr, _⟩ := (he i h).choose_spec
  refine ⟨(he i h).choose, ht, hr, fun ν b => ?_, fun m ν a => ?_⟩
  · dsimp only [n]
    rw [dite_eq_left h, ← hl i]
    rfl
  · dsimp only [n]
    rw [dite_eq_left h]
    exact perLift_spec g tables q u₀ M book hf (hl i) (he i h).choose m (ν, a)

/-- The two readiness predicates choose a single mode. No further
choice of the active label remains after fixing the refinement. -/
theorem Indexed.unique {Γ : ℕ → Type} [∀ i, Fintype (Γ i)] {n : ℕ → RQ → Bool → ℕ+}
    {i : ℕ} {a b : RQ → (g.plans (u₀.depth (i + 2))).Active}
    (ha : Indexed g tables q u₀ M book α σ mode refineAtIndex Γ n i a)
    (hb : Indexed g tables q u₀ M book α σ mode refineAtIndex Γ n i b) : a = b := by
  funext ν
  exact Prod.ext (Subtype.ext (Subtype.ext ((ha.1 ν).trans (hb.1 ν).symm)))
    ((ha.2.1 ν).trans (hb.2.1 ν).symm)

end PriceSequence

open SignedSamples Volume RecoveredTables

namespace PricePlan.WindowPrograms

attribute [local instance] finite

variable {U : Opens D} {w : Working U} {g : PricePlan r E B t w}
  {P : Packet r E D B U.W t i w.w.q} {a : g.WindowPrograms P d Y}
variable {j N : ℕ} {η : ℝ} [HasFullValueGroup] {pool : Fountain p}
  {cloud : Cloud w.w P d (g.params i P) Y N}
  {s₀ : a.rows.Strikes j η} {hr : a.rows.LossReads pool cloud}
  {sel : ℕ → ℕ}
  {u : ((augmented cloud (a.rows.series pool)).batch.stage.T.retain sel).experiment.Outcome}
  {j₀ c₀ : ℕ} {hsel : StrictMono sel} {hok : ∀ᶠ l in u.cloud, u.ok j l j₀}
  {hsq : ∀ᶠ l in u.cloud, IsSquare (sel (u.index l) + 1)}
  {hf : ∀ᶠ n in atTop, IsSquare (n + 1) → ∀ hn : a.rows.start j ≤ n,
    ∀ z, Success cloud (a.rows.series pool) j (n := n) z → s₀.Fits hr c₀ n hn}

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- The first two cell conditions of PricedMenu. The matched menu
uses the stable length and the price of the original alternative
on every member of the cell, including the repeated copies. -/
theorem matched_invoice {ψ : a.rows.Alignment pool cloud}
    (c : (s₀.matchedMenu hr ψ hsel hok hsq hf).Cell)
    {L₀ : Request (2 * f.π.a) d → a.alts j → ℕ}
    (hL : ∀ᶠ l in u.cloud, a.len (sel (u.index l)) j = L₀)
    {alt : Request (2 * f.π.a) d → a.alts j} (same : ∀ ν b, s₀.alt ν b = alt ν) :
    c.n = (fun ν => WindowCopies.length (L₀ ν)) ∧
      ∀ l ∈ c.S, c.W = fun ν b => a.weight (sel (u.index l)) j ν (alt ν) b := by
  let e := unmatchedCell (a := a) c
  refine ⟨funext fun ν => (issued_length e hL ν).symm, ?_⟩
  intro l hl
  funext ν b
  exact (cell_price e ν b hl).trans (by rw [same])

end PricePlan.WindowPrograms
end
end SectionConjecture.LogBound.TorusLevels
