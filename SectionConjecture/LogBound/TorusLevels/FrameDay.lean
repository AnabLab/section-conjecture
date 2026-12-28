import SectionConjecture.LogBound.CatalogueLevels.NominatedFrame
import SectionConjecture.LogBound.TorusLevels.RegisteredTrial
import SectionConjecture.LogBound.TorusLevels.FramedPackets

/-!
# Matched trials on the nominated frame

Trchoice 348–425 and trsync 100–164. Use the multiplicities and the
order of the issued frame, one alternative for all five tests, and
the same labelled products and shifts for both centres. The target
is the last existential of `PriceSequence.ReservedExperiment`.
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
local instance frameDayLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance frameDayDigit : Digit := ⟨2, Nat.prime_two⟩
local instance frameDayArena : Arena.Facts := Arena.Facts.holds

variable {O : ℕ → Opens D} {w : ∀ j, Working (O j)}

open JointInputs Flags Realization RetainedTests CalibratedSides ChosenModes

open PhysicalLayer
attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric

namespace GateSequence
open PriceSequence

variable {ha : r.Affine} {z₀ : Regime}
  {E₁ : Type} [CommRing E₁] [Nontrivial E₁] {lifts : ℕ+}
  (b₀ : Framed r E B t d Y H w z₀ E₁ lifts) (φ : b₀.issue.PhysicalMatching L hv place pair he)

variable (q : Selected (b₀.issue.priced L hv place pair he (b₀.issue.toMatching φ)).data) {sel : ℕ → ℕ → ℕ → ℕ}
  (u₀ : ((design ha q.costs z₀).plan.experiments sel).s.Schedule)
  (M : ∀ i, (b₀.issue.priced L hv place pair he (b₀.issue.toMatching φ)).modesAt q u₀ i)
  {N l₀ : ℕ} (y : PhysicalLayer u₀ N l₀)
  {W : MarkedWires.Systems} {width δ Bc : ℝ} {t₀ : ℕ}
  {fr : JointPlan.Frame W.shape (2 * f.π.a) d}

variable (book : ∀ i, (b₀.issue.priced L hv place pair he (b₀.issue.toMatching φ)).Receipt q u₀ i (M i))
  (mode : ℕ → ℕ)
  (refineAtIndex : ∀ i, Request (2 * f.π.a) d →
    Fin ((b₀.issue.priced L hv place pair he (b₀.issue.toMatching φ)).plans (u₀.depth (i + 2))).extra)
  {Z : Type}

local notation "keys" => termsAt (b₀.issue.priced L hv place pair he (b₀.issue.toMatching φ))
  (b₀.issue.registers φ) q u₀ M book
open scoped Classical

variable (raw : Tags (b₀.issue.priced L hv place pair he (b₀.issue.toMatching φ)) (b₀.issue.registers φ) q u₀ M book Z)

open HodgeBounds HodgeBounds.DiagramBounds
open OAI.AlgebraicGeometry.ZilberPink
open scoped Grid Alphabet

local instance : InterpolationSystem := recovery.sky
local instance : GlobalRecentering := GlobalRecentering.holds
attribute [local instance] Wires.mainA Wires.mainB Wires.arcA Wires.arcB

variable {a₁ s₁ : ℝ} {ready : ℕ → ℚ → ℚ → ℕ → Prop}
  (v : (Register.retained u₀ r.round).RetainedPair r.window.toBand y.L ready a₁ s₁)
  {A₁ : Z → Type} [∀ j, Fintype (A₁ j)] {ι : ∀ j, A₁ j → Type} [∀ j b, Finite (ι j b)]
  {J H₁ : ℝ} {η : ℕ → ℝ} {size : Z → ℕ}

open ProbeProducts BoundaryCosts
variable {P₀ : ℕ} {C A₀ : ∀ i, fr.Γ i → LongBlocks W} {R₀ : ℕ}
  (frame : y.NominatedFrame fr P₀ width (fun i => (v.σ i : ℝ)) R₀ C A₀)
  (hd : 0 < δ) (cap : JointPlan.Frame.sourceCap W.shape width r.window.lambda₀ t₀ ≤ Bc)

local notation "g₀" => b₀.issue.priced L hv place pair he (b₀.issue.toMatching φ)
local notation "tabs" => b₀.issue.registers φ
local notation "rq" => Request (2 * f.π.a) d
local notation "slope" => fun i => (v.σ i : ℝ)
local notation "D₂" => fr.labelled y.g slope (Register.square u₀ r.round)
  frame.room frame.ranged width r.window.lambda₀ t₀
local notation "ordinary₀" =>
  Displays.labelled _ _ _ _ _ frame.room frame.ranged frame.display hd cap
local notation "layout₀" => Layout g₀ tabs q u₀ M book v.α v.σ mode refineAtIndex raw fr.Γ
local notation "address₀" => slot g₀ tabs q u₀ M book v.α v.σ mode refineAtIndex fr.Γ
local notation "data₀" => SlotData v width δ Bc P₀ C A₀ ι J H₁ η size

set_option maxHeartbeats 400000 in
/-- Choose the marked orders from this receipt before the replica filter.
At an issued position the actual raw tag is available when supplying the
slot. The same alternatives and positions then enter the trial. -/
theorem Framed.registered_frame [Nonempty Z] (hz : 1 - r.window.δ / 2 ≤ z₀.βmax)
    (issued : ∀ i, (g₀).Issued q u₀ i (M i))
    (hl : ∀ i, (lifts : ℕ) = Fintype.card (fr.Γ i))
    {common arc : ℕ → ℚ → ℚ → ℕ → Prop}
    (paired : ∀ᶠ i in y.L.toFilter,
      (g₀).PairedAt q u₀ M common arc i (v.α i) (v.σ i) (mode i))
    (hr : y.g.Readings (Register.retained u₀ r.round) r.window.toBand W.shape
      (2 * f.π.a) d R₀ t₀ width r.window.lambda₀ slope)
    (hh : Ranks.Hodge (2 * f.π.a) d R₀)
    (supply : ∀ (n : ℕ → rq → Bool → ℕ+)
        (entry : ∀ i ν (j : Test), fr.Γ i → Fin (n i ν (decide (j = .H))) → Z),
      (∀ᶠ i in y.L.toFilter, ∃ alt, layout₀ n entry i alt) →
      ∃ good : ∀ i, (rq → ((g₀).plans (u₀.depth (i + 2))).Active) →
          ∀ ν j x b, data₀ entry i ν j x b → Prop,
        (∀ᶠ i in y.L.toFilter, ∀ alt (order : layout₀ n entry i alt),
          ∀ ν j (l : Fin ((keys i).marks 0 ν (alt ν))),
            let z := address₀ order.choose ν j 0 l
            entry i ν j z.1 z.2 = raw i ν (alt ν) j l →
            ∃ t, good i alt ν j z.1 z.2 t) ∧
        ∀ R : JointReading D₂ δ Bc n (fun i _ _ => v.σ i),
          ∀ᶠ i in y.L.toFilter, ∀ (hi : i ∈ R.domain) alt, layout₀ n entry i alt →
            ∀ (hs : seedDomain (u := u₀) i) (he : NearSplit v D₂ P₀ C A₀ δ Bc i)
              (V : ∀ ν j x b, data₀ entry i ν j x b),
              R.planted i hi = movingPlant (h := ordinary₀) (hs := hs) (entry := entry)
                (fun ν j x b => (V ν j x b).link ordinary₀ hs he) →
              (∀ ν j x b, good i alt ν j x b (V ν j x b)) →
              TrialsAt b₀.issue φ q u₀ M y book v.σ R hi alt) :
    let K := (Register.retained u₀ r.round).k
    ∃ (F₀ : JointPlan.Frame W.shape (2 * f.π.a) d) (j : ℕ)
      (D₀ : F₀.LayerDistances (ThermalSamples.input u₀ y.V y.free) y.g
        width r.window.lambda₀ slope t₀)
      (n : ℕ → rq → Bool → ℕ+)
      (R : JointReading D₀ δ Bc n (fun i _ _ => v.σ i)),
      (∀ i x, F₀.law.weight i x = (Fintype.card (F₀.Γ i) : ℝ)⁻¹) ∧
      j + 1 ≤ N ∧
      D₀.common = F₀.commonProduct y.g j K slope width r.window.lambda₀ ∧
      D₀.arc = F₀.arcProduct y.g j K slope width r.window.lambda₀ ∧
      D₀.HasCentres K (Register.retained u₀ r.round).depth r.window.toBand R₀ ∧
      ∀ᶠ i in y.L.toFilter, ∃ hi : i ∈ R.domain,
        SameDay g₀ tabs q u₀ M y v.α v.σ mode n R i hi := by
  obtain ⟨n, entry, orders⟩ := issued_layout g₀ tabs q u₀ M y book (b₀.fibres φ)
    v.α v.σ mode refineAtIndex raw fr.Γ hl paired
  obtain ⟨good, pick, run⟩ := supply n entry orders
  have slots : ∀ᶠ i in y.L.toFilter, ∃ alt, ∃ order : layout₀ n entry i alt,
      ∀ ν j (l : Fin ((keys i).marks 0 ν (alt ν))),
        let z := address₀ order.choose ν j 0 l
        ∃ t, good i alt ν j z.1 z.2 t := by
    filter_upwards [orders, pick] with i ⟨alt, order⟩ useSlot
    refine ⟨alt, order, fun ν j l => useSlot alt order ν j l ?_⟩
    simp only [order.choose_spec, Prod.mk.eta, Equiv.symm_apply_apply]
  obtain ⟨R, days⟩ := registered_trials b₀.issue φ q u₀ M y book mode refineAtIndex raw v
    frame.room frame.ranged frame.display hd cap hz issued frame.full frame.reads
    good slots hr hh run
  exact ⟨fr, P₀, D₂, n, R, frame.law, frame.room, rfl, rfl, frame.centres t₀ D₂, days⟩

end GateSequence
end
end SectionConjecture.LogBound.TorusLevels
