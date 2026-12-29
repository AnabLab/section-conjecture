import SectionConjecture.LogBound.TorusLevels.GateTrial
import SectionConjecture.LogBound.TorusLevels.RegisteredSlots
import SectionConjecture.LogBound.CatalogueLevels.LabelledCharts

/-!
# Read the issued trials at the original frame radius

For #2098, trchoice 348–425 and trsync 100–164. Use the two actual
blocks on the nominated frame and the preassigned reference charts.
The receiver test uses precisely the programs of the retained receipt.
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
local instance registeredTrialLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance registeredTrialDigit : Digit := ⟨2, Nat.prime_two⟩
local instance registeredTrialArena : Arena.Facts := Arena.Facts.holds

variable {O : ℕ → Opens D} {w : ∀ j, Working (O j)}

open JointInputs Flags Realization RetainedTests CalibratedSides ChosenModes

open PhysicalLayer
attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric

namespace GateSequence
open PriceSequence

variable {ha : r.Affine} {z₀ : Regime}
  (b : GateSequence r E B t d Y H w z₀) (φ : b.PhysicalMatching L hv place pair he)

variable (q : Selected (b.priced L hv place pair he (b.toMatching φ)).data) {sel : ℕ → ℕ → ℕ → ℕ}
  (u₀ : ((design ha q.costs z₀).plan.experiments sel).s.Schedule)
  (M : ∀ i, (b.priced L hv place pair he (b.toMatching φ)).modesAt q u₀ i)
  {N l₀ : ℕ} (y : PhysicalLayer u₀ N l₀)
  {W : MarkedWires.Systems} {width δ Bc : ℝ} {t₀ : ℕ}
  {fr : JointPlan.Frame W.shape (2 * f.π.a) d}

variable (book : ∀ i, (b.priced L hv place pair he (b.toMatching φ)).Receipt q u₀ i (M i))
  (mode : ℕ → ℕ)
  (refineAtIndex : ∀ i, Request (2 * f.π.a) d →
    Fin ((b.priced L hv place pair he (b.toMatching φ)).plans (u₀.depth (i + 2))).extra)
  {Z : Type}

local notation "keys" => termsAt (b.priced L hv place pair he (b.toMatching φ))
  (b.registers φ) q u₀ M book
open scoped Classical

variable (raw : Tags (b.priced L hv place pair he (b.toMatching φ)) (b.registers φ) q u₀ M book Z)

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
  {n : ℕ → Request (2 * f.π.a) d → Bool → ℕ+}
  {entry : ∀ i ν (j : Test), fr.Γ i → Fin (n i ν (decide (j = .H))) → Z}

open ProbeProducts BoundaryCosts

variable {P₀ : ℕ} {C A₀ : ∀ i, fr.Γ i → LongBlocks W}

local notation "layout₀" => Layout (b.priced L hv place pair he (b.toMatching φ))
  (b.registers φ) q u₀ M book v.α v.σ mode refineAtIndex raw fr.Γ n entry
local notation "address₀" => slot (b.priced L hv place pair he (b.toMatching φ))
  (b.registers φ) q u₀ M book v.α v.σ mode refineAtIndex fr.Γ
local notation "data₀" => SlotData v width δ Bc P₀ C A₀ ι J H₁ η size entry

variable (hP : P₀ + 1 ≤ N) (range₀ : fr.Ranged P₀ y.L)
  (display : y.Displays fr width (fun i => (v.σ i : ℝ)))
  (hd : 0 < δ) (cap : JointPlan.Frame.sourceCap W.shape width r.window.lambda₀ t₀ ≤ Bc)

local notation "g₀" => b.priced L hv place pair he (b.toMatching φ)
local notation "D₂" => fr.labelled y.g (fun i => (v.σ i : ℝ)) (Register.square u₀ r.round)
  hP range₀ width r.window.lambda₀ t₀
local notation "ordinary₀" => Displays.labelled _ _ _ _ _ hP range₀ display hd cap

set_option maxHeartbeats 400000 in
/-- Obtain the full reading and both signed tests of the issued menu,
at the original price and distance of each successful cell. -/
theorem registered_trials (hz : 1 - r.window.δ / 2 ≤ z₀.βmax)
    (issued : ∀ i, (g₀).Issued q u₀ i (M i))
    (hall : ∀ᶠ i in y.L.toFilter, fr.good i = Set.univ)
    (blocks : ∀ᶠ i in y.L.toFilter, ∀ x ∈ fr.good i,
      (C i x).Reads (fr.mainFlags i x) ∧ (A₀ i x).Reads (fr.arcFlags i x))
    (good : ∀ i, (Request (2 * f.π.a) d → ((g₀).plans (u₀.depth (i + 2))).Active) →
      ∀ ν j x b, data₀ i ν j x b → Prop)
    (pick : ∀ᶠ i in y.L.toFilter, ∃ alt, ∃ order : layout₀ i alt,
      ∀ ν j (l : Fin ((keys i).marks 0 ν (alt ν))),
        let z := address₀ order.choose ν j 0 l
        ∃ t, good i alt ν j z.1 z.2 t)
    {R₀ : ℕ} (hr : y.g.Readings (Register.retained u₀ r.round) r.window.toBand W.shape
      (2 * f.π.a) d R₀ t₀ width r.window.lambda₀ (fun i => (v.σ i : ℝ)))
    (hh : Ranks.Hodge (2 * f.π.a) d R₀)
    (run : ∀ R : JointReading (D₂) δ Bc n (fun i _ _ => v.σ i),
      ∀ᶠ i in y.L.toFilter, ∀ (hi : i ∈ R.domain) alt, layout₀ i alt →
        ∀ (hs : seedDomain (u := u₀) i) (he : NearSplit v (D₂) P₀ C A₀ δ Bc i)
          (V : ∀ ν j x b, data₀ i ν j x b),
          R.planted i hi = movingPlant (h := ordinary₀) (hs := hs) (entry := entry)
            (fun ν j x b => (V ν j x b).link (ordinary₀) hs he) →
          (∀ ν j x b, good i alt ν j x b (V ν j x b)) →
          TrialsAt b φ q u₀ M y book v.σ R hi alt) :
    ∃ R : JointReading (D₂) δ Bc n (fun i _ _ => v.σ i),
      ∀ᶠ i in y.L.toFilter, ∃ hi : i ∈ R.domain,
        SameDay (g₀) (b.registers φ) q u₀ M y v.α v.σ mode n R i hi := by
  have near : ∀ᶠ i in y.L.toFilter, NearSplit v (D₂) P₀ C A₀ δ Bc i :=
    (ordinary₀).nearSplit hh hr hP range₀ hall blocks
  refine registered_days (g₀) (b.registers φ) q u₀ M y book mode refineAtIndex raw v
    (ordinary₀) hz near good pick hr hh ?_
  intro R
  filter_upwards [run R] with i step hi alt order hs he V hsame hv
  exact trials_windows b φ q u₀ M y book v.σ R hi (issued i) (step hi alt order hs he V hsame hv)

end GateSequence
end
end SectionConjecture.LogBound.TorusLevels
