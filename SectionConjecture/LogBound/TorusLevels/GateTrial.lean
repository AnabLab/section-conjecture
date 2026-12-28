import SectionConjecture.LogBound.TorusLevels.PacketWindow
import SectionConjecture.LogBound.TorusLevels.LiveTrial

/-!
# The registered trial at an issued level

Trchoice 348–425. Use the same entries as in the receipt for the scale,
law, matched query table, calendars, window counts and price functions.
The hypotheses concern the two unpadded comparisons before copying.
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
local instance gateTrialLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance gateTrialDigit : Digit := ⟨2, Nat.prime_two⟩
local instance gateTrialArena : Arena.Facts := Arena.Facts.holds

variable {O : ℕ → Opens D} {w : ∀ j, Working (O j)}

open JointInputs Flags Realization RetainedTests CalibratedSides ChosenModes

open PhysicalLayer
attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric

namespace GateSequence

variable {z₀ : Regime}
variable (b : GateSequence r E B t d Y H w z₀) (φ : b.PhysicalMatching L hv place pair he)
  (q : Selected (b.priced L hv place pair he (b.toMatching φ)).data)
  {ha : r.Affine} {sel : ℕ → ℕ → ℕ → ℕ}
  (u₀ : ((design ha q.costs z₀).plan.experiments sel).s.Schedule)

open PriceSequence MarkedWindows

variable (M : ∀ i, (b.priced L hv place pair he (b.toMatching φ)).modesAt q u₀ i)
  {N l₀ : ℕ} (y : PhysicalLayer u₀ N l₀)
  {S : MarkedWires.Shape} {width δ Bc : ℝ} {R₀ t₀ : ℕ}
  {fr : JointPlan.Frame S (2 * f.π.a) d}

variable (book : ∀ i, (b.priced L hv place pair he (b.toMatching φ)).Receipt q u₀ i (M i))
  (σ : ℕ → ℚ)
  {n : ℕ → Request (2 * f.π.a) d → Bool → ℕ+} {i : ℕ}
  {alt : Request (2 * f.π.a) d →
    ((b.priced L hv place pair he (b.toMatching φ)).plans (u₀.depth (i + 2))).Active}

open Plant.Readings Schanuel.ThermalPrice
open scoped Classical

open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates BoundaryCosts
open OAI.AlgebraicGeometry.ZilberPink
open scoped Grid Alphabet

local instance : InterpolationSystem := recovery.sky
local instance : GlobalRecentering := GlobalRecentering.holds
attribute [local instance] Physical.mask_full BoundaryCosts.Sampling.full

variable {D₁ : fr.LayerDistances (ThermalSamples.input u₀ y.V y.free) y.g
    width r.window.lambda₀ (fun i => (σ i : ℝ)) t₀}
  (R : JointReading D₁ δ Bc n (fun i _ _ => (σ i : ℝ)))

set_option maxHeartbeats 400000 in
/-- On the packet retained at this index fix the original charges, roots,
matched reports and the full reading before asking for the two trials. -/
def TrialsAt (hi : i ∈ R.domain)
    (alt : Request (2 * f.π.a) d →
      ((b.priced L hv place pair he (b.toMatching φ)).plans (u₀.depth (i + 2))).Active) : Prop :=
  let P := (retained u₀ i).pkt
  let C := (book i).centres
  let _ := place.valuation
  let d₀ := u₀.depth (i + 2)
  let idx := q.lists.index (u₀.index (i + 2)) d₀
  let dn := (b.priced L hv place pair he (b.toMatching φ)).data d₀
  let a₁ := b.entries d₀ idx (book i).start (book i).accurate P C
  let x := a₁.programs
  let c := (baseLevel (dn.base idx P C).level C dn.order pair).cloud
  let hr := (x.priced L hv place pair he C).loss
  let V₀ : Level r E B t d Y dn.frame.plan idx :=
    ⟨P, dn.params idx P, augmented c (x.rows.series place.phases),
      ((x.rows.table place.phases c hr).matched
        (Prescribed.matching hr (x.padded
          (φ d₀ idx (book i).start (book i).accurate P C)))).reports⟩
  ∀ thin₁ (out : (V₀.stage.T.retain thin₁).experiment.Outcome)
    (hm : StrictMono thin₁) (hsq : ∀ᶠ l in out.cloud, IsSquare (thin₁ (out.index l) + 1)),
  dn.Matched V₀ thin₁ out C →
  letI := (y.V i).c.fuel.regular
  letI := (y.V i).laws
  let K := (Register.schedule u₀ r.round).scale
  let η := δ / 100
  let mult := fun ν (j : Test) => n i ν (decide (j = .H))
  V₀ = retained u₀ i → thin₁ = thin u₀ i → HEq out (result u₀ i) →
  ∀ {T : ∀ l, Thermal (VolumeComparison.tick ((thin₁ ∘ out.index) l))}
    (sam : ThermalSamples.Sample (((K i) ^ 2 : ℕ) : ℝ) out.cloud (thin₁ ∘ out.index) T)
    [sam.c.fuel.Policy] [Fact (FlagTests.FlagTemplateLaws sam.c.fuel.C)]
    {p₀ : Plant sam.c z₀ (Book.accuracy (allowance η Bc / 4 / 2)
      (5 * Request.count (2 * f.π.a) d)) (fr.Γ i) mult}
    (A : Plant.Readings sam p₀ (fun _ _ => (σ i : ℝ)) (D₁.fullProbe i) (allowance η Bc)),
    HEq sam (y.V i) → HEq A (R.readings i hi) →
    ∃ (I : Request (2 * f.π.a) d → LogBound.Test → Type) (tails : ∀ ν z, I ν z → Volume.Decay)
      (hη : 0 < η) (herr : (b.lists d₀).plan.error = η ^ 2 / 12)
      (ht : ∀ ν z t, (tails ν z t).start ≤ (b.lists d₀).plan.cutoff ∧
        (tails ν z t).bound (b.lists d₀).plan.cutoff ^ 2 ≤ 2 * (b.lists d₀).plan.error),
      PreparedPlan.Entries.LiveTrial a₁ (hr := hr) (κ := K) (i₀ := i) (Γ := fr.Γ) (u := out)
        hm hsq alt I tails hη herr ht (φ d₀ idx (book i).start (book i).accurate P C)
        A (fr.presentation K width r.window.lambda₀) t₀
        (fun _ s => ∀ c, HEq (s.V c)
          (calendarsAt (b.priced L hv place pair he (b.toMatching φ))
            (b.registers φ) q u₀ M book i (alt c.1).1))

set_option maxHeartbeats 400000 in
/-- The counts and the clock from the original receipt are exactly those of
the physical table on which the marked phase comparison is proved. -/
theorem trials_windows (hi : i ∈ R.domain)
    (issued : (b.priced L hv place pair he (b.toMatching φ)).Issued q u₀ i (M i))
    (live : TrialsAt b φ q u₀ M y book σ R hi alt) :
    AtWindows (b.priced L hv place pair he (b.toMatching φ)) (b.registers φ)
      q u₀ M y book σ R hi alt := by
  let := place.valuation
  refine replay_windows (b.priced L hv place pair he (b.toMatching φ)) (b.registers φ)
    q u₀ M y book σ R hi issued ?_
  intro V t₁ u₁ hm hsq hu
  unfold OnPacket
  intro K η mult eq et eu T sam _ _ p₀ A es ea
  obtain ⟨I, tails, hη, herr, ht, run⟩ := live t₁ u₁ hm hsq hu eq et eu sam A es ea
  exact PreparedPlan.Entries.LiveTrial.windows _ hm hsq alt I tails hη herr ht _ A _ _ _
    (congrArg (fun n : ℕ => (n : ℝ)) (RowAssembly.Lists.scale u₀ i)) run

end GateSequence
end
end SectionConjecture.LogBound.TorusLevels
