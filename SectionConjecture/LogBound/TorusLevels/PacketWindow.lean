import SectionConjecture.LogBound.TorusLevels.RetainedWindows
import SectionConjecture.LogBound.TorusLevels.Receipt

/-!
# Keep the physical readings while returning to the issued table

For #2098 and #3672, trchoice 348–425. Open the receipt that supplied the
calendar and the selected alternative. Carry the exact sample, full readings,
thinning and cloud outcome to that level before constructing the menu.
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
local instance packetWindowLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance packetWindowDigit : Digit := ⟨2, Nat.prime_two⟩
local instance packetWindowArena : Arena.Facts := Arena.Facts.holds

variable {O : ℕ → Opens D} {w : ∀ j, Working (O j)}

open JointInputs Flags Realization RetainedTests CalibratedSides ChosenModes

open PhysicalLayer
attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric

namespace PriceSequence
variable {ha : r.Affine} {z₀ : Regime}
  (g : PriceSequence r E B t d place pair L hv he w) (tables : g.Registers z₀)

variable (q : Selected g.data) {sel : ℕ → ℕ → ℕ → ℕ}
  (u₀ : ((design ha q.costs z₀).plan.experiments sel).s.Schedule)
  (M : ∀ i, g.modesAt q u₀ i)
  {N l₀ : ℕ} (y : PhysicalLayer u₀ N l₀)
  {S : MarkedWires.Shape} {width δ Bc : ℝ} {R₀ t₀ : ℕ}
  {slope : ℕ → ℝ} {fr : JointPlan.Frame S (2 * f.π.a) d}
  {D₀ : fr.LayerDistances (ThermalSamples.input u₀ y.V y.free) y.g
    width r.window.lambda₀ slope t₀}

variable (book : ∀ i, g.Receipt q u₀ i (M i))
  (σ : ℕ → ℚ)
  {n : ℕ → Request (2 * f.π.a) d → Bool → ℕ+} {i : ℕ}
  {alt : Request (2 * f.π.a) d → (g.plans (u₀.depth (i + 2))).Active}

open Plant.Readings Schanuel.ThermalPrice
open scoped Classical
local notation "counts" => countsAt g tables q u₀ M book

local notation "cal" => calendarsAt g tables q u₀ M book

open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates BoundaryCosts
open OAI.AlgebraicGeometry.ZilberPink
open scoped Grid Alphabet

local instance : InterpolationSystem := recovery.sky
local instance : GlobalRecentering := GlobalRecentering.holds
attribute [local instance] Physical.mask_full BoundaryCosts.Sampling.full

variable {D₁ : fr.LayerDistances (ThermalSamples.input u₀ y.V y.free) y.g
    width r.window.lambda₀ (fun i => (σ i : ℝ)) t₀}
  (R : JointReading D₁ δ Bc n (fun i _ _ => (σ i : ℝ)))


local notation "day₀" => u₀.depth (i + 2)
local notation "idx₀" => q.lists.index (u₀.index (i + 2)) day₀
local notation "batch₀" => g.data day₀

set_option maxHeartbeats 400000 in
/-- At the issuing level use the actual full probes on the original sample.
The receipt fixes the counts even when there is another possible witness for issuance. -/
def OnPacket (hi : i ∈ R.domain)
    (alt : Request (2 * f.π.a) d → (g.plans day₀).Active)
    (V : Level r E B t d Y (batch₀).frame.plan idx₀)
    (thin₁ : ℕ → ℕ) (out : (V.stage.T.retain thin₁).experiment.Outcome) : Prop :=
  letI := (y.V i).c.fuel.regular
  letI := (y.V i).laws
  let K := (Register.schedule u₀ r.round).scale
  let η := δ / 100
  let mult := fun ν (j : Test) => n i ν (decide (j = .H))
  V = retained u₀ i → thin₁ = thin u₀ i → HEq out (result u₀ i) →
  ∀ {T : ∀ l, Thermal (VolumeComparison.tick ((thin₁ ∘ out.index) l))}
    (sam : ThermalSamples.Sample (((K i) ^ 2 : ℕ) : ℝ) out.cloud (thin₁ ∘ out.index) T)
    [sam.c.fuel.Policy] [Fact (FlagTests.FlagTemplateLaws sam.c.fuel.C)]
    {p₀ : Plant sam.c z₀ (Book.accuracy (allowance η Bc / 4 / 2)
      (5 * Request.count (2 * f.π.a) d)) (fr.Γ i) mult}
    (A : Plant.Readings sam p₀ (fun _ _ => (σ i : ℝ)) (D₁.fullProbe i) (allowance η Bc)),
    HEq sam (y.V i) → HEq A (R.readings i hi) →
    WindowComparison (Γ := fr.Γ) (i := i) (k := K) (a := sam) (u := out) (v := V.cloud.batch)
      (alt := alt) (len := fun m l => (counts i).len l m) A place V.reports
      (fr.presentation K width r.window.lambda₀)
      t₀ (fun m l ν j => (counts i).price l m ν (alt ν) j)
      (fun _ s => ∀ c, HEq (s.V c) (cal i (alt c.1).1))

local notation "live₀" => OnPacket g tables q u₀ M y book σ R

set_option maxHeartbeats 400000 in
/-- Reduce the actual retained comparison to the issued reports, keeping the
witness of the centres chosen before the replica. -/
theorem replay_windows (hi : i ∈ R.domain)
    (issued : g.Issued q u₀ i (M i))
    (step :
      let V := (batch₀).level idx₀ (book i).start (book i).accurate
        (retained u₀ i).pkt (book i).centres
      ∀ t₁ (out : (V.stage.T.retain t₁).experiment.Outcome), StrictMono t₁ →
        (∀ᶠ l in out.cloud, IsSquare (t₁ (out.index l) + 1)) →
        (batch₀).Matched V t₁ out (book i).centres → live₀ hi alt V t₁ out) :
    AtWindows g tables q u₀ M y book σ R hi alt := by
  let := (y.V i).c.fuel.regular
  let := (y.V i).laws
  have h := (book i).replay issued
    (R := fun V _ t₁ out => live₀ hi alt V t₁ out) step
  exact h rfl rfl HEq.rfl (y.V i) (R.readings i hi) HEq.rfl HEq.rfl

end PriceSequence
end
end SectionConjecture.LogBound.TorusLevels
