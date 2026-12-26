import SectionConjecture.LogBound.CatalogueLevels.CappedDisplays
import SectionConjecture.LogBound.TorusLevels.InstalledSequence

/-!
# Installing the readings at the prescribed cap

Trsync 100–164 and 179–186, Proof-PrescribedRows §§5–9. Choose the
ordinary products after the displays. Perform the native comparison
at these products with the full population estimate, using just the
cap fixed by the shape, width, margin and reading time.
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
local instance atSpeedLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance atSpeedDigit : Digit := ⟨2, Nat.prime_two⟩
local instance atSpeedArena : Arena.Facts := Arena.Facts.holds

variable {O : ℕ → Opens D} {w : ∀ j, Working (O j)}

open JointInputs

namespace PriceSequence

variable (g : PriceSequence r E B t d place pair L hv he w)
  (q : Selected g.data) {ha : r.Affine} {z₀ : Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  (u₀ : ((design ha q.costs z₀).plan.experiments sel).s.Schedule)
  {S : MarkedWires.Shape} {width δ : ℝ} {R₀ t₀ : ℕ}

attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric

open JointPlan MeasuredFlags

/-- Tests at a single retained exponent sequence. The cap and the native
regime are fixed beforehand. The frame precedes the choice of products. -/
def AtSpeed {N l₀ : ℕ} (y : PhysicalLayer u₀ N l₀)
    (S : MarkedWires.Shape) (width : ℝ) (R₀ t₀ : ℕ) (δ : ℝ) (slope : ℕ → ℝ) : Prop :=
    let ε := r.window.lambda₀
    let cap := JointPlan.Frame.distanceCap S width ε t₀
    let size := (Register.retained u₀ r.round).k
    let w₀ := (Register.schedule u₀ r.round).scale
    let grid := ThermalSamples.input u₀ y.V y.free
    ∃ frame : JointPlan.Frame S (2 * f.π.a) d, y.Displays frame width slope ∧
      ∀ P : ℕ, P + 1 ≤ N → frame.Displayed w₀ size P y.L.toFilter →
      frame.common.Room w₀ size P y.L.toFilter → frame.arc.Room w₀ size P y.L.toFilter →
      ∀ L₀ : frame.LayerDistances grid y.g width ε slope t₀,
      L₀.common = frame.commonProduct y.g P size slope width ε →
      L₀.arc = frame.arcProduct y.g P size slope width ε →
      ProbeReadings.OrdinaryRays frame grid width ε t₀
        L₀.rayF L₀.rayE L₀.rayGraph L₀.rayV L₀.rayH →
      L₀.HasCentres size (Register.retained u₀ r.round).depth r.window.toBand R₀ ∧
      ∀ᶠ i in y.L.toFilter, (∀ a j, L₀.distance i a j ^ 2 ≤ cap ^ 2) →
        (∀ ν : Request (2 * f.π.a) d,
          (∀ j a, a ∈ frame.good i →
            |L₀.fullProbe i ν j a - L₀.distance i a (Reference.probe ν j)| ≤
              PassiveWindows.allowance (δ / 100) cap / 2) ∧
          (∀ j a, |L₀.fullProbe i ν j a| ≤ cap)) →
        ∀ᶠ m in atTop, (u₀.result (i + 2)).success m →
          NativeReplica place (retained u₀ i).reports (thin u₀ i) (result u₀ i) m
            (frame.presentation w₀ width ε) w₀ t₀ frame.law frame.good L₀.distance i
            (δ / 100) cap z₀

/-- The late hypotheses see the original ordinary products and rays.
Their tolerance and cap are fixed even for observations on discarded
lifts. The mode, replica and cloud tails remain separate. -/
theorem installed_at_speed (M : ∀ j, g.modesAt q u₀ j) (hδ : 0 < δ)
    {N l₀ : ℕ} (y : PhysicalLayer u₀ N l₀) {E₀ : Set ℝ} {A₀ : ℝ → Set ℝ}
    {ready : ℕ → ℚ → ℚ → ℕ → Prop}
    (hE : E₀.Countable) (hA : ∀ s, (A₀ s).Countable)
    (hr : ∀ a s : ℚ, r.window.admits a s → ∀ m, ∀ᶠ i in y.L.toFilter, ready i a s m) :
    let ε := r.window.lambda₀
    let cap := JointPlan.Frame.distanceCap S width ε t₀
    (∀ s ∈ Active.interval r.window.toBand, s ∉ E₀ →
      ∀ a ∈ Set.Ioo r.window.lower r.window.upper, a ∉ A₀ s →
      ∀ v : (Register.retained u₀ r.round).RetainedPair r.window.toBand y.L
        (fun i a s m => g.Listed q u₀ i a s m ∧ ready i a s m) a s,
        let slope := fun i => (v.σ i : ℝ)
        y.g.Readings (Register.retained u₀ r.round) r.window.toBand S (2 * f.π.a) d R₀ t₀
          width ε slope →
        (∀ m ≥ 2, ∀ᶠ i in y.L.toFilter, (M i).Uses (v.α i) (v.σ i) m) →
        g.AtSpeed q u₀ y S width R₀ t₀ δ slope) →
      g.Installed q u₀ M S width R₀ t₀ δ cap := by
  intro ε cap h
  refine ⟨N, l₀, y, E₀, A₀, ready, hE, hA, hr, ?_⟩
  intro s hs hs₀ a ha ha₀ v hread huse
  obtain ⟨frame, hF, hl⟩ := h s hs hs₀ a ha ha₀ v hread huse
  obtain ⟨P, hp, hd, hm, harc, L₀, h₁, h₂, hc, ho, speed, _, hb⟩ := hF.capped t₀
  obtain ⟨hcentres, late⟩ := hl P hp hd hm harc L₀ h₁ h₂ ho
  refine ⟨frame, L₀, raySpeed S width ε t₀, hF, L₀.productCaps_of_all hc, speed, hcentres, ?_⟩
  exact ((hb δ hδ).and late).mono fun _ h => h.2 h.1.1 h.1.2

end PriceSequence

end
end SectionConjecture.LogBound.TorusLevels
