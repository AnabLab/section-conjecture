import SectionConjecture.LogBound.CatalogueLevels.PlantedReplica
import SectionConjecture.LogBound.CatalogueLevels.JointReading
import SectionConjecture.LogBound.CatalogueLevels.JointLayer
import SectionConjecture.LogBound.TorusLevels.ModeInstallation
import SectionConjecture.LogBound.TorusLevels.UniformDepths

/-!
# Supported thermal prices at the retained mode

Section 23.8 and Proof-PrescribedRows §§3–5. On each selected
schedule choose both price series at once. The grid always uses
the original series. The supported companion at every index is
available before setting the two exclusions and passing to a
common growing mode for the paired comparisons.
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
local instance supportedLayerLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance supportedLayerDigit : Digit := ⟨2, Nat.prime_two⟩
local instance supportedLayerArena : Arena.Facts := Arena.Facts.holds

variable {O : ℕ → Opens D} {w : ∀ j, Working (O j)}

open JointInputs

namespace PriceSequence

variable (g : PriceSequence r E B t d place pair L hv he w)
  (q : Selected g.data) {ha : r.Affine} {z₀ : Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  (u₀ : ((design ha q.costs z₀).plan.experiments sel).s.Schedule)
  {S : MarkedWires.Shape} {width δ : ℝ} {R₀ t₀ : ℕ}

attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric

open JointPlan MeasuredFlags

variable {N l₀ : ℕ} (y : PhysicalLayer u₀ N l₀)

open OAI.NumberTheory.Transcendence.Schanuel
open Schanuel.ThermalPrice
open HodgeBounds HodgeBounds.DiagramBounds

/-- Keep the seed array fixed through the replica tail. The price
accuracy and the five tests are read on this one array at the actual
ordinary products. The chart signal is taken three levels above the
replica index. Success and both arithmetic lists stay at the index. -/
theorem physicalChecks_of_planted (hδ : 0 < δ)
    (frame : JointPlan.Frame S (2 * f.π.a) d) (slope : ℕ → ℝ) :
    let ε := r.window.lambda₀
    let cap := JointPlan.Frame.distanceCap S width ε t₀
    let size := (Register.retained u₀ r.round).k
    let w₀ := (Register.schedule u₀ r.round).scale
    let grid := ThermalSamples.input u₀ y.V y.free
    (∀ P : ℕ, P + 1 ≤ N → frame.Displayed w₀ size P y.L.toFilter →
      frame.common.Room w₀ size P y.L.toFilter → frame.arc.Room w₀ size P y.L.toFilter →
      ∀ L₀ : frame.LayerDistances grid y.g width ε slope t₀,
      L₀.common = frame.commonProduct y.g P size slope width ε →
      L₀.arc = frame.arcProduct y.g P size slope width ε →
      ∀ ho : ProbeReadings.OrdinaryRays frame grid width ε t₀
        L₀.rayF L₀.rayE L₀.rayGraph L₀.rayV L₀.rayH,
      ∀ᶠ i in y.L.toFilter, (∀ a j, L₀.distance i a j ^ 2 ≤ cap ^ 2) →
        (∀ ν j a, |L₀.fullProbe i ν j a| ≤ cap) →
        letI := (y.V i).c.fuel.regular
        letI := (y.V i).laws
        ∃ (n : Request (2 * f.π.a) d → Test → ℕ+)
          (e : Request (2 * f.π.a) d → Test → ℝ) (A : PhysicalLayer.Planted L₀ δ cap i n e)
          (Y₀ : ℕ → Type) (fy : ∀ m, Fintype (Y₀ m))
          (len : ℕ → ∀ m, Request (2 * f.π.a) d → Y₀ m → ℕ)
          (extra : (fest A.1.I A.1.M).Cast → Prop),
          letI := fy
          Plant.Readings.Compare (Γ := frame.Γ) (i := i) (k := w₀) (σ := δ / 100) (B := cap)
            (A.readings hδ JointPlan.Frame.distanceCap_nonneg ho)
            place (retained u₀ i).reports (frame.presentation w₀ width ε) t₀ len extra) →
      g.PhysicalChecks q u₀ y frame width t₀ δ slope := by
  intro ε cap size w₀ grid h
  intro P hp hd hc ha L₀ hm ha' ho
  filter_upwards [h P hp hd hc ha L₀ hm ha' ho] with i hi hx hb
  let := (y.V i).c.fuel.regular
  let := (y.V i).laws
  obtain ⟨n, e, A, Y₀, fY, len, extra, compare⟩ := hi hx hb
  exact Plant.Readings.eventually_physical
    (A.readings hδ JointPlan.Frame.distanceCap_nonneg ho)
    place (retained u₀ i).reports (frame.presentation w₀ width ε) t₀ len compare

end PriceSequence

namespace PhysicalPrograms

open OAI.AlgebraicGeometry.ZilberPink
open JointInputs Flags Realization RetainedTests CalibratedSides ChosenModes

variable {S : MarkedWires.Shape} {width δ : ℝ} {R₀ t₀ : ℕ} {ha : r.Affine}

/-- The original schedule and every comparison on its companion
share the same thinning and cloud at a successful replica.
The mode precedes the replica and the subsequent receiver choices. -/
theorem onRegime_of_supported {z₀ : Regime} (hδ : 0 < δ)
    (b : GateSequence r E B t d Y H w z₀) (φ : b.PhysicalMatching L hv place pair he) :
    let g := b.priced L hv place pair he (b.toMatching φ)
    (∀ q : Selected g.data, ∀ sel, (design ha q.costs z₀).plan.Selected sel →
      ∀ u₀ : ((design ha q.costs z₀).plan.experiments sel).s.Schedule,
      ∀ M : ∀ j, g.modesAt q u₀ j, (∀ j, g.Issued q u₀ j (M j)) →
      ∃ N l₀ : ℕ, 1 ≤ N ∧
      ∀ y : PhysicalLayer u₀ N l₀, (∀ j, Companion Y (y.V j)) →
      ∃ (E₀ : Set ℝ) (A₀ : ℝ → Set ℝ) (common arc : ℕ → ℚ → ℚ → ℕ → Prop),
      E₀.Countable ∧ (∀ s, (A₀ s).Countable) ∧
      (∀ a s : ℚ, r.window.admits a s → ∀ n ≥ 2, ∀ᶠ i in y.L.toFilter, common i a s n) ∧
      (∀ a s : ℚ, r.window.admits a s → ∀ n ≥ 2, ∀ᶠ i in y.L.toFilter, arc i a s n) ∧
      ∀ s ∈ Active.interval r.window.toBand, s ∉ E₀ →
      ∀ a ∈ Set.Ioo r.window.lower r.window.upper, a ∉ A₀ s →
      ∀ v : (Register.retained u₀ r.round).RetainedPair r.window.toBand y.L
        (fun i a s m => g.Listed q u₀ i a s m ∧ PairedReady common arc i a s m) a s,
        y.g.Readings (Register.retained u₀ r.round) r.window.toBand S (2 * f.π.a) d R₀ t₀
          width r.window.lambda₀ (fun i => (v.σ i : ℝ)) →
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
        g.AtSpeed q u₀ y S width R₀ t₀ δ (fun i => (v.σ i : ℝ))) →
      OnRegime ha E B t d place pair L hv he w S width R₀ t₀ δ z₀ := by
  intro g work
  refine ⟨b, φ, ?_⟩
  intro g₀ q sel hs u₀ M hi
  obtain ⟨N, l₀, hn, use⟩ := work q sel hs u₀ M hi
  obtain ⟨y, _, ⟨prices⟩⟩ :=
    physical_layer_joint u₀ (TorusLevels.tested (P := g.data) q) hs hn l₀
  obtain ⟨E₀, A₀, common, arc, hE, hA, hc, ha', h⟩ := use y prices
  exact g.installed_at_paired_speed q u₀ M y common arc hδ hE hA hc ha' h

end PhysicalPrograms
end
end SectionConjecture.LogBound.TorusLevels
