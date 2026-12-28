import SectionConjecture.LogBound.TorusLevels.IssuePrices
import SectionConjecture.LogBound.TorusLevels.IssuedReceiver
import SectionConjecture.LogBound.TorusLevels.JointExperiment

/-!
# The issued design at the physical prefix

Trchoice 348–425. The remaining existence goal is a setup with the original
preselected programs, frame identifications and wire estimates. Matching,
retention, and the comparisons at a successful sample belong after this choice.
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
local instance setupLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance setupDigit : Digit := ⟨2, Nat.prime_two⟩
local instance setupArena : Arena.Facts := Arena.Facts.holds

variable {O : ℕ → Opens D} {w : ∀ j, Working (O j)}

open JointInputs Flags Realization RetainedTests CalibratedSides ChosenModes

open PhysicalLayer
attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric

open SeedEstimates TorusSamples

variable {K₀ : IntermediateField ℚ k} {I : Finset (PadicAlgCl p)} {R : ℕ}
  [Fintype σ] [Fintype ρ] {Q : ArcInput (Reserved.points (Slots σ ρ f.π.a) τ) K₀ I R}
  {S : MarkedWires.Shape} {width δ : ℝ} {t₀ R₀ : ℕ} {hδ : 0 < δ}
  {U₁ : Type} [CommRing U₁] [IsDomain U₁] {lifts : ℕ+} {m₀ : ℕ}

/-- The input to the physical and arithmetic comparisons. Fix the formats
before the reservation and issue the actual plans in its regime. The
placement and cost hypotheses are uniform in the original packet centres. -/
structure IssueSetup (r : Stages f C₁) (E : IntermediateField f.π.F ℂ_[p])
    (B : Disk l.T ℂ_[p]) (t d : ℕ) (Y : Roof qbar Set.univ)
    (H : D.ListOnOpen z A.rate A.field A.exponent) (w : ∀ j, Working (O j))
    (S : MarkedWires.Shape) (width : ℝ) (t₀ : ℕ) (hδ : 0 < δ)
    (U₁ : Type) [CommRing U₁] [IsDomain U₁] (lifts : ℕ+)
    (Q : ArcInput (Reserved.points (Slots σ ρ f.π.a) τ) K₀ I R) (m₀ : ℕ) where
  formats : TourFormats
  Bc : ℝ
  cap : JointPlan.Frame.sourceCap S width r.window.lambda₀ t₀ ≤ Bc
  L : ℝ
  reservation : formats.Reservation (2 * f.π.a) d r.window.toBand hδ
    (JointPlan.Frame.sourceCap_nonneg.trans cap) L
  limits : WireLimits
  ε : ℝ
  bound : ℝ
  design : GateSequence.IssuedDesign r E B t d Y H w reservation.regime U₁ lifts
    (Slots σ ρ f.π.a) m₀ (ruleCharge Q).value
  errors : design.ErrorBounds Q (ruleCharge Q) ε bound

namespace IssueSetup

variable (u₁ : IssueSetup r E B t d Y H w S width t₀ hδ U₁ lifts Q m₀)

/-- The outer tariff is available without matching or selecting. -/
def tariff : u₁.limits.Tariff := u₁.limits.tariff

/-- The sequence to which all later receiver tests must refer. -/
abbrev issued : GateSequence r E B t d Y H w u₁.reservation.regime :=
  u₁.design.framed.issue

/-- Use the original prices and slots in the physical comparison.
The threshold is the one chosen with the full source cap. -/
theorem joint {ha : r.Affine} (φ : u₁.issued.PhysicalMatching L hv place pair he)
    (test : (u₁.issued.priced L hv place pair he (u₁.issued.toMatching φ)).SameExperiment
      (u₁.issued.registers φ) S width R₀ t₀ δ u₁.Bc ha) :
    JointExperiment ha E B t d place pair L hv he w S width R₀ t₀ hδ :=
  ⟨u₁.Bc, u₁.reservation.span, u₁.reservation.cusp, u₁.cap, u₁.reservation.hl,
    u₁.reservation.hc, u₁.issued, φ, test⟩

end IssueSetup

end
end SectionConjecture.LogBound.TorusLevels
