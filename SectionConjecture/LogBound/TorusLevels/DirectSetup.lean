import SectionConjecture.LogBound.TorusLevels.DirectIssue
import SectionConjecture.LogBound.TorusLevels.ReservedExperiment

/-!
# A physical comparison for directly collected banks

Trsync 100–164. The actual costs and error axes are set before
selection. Each label of the chosen operand exposes those axes,
even when the pump order varies between jobs. This route retains
the original tariff and demand book.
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
local instance directSetupLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance directSetupDigit : Digit := ⟨2, Nat.prime_two⟩
local instance directSetupArena : Arena.Facts := Arena.Facts.holds

variable {O : ℕ → Opens D} {w : ∀ j, Working (O j)}

open JointInputs Flags Realization RetainedTests CalibratedSides ChosenModes

open PhysicalLayer
attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric

open SeedEstimates TorusSamples

section Errors
variable {K₀ : IntermediateField ℚ k} {I : Finset (PadicAlgCl p)} {R : ℕ}
  (Q : ArcInput (Reserved.points (Slots σ ρ f.π.a) τ) K₀ I R)

namespace GateSequence.DirectDesign

variable {z₀ : Regime} {U₁ : Type} [CommRing U₁] [IsDomain U₁] {lifts : ℕ+}
  {m₀ : ℕ} [Fintype σ] [Fintype ρ]
  (c₀ : RuleCharge (algebraMap k ℂ_[p] Q.rule.t.val))
  (v : DirectDesign r E B t d Y H w z₀ U₁ lifts (Slots σ ρ f.π.a) m₀ c₀.value)

/-- The two upper bounds used in packet specialization. One error exponent
and constant apply to every issued axis at all packets above their thresholds. -/
structure ErrorBounds (ε bound : ℝ) : Prop where
  positive : 0 < ε
  small : ε < 1
  window : ε < r.window.γ / 8
  power : ∀ j i, (v.lists j).plan.threshold ≤ i → bound ≤ (r.round.k i : ℝ) ^ ε
  depth : ∀ j i hi hw P C n l hn ν y e,
    ((v.entry j i hi hw P C).allocation n l hn ν y).axes.S (some e) ≤ bound * r.round.k i

variable {Q c₀ v} {ε bound : ℝ}

omit [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] in
/-- The original coordinate order, charged time and error envelope on
the unstruck H bank of an arbitrary issued label. -/
theorem ErrorBounds.at_label (b₀ : v.ErrorBounds Q c₀ ε bound)
    (j i : ℕ) (hi hw P C n l hn ν y ℓ) :
    let u := v.entry j i hi hw P C
    let a := u.allocation n l hn ν y
    let lead := (u.operands.main n l hn ν y .H ℓ).block
    let axis := fun e => (u.labels n l hn ν y ℓ).arc.order (.inl e)
    (∀ e, lead.e (axis e) = a.axes.e e ∧ lead.S (axis e) = a.axes.S e) ∧
    m₀ ∣ (lead.e (axis none) : ℕ) ∧
    lead.S (axis none) = c₀.value * (r.round.k i : ℝ) ^ (y.1.val.val.1 : ℝ) ∧
    ∀ e, lead.S (axis (some e)) ≤ bound * r.round.k i := by
  intro u a lead axis
  let A := (u.labels n l hn ν y ℓ).arc
  refine ⟨fun e => ⟨A.degree (.inl e), A.depth (.inl e)⟩, ?_, ?_, fun e => ?_⟩
  · have ht : lead.e (axis none) = a.axes.e none := A.degree (.inl none)
    rw [ht]
    exact a.divides
  · exact (A.depth (.inl none)).trans a.time
  · exact (A.depth (.inl (some e))).trans_le (b₀.depth j i hi hw P C n l hn ν y e)

end GateSequence.DirectDesign
end Errors

variable {K₀ : IntermediateField ℚ k} {I : Finset (PadicAlgCl p)} {R : ℕ}
  [Fintype σ] [Fintype ρ] {Q : ArcInput (Reserved.points (Slots σ ρ f.π.a) τ) K₀ I R}
  {S : MarkedWires.Shape} {width δ : ℝ} {t₀ R₀ : ℕ} {hδ : 0 < δ}
  {U₁ : Type} [CommRing U₁] [IsDomain U₁] {lifts : ℕ+} {m₀ : ℕ}

/-- The input to the physical and arithmetic comparisons. Fix the formats
before the reservation and issue the actual plans in its regime. The
placement and cost hypotheses are uniform in the original packet centres. -/
structure DirectSetup (r : Stages f C₁) (E : IntermediateField f.π.F ℂ_[p])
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
  design : GateSequence.DirectDesign r E B t d Y H w reservation.regime U₁ lifts
    (Slots σ ρ f.π.a) m₀ (ruleCharge Q).value
  exact_margin : ∀ j i hi hw P C, (design.entry j i hi hw P C).η = δ / 100
  errors : design.ErrorBounds Q (ruleCharge Q) ε bound

namespace DirectSetup

variable (u₁ : DirectSetup r E B t d Y H w S width t₀ hδ U₁ lifts Q m₀)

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

variable (bounds : u₁.formats.Bounds u₁.limits)
  (n : ∀ z, u₁.formats.F z → Type) [∀ z t, Fintype (n z t)]
  (sq : u₁.formats.ι = fun z t => n z t × n z t)

/-- The demand recipe, using the costs and mesh from this very setup. -/
def book (speed : ℕ → ℝ) :
    TourFormats.Orders u₁.reservation bounds u₁.tariff speed :=
  (TourFormats.orders u₁.reservation bounds u₁.tariff n sq speed).some

/-- The same matching, costs and physical gauges suffice for the
original conclusion. No unpriced receiver list is added. -/
theorem physical {ha : r.Affine} (φ : u₁.issued.PhysicalMatching L hv place pair he)
    (test : (u₁.issued.priced L hv place pair he (u₁.issued.toMatching φ)).ReservedExperiment
      (u₁.issued.registers φ) (u₁.book bounds n sq) S width R₀ t₀ δ u₁.Bc ha) :
    PhysicalPrograms ha E B t d place pair L hv he w S width R₀ t₀ hδ :=
  JointExperiment.physical (u₁.joint φ (PriceSequence.ReservedExperiment.same _ _ _ test))

end DirectSetup

end
end SectionConjecture.LogBound.TorusLevels
