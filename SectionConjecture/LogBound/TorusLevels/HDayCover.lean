import SectionConjecture.LogBound.TorusLevels.HDayBelts
import SectionConjecture.LogBound.TorusLevels.DirectSlices
import SectionConjecture.LogBound.InternalSheets.RowControl

/-!
# The ordered trace covers the two registered banks

Trmean 190–268. Use the two given physical lists for every strike and order.
The energy bound may depend on the key, subject to the original envelope.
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
local instance coveredHDaysLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance coveredHDaysDigit : Digit := ⟨2, Nat.prime_two⟩
local instance coveredHDaysArena : Arena.Facts := Arena.Facts.holds

variable {O : ℕ → Opens D} {w : ∀ j, Working (O j)}

open JointInputs Flags Realization RetainedTests CalibratedSides ChosenModes

open PhysicalLayer
attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric

namespace PreparedPlan

open OperandLetters OperandSheets PricePlan JointPlan.Centres OperandCosts
open PriceChange.RoleSlots

variable {U : Opens D} {w₁ : Working U} {z₀ : Regime} (a : PreparedPlan r E B t w₁ z₀)

variable {a} {U₁ : Type} [CommRing U₁] [IsDomain U₁] {lifts : ℕ+}
  {hi : a.plan.threshold ≤ i} {P : Packet r E D B U.W t i w₁.w.q}

namespace DirectCommon

open OAI.Analysis.Harmonic OAI.NumberTheory.Transcendence
open PeriodBounds VolumeComparison Puiseux Groups
open Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Flags HodgeBounds.DiagramBounds BoundaryCosts HodgeBounds
open FinitePanels Schanuel.Pairing FullRows LeafLinks LeafPlacement LeafTemplates
open BoundaryCosts.Physical LeafGates ArchOutput
open scoped Alphabet Classical OAI.Analysis.Harmonic

local instance beltCoverDaySky : InterpolationSystem := recovery.sky
attribute [local instance] WindowErrors.Arch.nonzero
open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open ShearCalibration AnnularComparison
open Schanuel.ThermalPrice PriceChange PriceBounds
open scoped Grid

open SeedEstimates SeedEstimates.ArchSlice
open OperandSheets CostedLists PriceRows MarkedCatalogue
open OperandLetters PlacementMean RowLaws InternalSheets TraceCharts
open MovingGates SignedSamples Pivot

variable {Δ : Type} [Fintype Δ] {r₀ : ℕ} {charge : ℝ}

variable {B₀ : Type} [Fintype B₀] {ι₁ : B₀ → Type} [∀ z, Finite (ι₁ z)]
    {J₀ α₀ η' : ℝ} {v : Moving ι₁ (r.round.k i : ℝ) J₀ α₀} {η : ℝ}
    {s₀ : SeedEstimates.Program (r.round.k i : ℝ) η' J₀ α₀}
    {m₀ : ℕ} {M : Reg ℕ} {w₀ : ℕ} [NeZero w₀] {d₀ : ℕ → ℕ} [∀ i, NeZero (d₀ i)]
    {R₀ : Type} {m₁ m₂ : Menu} {hm : v.prep.meal.menu = m₁} {hm' : s₀.prep.meal.menu = m₂}
    {t₁ C₂ ζ : ℝ} {r₁ : R₀ → List ℝ}
    {fit : Fits (Sum.elim (pairSites (r.round.k i : ℝ) m₁ m₂) r₁) t₁}
    {F₀ : SignalTerms.Tree R₀} {q₂ : ℕ} {hc₂ : 0 < C₂} {K₂ : ℝ} {hz : 0 < ζ}
    {D₀ : DigitLayout (v.page η m₀) M (scalarPage s₀ m₀)
      (pairSites (r.round.k i : ℝ) m₁ m₂) r₁}
    {hw : (Reg.prod (v.page η m₀) (M.prod (scalarPage s₀ m₀))).Dyadic}

namespace HDay

attribute [local instance] GateBlock.fintype GateBlock.field GateBlock.number

set_option maxHeartbeats 400000 in
omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] [Fintype Δ] in
/-- Apply the ordered trace at the prescribed depth. The same compiled gates, cost
and two lists are used for all choices of the price. -/
theorem ofBelts_cover (a : PreparedPlan r E B t w₁ z₀) (hi : a.plan.threshold ≤ i)
    (P : Packet r E D B U.W t i w₁.w.q)
    (T₀ : Prescriptions (2 * f.π.a) d a.plan.Active) (η₀ : ℝ) (n j : ℕ)
    (ν : Request (2 * f.π.a) d) (y₀ : a.plan.Active)
    (b : BeltAxes Δ (a.plan.params i P).ordinary (a.plan.params i P).privateDim
      r₀ y₀.1.val.val.1 charge)
    (design : pairDesign fit F₀ q₂ hc₂ K₂ hz = (T₀.instructions 0).design n j ν y₀ .H)
    (lead inside : P.Label → BeltRows v η s₀ m₀ M w₀ d₀ hm hm' fit F₀ q₂ hc₂ K₂ hz D₀ hw
      n (a.plan.params i P)
      ((a.plan.issuedCounts P hi (a.calendar i hi) (T₀.instructions 0)).len n j ν y₀)
      (P.two w₁.w) j a.plan.cutoff (Placements.fixedMargin (r.round.k i) η₀ j) a.plan.env)
    (arc : ∀ ℓ, (lead ℓ).Position b y₀.1.exponent (Function.Embedding.refl _) shared)
    (common : ∀ ℓ, (inside ℓ).Position b y₀.1.exponent shared (Function.Embedding.refl _))
    (hη : 0 < η₀) (R : TraceRows.Region f.π.a)
    {c₀ rate Emax : ℝ} {count : ℕ} (hC : 0 < b.dep.delta.val) (hc : 0 < c₀)
    (hr : rowControl a.plan.env.F (rowRate count rate) ≤ Emax)
    (tr : ∀ {q₁ A₁ : ℝ} (dir : Bool)
      (gates : ArcGates w₁.w P (a.plan.params i P) n j
        ((a.plan.issuedCounts P hi (a.calendar i hi) (T₀.instructions 0)).len n j ν y₀)
        a.plan.cutoff q₁ A₁),
      (∀ ℓ, gates.first ℓ = (lead ℓ).compiled p
        (Placements.fixedMargin_pos hη (P.two w₁.w) j) dir) →
      (∀ ℓ, gates.second ℓ = (inside ℓ).compiled p
        (Placements.fixedMargin_pos hη (P.two w₁.w) j) dir) →
      ∀ price : ℝ, ∃ slots,
        Covered (R := Y) (w := w₁.w) (gates.lead price) (gates.internal price) slots R
          (b.dep.delta.val * r.round.k i) (c₀ * (r.round.k i : ℝ) ^ y₀.1.exponent)
          (TraceBounds.ofControl R hC hc (rowControl a.plan.env.F (rowRate count rate))).cost) :
    let day := ofBelts a hi P T₀ η₀ n j ν y₀ b design lead inside arc common
    BanksCover Y hη day.lead day.inside R hC hc Emax := by
  intro day q₁ A₁ dir gates ha hb price
  refine ⟨_, le_max_of_le_left (sq_nonneg _), hr, tr dir gates ?_ ?_ price⟩
  · exact fun ℓ => (ha ℓ).trans ((lead ℓ).atDesign_compiled design p _ dir)
  · exact fun ℓ => (hb ℓ).trans ((inside ℓ).atDesign_compiled design p _ dir)

end HDay
end DirectCommon
end PreparedPlan
end
end SectionConjecture.LogBound.TorusLevels
