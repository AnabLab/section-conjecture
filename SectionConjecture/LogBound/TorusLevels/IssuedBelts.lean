import SectionConjecture.LogBound.TorusLevels.HDayBelts
import SectionConjecture.LogBound.PriceChange.ReferenceH
import SectionConjecture.LogBound.TorusLevels.ArcOrder

/-!
# The two H belts before passage to the fitted banks

Keep both actual lists over a single moving and scalar preparation. An
occurrence belongs to the order on its own list. The prescribed design
and both positions determine the H day without a new choice of program.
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
attribute [local instance] actualHDaysLaws

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

attribute [local instance] actualHDaysDigit
attribute [local instance] actualHDaysArena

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

attribute [local instance] actualHDaysSky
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

/-- Both banks use one pair of prepared programs. Keep their rows before
the reindexing of the design, since a compiled bank alone forgets the
ticket that gave an entry. -/
structure IssuedBelts (a : PreparedPlan r E B t w₁ z₀) (hi : a.plan.threshold ≤ i)
    (P : Packet r E D B U.W t i w₁.w.q)
    (T₀ : Prescriptions (2 * f.π.a) d a.plan.Active) (η₀ : ℝ)
    (Δ : Type) [Fintype Δ] (r₀ : ℕ) (charge : ℝ) (n j : ℕ)
    (ν : Request (2 * f.π.a) d) (y₀ : a.plan.Active) where
  B₀ : Type
  [finiteB : Fintype B₀]
  ι₁ : B₀ → Type
  [finiteI : ∀ z, Finite (ι₁ z)]
  J₀ : ℝ
  α₀ : ℝ
  η : ℝ
  η' : ℝ
  v : Moving ι₁ (r.round.k i : ℝ) J₀ α₀
  s₀ : SeedEstimates.Program (r.round.k i : ℝ) η' J₀ α₀
  m₀ : ℕ
  M : Reg ℕ
  w₀ : ℕ
  [pos : NeZero w₀]
  d₀ : ℕ → ℕ
  [posD : ∀ i, NeZero (d₀ i)]
  R₀ : Type
  m₁ : Menu
  m₂ : Menu
  hm : v.prep.meal.menu = m₁
  hm' : s₀.prep.meal.menu = m₂
  t₁ : ℝ
  C₂ : ℝ
  ζ : ℝ
  r₁ : R₀ → List ℝ
  fit : Fits (Sum.elim (pairSites (r.round.k i : ℝ) m₁ m₂) r₁) t₁
  F₀ : SignalTerms.Tree R₀
  q₂ : ℕ
  hc₂ : 0 < C₂
  K₂ : ℝ
  hz : 0 < ζ
  D₀ : DigitLayout (v.page η m₀) M (scalarPage s₀ m₀)
    (pairSites (r.round.k i : ℝ) m₁ m₂) r₁
  hw : (Reg.prod (v.page η m₀) (M.prod (scalarPage s₀ m₀))).Dyadic
  axes : BeltAxes Δ (a.plan.params i P).ordinary (a.plan.params i P).privateDim
    r₀ y₀.1.val.val.1 charge
  design : pairDesign fit F₀ q₂ hc₂ K₂ hz = (T₀.instructions 0).design n j ν y₀ .H
  lead : P.Label → BeltRows v η s₀ m₀ M w₀ d₀ hm hm' fit F₀ q₂ hc₂ K₂ hz D₀ hw
      n (a.plan.params i P)
      ((a.plan.issuedCounts P hi (a.calendar i hi) (T₀.instructions 0)).len n j ν y₀)
      (P.two w₁.w) j a.plan.cutoff (Placements.fixedMargin (r.round.k i) η₀ j) a.plan.env
  inside : P.Label → BeltRows v η s₀ m₀ M w₀ d₀ hm hm' fit F₀ q₂ hc₂ K₂ hz D₀ hw
      n (a.plan.params i P)
      ((a.plan.issuedCounts P hi (a.calendar i hi) (T₀.instructions 0)).len n j ν y₀)
      (P.two w₁.w) j a.plan.cutoff (Placements.fixedMargin (r.round.k i) η₀ j) a.plan.env
  arc : ∀ ℓ, (lead ℓ).Position axes y₀.1.exponent (Function.Embedding.refl _) shared
  common : ∀ ℓ, (inside ℓ).Position axes y₀.1.exponent shared (Function.Embedding.refl _)

attribute [instance] IssuedBelts.finiteB IssuedBelts.finiteI IssuedBelts.pos IssuedBelts.posD

namespace IssuedBelts

variable {T₀ : Prescriptions (2 * f.π.a) d a.plan.Active} {η₀ : ℝ} {n j : ℕ}
    {ν : Request (2 * f.π.a) d} {y₀ : a.plan.Active}
    (b : IssuedBelts a hi P T₀ η₀ Δ r₀ charge n j ν y₀)

/-- Fit exactly the registered rows to the table of this day. -/
def day : HDay a hi P T₀ η₀ Δ r₀ charge n j ν y₀ :=
  HDay.ofBelts a hi P T₀ η₀ n j ν y₀ b.axes b.design b.lead b.inside b.arc b.common

/-- The ledger and the prepared table of each occurrence, on both sides. -/
structure Registered {Sd : Type} {hall : Sd → MarkedSystems.Hall}
    (frames : ∀ t, MarkedCharts.SeedFrames (hall t)) (levels : Sd → ℕ) where
  arc : ∀ ℓ x, HRead.Registered frames levels (v := b.v) (Y := (b.lead ℓ).Y)
    ⟨(b.lead ℓ).p x, (b.lead ℓ).b x⟩
  common : ∀ ℓ x, HRead.Registered frames levels (v := b.v) (Y := (b.inside ℓ).Y)
    ⟨(b.inside ℓ).p x, (b.inside ℓ).b x⟩

section
variable {Sd : Type} {hall : Sd → MarkedSystems.Hall}
  {frames : ∀ t, MarkedCharts.SeedFrames (hall t)} {levels : Sd → ℕ}
  {count : ℕ} {Ω : Type*} {b}

set_option maxHeartbeats 400000 in
/-- Attach the retained seats to the original lead list, before selecting
a measured pair. At a packet the index is the inverse of the arc order
of the receipt, after identifying the number of marks. -/
def Registered.atArc (reg : b.Registered frames levels) (ℓ : P.Label)
    (units : (b.lead ℓ).A →
      Air (b.lead ℓ).Y (b.lead ℓ).L (b.M n × scalarPage b.s₀ b.m₀ n))
    (ρ : (b.lead ℓ).A → Equiv.Perm b.v.Y) (index : Fin count ≃ (b.lead ℓ).A)
    (he : (b.lead ℓ).depth ∘ (b.lead ℓ).ξ = b.s₀.ℓ.e)
    (hs : (b.lead ℓ).S ∘ (b.lead ℓ).ξ = b.s₀.ℓ.S)
    (seat : Fin count → Ω) :
    ArcOrder frames levels (r.round.k i : ℝ) b.J₀ b.α₀ count Ω where
  issued := (b.lead ℓ).dayOrder units ρ index he hs
  belt := (b.lead ℓ).registeredRows units ρ index he hs (reg.arc ℓ)
  seat := seat

end

end IssuedBelts
end DirectCommon
end PreparedPlan
end
end SectionConjecture.LogBound.TorusLevels
