import SectionConjecture.LogBound.TorusLevels.DirectCommon

/-!
# The ordinary banks that were used in the registration

Trchoice 372 and trmean 190–222. Preserve the actual banks even on days
where the issue procedure can only return an idle bank. A reading of an
ordinary bank needs the retention proof for that day and that label.
-/

set_option autoImplicit false

noncomputable section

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
local instance ordinaryOriginLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance ordinaryOriginDigit : Digit := ⟨2, Nat.prime_two⟩
local instance ordinaryOriginArena : Arena.Facts := Arena.Facts.holds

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

variable (c : a.DirectCommon U₁ lifts i hi P d)


/-- Actual calendar banks and offsets used before any event is read. -/
structure Origin (ordinary : c.Ordinary) where
  actual : ∀ n j ν y τ, τ ≠ LogBound.Test.H → P.Label →
    Banks (c.table.design n j ν y τ) (c.counts.len n j ν y)
      ((a.plan.params i P).ordinary + (a.plan.params i P).privateDim)
  offsets : ℕ → Request (2 * f.π.a) d → a.plan.Active → LogBound.Test → P.Label → ℝ × ℝ
  hoff : ∀ j ν y τ ℓ, 0 ≤ (offsets j ν y τ ℓ).1 ∧ 0 ≤ (offsets j ν y τ ℓ).2
  installed : ordinary = c.ordinaryOf actual offsets hoff

end DirectCommon
end PreparedPlan

namespace GateSequence

open PreparedPlan

variable {z₀ : Regime} {U₁ : Type} [CommRing U₁] [IsDomain U₁] {lifts : ℕ+}
  {Δ : Type} [Fintype Δ] {r₀ : ℕ} {charge : ℝ}


variable {V₀ : IntermediateField ℚ qbar} [FiniteDimensional ℚ V₀]

/-- Keep these origins on the same choices that supply both H banks. -/
abbrev CommonDesign.Origins (design₀ :
    CommonDesign r E B t d Y H w z₀ U₁ lifts Δ r₀ charge V₀) :=
  ∀ j i hi hw P Ce,
    (design₀.common j i hi hw P Ce).Origin (design₀.ordinary j i hi hw P Ce)

end GateSequence
end
end SectionConjecture.LogBound.TorusLevels
end
