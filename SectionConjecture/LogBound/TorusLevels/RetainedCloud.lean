import SectionConjecture.LogBound.TorusLevels.RetainedRates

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
local instance retainedCloudLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance retainedCloudDigit : Digit := ⟨2, Nat.prime_two⟩
local instance retainedCloudArena : Arena.Facts := Arena.Facts.holds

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

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] in
/-- At one replica the chosen alternatives retain their whole ordinary
banks simultaneously on a single set in the cloud filter. -/
theorem retained_cloud {actual offsets} (h : c.CommonOnTail actual offsets)
    (j : ℕ) (lab : P.Label) (alt : Request (2 * f.π.a) d → a.plan.Active)
    {cloud : Filter ℕ} {raw : ℕ → ℕ} (hr : Tendsto raw cloud atTop)
    (obs : ∀ (ν : Request (2 * f.π.a) d) (τ : LogBound.Test) (hτ : τ ≠ .H),
      ∀ᶠ l₁ in cloud,
        let n := raw l₁
        let y := alt ν
        ∃ (D' : Design) (h' o' : ℕ) (A : Banks D' h' o'),
          D' = c.table.design n j ν y τ ∧ h' = c.counts.len n j ν y ∧
          o' = (a.plan.params i P).ordinary + (a.plan.params i P).privateDim ∧
          HEq A (actual n j ν y τ hτ lab) ∧
          A.Fits (P.two w₁.w) n j (a.plan.cutoff +
            Placements.fixedMargin (r.round.k i) c.η j / (units (P.two w₁.w) n j).R) a.plan.env) :
    ∀ᶠ l₁ in cloud, ∃ hn : c.counts.start j ≤ raw l₁,
      ∀ (ν : Request (2 * f.π.a) d) (τ : LogBound.Test) (hτ : τ ≠ .H),
        let y := alt ν
        c.Retained hn ν y τ (actual (raw l₁) j ν y τ hτ lab)
          (offsets j ν y τ lab).1 (offsets j ν y τ lab).2 := by
  have hall : ∀ᶠ l₁ in cloud, ∀ (ν : Request (2 * f.π.a) d) (τ : LogBound.Test)
      (hτ : τ ≠ .H) (hn : c.counts.start j ≤ raw l₁),
        c.Retained hn ν (alt ν) τ (actual (raw l₁) j ν (alt ν) τ hτ lab)
          (offsets j ν (alt ν) τ lab).1 (offsets j ν (alt ν) τ lab).2 := by
    refine Filter.eventually_all.2 fun ν => Filter.eventually_all.2 fun τ => ?_
    by_cases hτ : τ = .H
    · exact Filter.Eventually.of_forall fun _ hτ' => absurd hτ hτ'
    · filter_upwards [hr.eventually (c.retained_of_tail h j ν (alt ν) τ hτ lab),
        obs ν τ hτ] with l₁ hret hobs _ hn
      obtain ⟨D', h', o', A, eD, eh, eo, eA, fit⟩ := hobs
      subst eo
      exact hret hn (OperandSheets.Banks.Fits.of_heq eD eh eA fit)
  filter_upwards [hr.eventually (eventually_ge_atTop (c.counts.start j)), hall]
    with l₁ hn hl
  exact ⟨hn, fun ν τ hτ => hl ν τ hτ hn⟩

end DirectCommon
end PreparedPlan
end
end SectionConjecture.LogBound.TorusLevels
