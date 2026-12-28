import SectionConjecture.LogBound.CatalogueLevels.ScalarDay
import SectionConjecture.LogBound.CatalogueLevels.SupportedRates
import SectionConjecture.LogBound.SeedEstimates.ScalarDemands
import SectionConjecture.LogBound.TorusLevels.ReservedExperiment

/-!
# A supported physical layer with both sets of bills paid

Trchoice 371–425 and trsync 112–131. The scalar bills are part of
the same reservation as the moving book. Specialize the scalar list
at the retained pair before choosing the common amplitude.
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
local instance paidTrialLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance paidTrialDigit : Digit := ⟨2, Nat.prime_two⟩
local instance paidTrialArena : Arena.Facts := Arena.Facts.holds

variable {O : ℕ → Opens D} {w : ∀ j, Working (O j)}

open JointInputs Flags Realization RetainedTests CalibratedSides ChosenModes

open PhysicalLayer
attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric

open SeedEstimates.ArchSlice

open SeedEstimates
namespace PriceSequence
variable {ha : r.Affine} {z₀ : Regime}
  (g : PriceSequence r E B t d place pair L hv he w) (tables : g.Registers z₀)

variable {v₀ : TourFormats} {r₀ : WireLimits} {tariff : r₀.Tariff}
  {h d₁ : ℕ} {b₁ : Scales.Band} {δ₁ B₁ L₁ : ℝ} {hδ₁ : 0 < δ₁} {hB₁ : 0 ≤ B₁}
  {res : v₀.Reservation h d₁ b₁ hδ₁ hB₁ L₁} {bounds : v₀.Bounds r₀}
  (book : ∀ speed, TourFormats.Orders res bounds tariff speed)


variable {s₀ : ScalarFormats} (p₀ : TourFormats.ScalarBills res s₀)
    {N rank : ℕ} (rates : GridInputs.CuspRates N rank)

/-- Costs on the original series and the supported companion.
The outer filter is fixed before forming the grid. The arm and
receiver use the exponents and signs of this same retained pair. -/
def PaidExperiment (S : MarkedWires.Shape) (width : ℝ) (R₀ t₀ : ℕ) (δ Bc : ℝ)
    (ha : r.Affine) : Prop :=
  ∀ q : Selected g.data, ∀ sel, (design ha q.costs z₀).plan.Selected sel →
    ∀ u₀ : ((design ha q.costs z₀).plan.experiments sel).s.Schedule,
    ∀ M : ∀ i, g.modesAt q u₀ i, (∀ i, g.Issued q u₀ i (M i)) →
    ∃ (l₀ : ℕ) (L₀ : Ultrafilter ℕ), L₀.toFilter ≤ atTop ∧
    ∀ (y : PhysicalLayer u₀ N l₀), y.L = L₀ → y.rates = rates.rates →
      (∀ i, Companion Y (y.V i)) →
      ∃ (E₀ : Set ℝ) (A₀ : ℝ → Set ℝ) (common arc : ℕ → ℚ → ℚ → ℕ → Prop),
      E₀.Countable ∧ (∀ s, (A₀ s).Countable) ∧
      (∀ a s : ℚ, r.window.admits a s → ∀ n ≥ 2, ∀ᶠ i in y.L.toFilter, common i a s n) ∧
      (∀ a s : ℚ, r.window.admits a s → ∀ n ≥ 2, ∀ᶠ i in y.L.toFilter, arc i a s n) ∧
      ∀ s ∈ Active.interval r.window.toBand, s ∉ E₀ →
      ∀ a ∈ Set.Ioo r.window.lower r.window.upper, a ∉ A₀ s →
      ∀ v : (Register.retained u₀ r.round).RetainedPair r.window.toBand y.L
        (fun i a s m => g.Listed q u₀ i a s m ∧ PairedReady common arc i a s m) a s,
        let slope := fun i => (v.σ i : ℝ)
        y.g.Readings (Register.retained u₀ r.round) r.window.toBand S (2 * f.π.a) d R₀ t₀
          width r.window.lambda₀ slope →
        ∃ (a₀ c₀ : ℝ) (ha₀ : 0 ≤ a₀) (R : y.budget.Radii c₀)
          (T : y.budget.ListAt a₀ c₀) (len M₀ : s₀.Z → ℕ)
          (depth : s₀.Z → ℝ) (limit : ℝ),
        let scalar := p₀.demands len depth M₀
        let P := y.region ha₀ R T
        ∀ A : P.fields.E.calibration.Amplitudes,
        (∀ᶠ i in y.L.toFilter, g.PairedAt q u₀ M common arc i (v.α i) (v.σ i) (A.m i)) →
        (∀ᶠ i in y.L.toFilter,
          Calibration.Usable (r := Register.schedule u₀ r.round) P.fields.ok i (A.m i)) →
        (∀ᶠ i in y.L.toFilter,
          Calibration.Usable (r := Register.schedule u₀ r.round)
            (impose P scalar).fields.ok i (A.m i)) →
        Tendsto (fun i => Amplitude.dyadic (A.m i) * Real.log ((Register.retained u₀ r.round).k i))
          y.L.toFilter atTop →
        y.AtOrders (book y.rates.speed) A.m →
        ∀ allowance : s₀.Z → ℝ, (∀ x, 0 < allowance x) →
        (∀ᶠ i in y.L.toFilter, ScalarDay z₀ limit (p₀.cost len depth M₀)
          (y.thermalSeed i) (Amplitude.dyadic (A.m i)) allowance) →
        let K := (Register.retained u₀ r.round).k
        ∃ (fr : JointPlan.Frame S (2 * f.π.a) d) (j : ℕ)
          (D₀ : fr.LayerDistances (ThermalSamples.input u₀ y.V y.free) y.g
            width r.window.lambda₀ slope t₀)
          (n : ℕ → Request (2 * f.π.a) d → Bool → ℕ+)
          (R : JointReading D₀ δ Bc n (fun i _ _ => slope i)),
          (∀ i x, fr.law.weight i x = (Fintype.card (fr.Γ i) : ℝ)⁻¹) ∧
          j + 1 ≤ N ∧
          D₀.common = fr.commonProduct y.g j K slope width r.window.lambda₀ ∧
          D₀.arc = fr.arcProduct y.g j K slope width r.window.lambda₀ ∧
          D₀.HasCentres K (Register.retained u₀ r.round).depth r.window.toBand R₀ ∧
          ∀ᶠ i in y.L.toFilter, ∃ hi : i ∈ R.domain,
            SameDay (ha := ha) (sel := sel) (z₀ := z₀) g tables q u₀ M y v.α v.σ A.m n R i hi

variable {S : MarkedWires.Shape} {width δ Bc : ℝ} {R₀ t₀ : ℕ}

set_option maxHeartbeats 380000 in
/-- One layer on the prescribed filter with the reserved rates.
Both prices are tested at the same amplitude on the same indices. -/
theorem PaidExperiment.same (hN : bounds.N ≤ N)
    (test : g.PaidExperiment tables book p₀ rates S width R₀ t₀ δ Bc ha) :
    g.SameExperiment tables S width R₀ t₀ δ Bc ha := by
  apply ReservedExperiment.same g tables book
  intro q sel hs u₀ M hi
  obtain ⟨l₀, L₀, hL, use⟩ := test q sel hs u₀ M hi
  obtain ⟨y, hyl, hyr, ⟨prices⟩⟩ :=
    joint_at_rates u₀ rates (TorusLevels.tested (P := g.data) q) hs l₀ L₀ hL
  obtain ⟨E₀, A₀, common, arc, hE, hA, hc, harc, run⟩ := use y hyl hyr prices
  refine ⟨N, l₀, y, E₀, A₀, common, arc, hN, hE, hA, hc, harc, ?_⟩
  intro s hs he a ha ha' v slope hv
  obtain ⟨a₀, c₀, ha₀, R, T, len, M₀, depth, limit, build⟩ := run s hs he a ha ha' v hv
  refine ⟨a₀, c₀, ha₀, R, T, p₀.demands len depth M₀, ?_⟩
  intro P A passes usable imposed growth orders
  obtain ⟨allowance, pos, paid⟩ := y.scalar_day _ _ s₀.index (p₀.at_index len depth M₀)
    ha₀ R T A imposed growth limit
  exact build A passes usable imposed growth orders allowance pos paid

end PriceSequence
end
end SectionConjecture.LogBound.TorusLevels
