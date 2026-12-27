import SectionConjecture.LogBound.CatalogueLevels.LayerOrders
import SectionConjecture.LogBound.TorusLevels.TourExperiment
import SectionConjecture.LogBound.TorusLevels.IssueSetup

/-!
# The physical experiment with the moving demands discharged

Trchoice 371–425 and trcal 114–189. The formulas for the finite menu,
seats and prices have already been fixed. Specialize the list to the
speed of this layer and use the full grid event on its original indices.
Only the scalar list remains to be chosen before the amplitude.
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
local instance reserveLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance reserveDigit : Digit := ⟨2, Nat.prime_two⟩
local instance reserveArena : Arena.Facts := Arena.Facts.holds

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

/-- Ask for readings only on the estimates at the reserved formats. -/
def ReservedExperiment (S : MarkedWires.Shape) (width : ℝ) (R₀ t₀ : ℕ) (δ Bc : ℝ)
    (ha : r.Affine) : Prop :=
  ∀ q : Selected g.data, ∀ sel, (design ha q.costs z₀).plan.Selected sel →
    ∀ u₀ : ((design ha q.costs z₀).plan.experiments sel).s.Schedule,
    ∀ M : ∀ i, g.modesAt q u₀ i, (∀ i, g.Issued q u₀ i (M i)) →
    ∃ (N l₀ : ℕ) (y : PhysicalLayer u₀ N l₀)
      (E₀ : Set ℝ) (A₀ : ℝ → Set ℝ) (common arc : ℕ → ℚ → ℚ → ℕ → Prop),
      bounds.N ≤ N ∧ E₀.Countable ∧ (∀ s, (A₀ s).Countable) ∧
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
          (T : y.budget.ListAt a₀ c₀) (scalar : ℕ → Demand),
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

/-- Reserve the moving demand before the draw, at the speed of this
layer. The comparison on the retained pair uses exactly that list. -/
theorem ReservedExperiment.same
    (test : g.ReservedExperiment tables book S width R₀ t₀ δ Bc ha) :
    g.SameExperiment tables S width R₀ t₀ δ Bc ha := by
  apply TourExperiment.same g tables tariff.price
  intro q sel hs u₀ M hi
  obtain ⟨N, l, y, E₀, A₀, common, arc, hN, hE, hA, hc, harc, run⟩ := test q sel hs u₀ M hi
  refine ⟨N, l, y, E₀, A₀, common, arc, hE, hA, hc, harc, ?_⟩
  intro s hs he a ha ha' v slope hv
  obtain ⟨a₀, c₀, ha₀, R, T, scalar, build⟩ := run s hs he a ha ha' v hv
  refine ⟨a₀, c₀, ha₀, R, T, scalar, (book y.rates.speed).list, ?_⟩
  intro P A ready usable imposed growth paid
  exact build A ready usable imposed growth (y.at_orders (book y.rates.speed) A.m hN paid)

end PriceSequence

open SeedEstimates TorusSamples

variable {K₀ : IntermediateField ℚ k} {I : Finset (PadicAlgCl p)} {R : ℕ}
  [Fintype σ] [Fintype ρ] {Q : ArcInput (Reserved.points (Slots σ ρ f.π.a) τ) K₀ I R}
  {S : MarkedWires.Shape} {width δ : ℝ} {t₀ R₀ : ℕ} {hδ : 0 < δ}
  {U₁ : Type} [CommRing U₁] [IsDomain U₁] {lifts : ℕ+} {m₀ : ℕ}

namespace IssueSetup

variable (u₁ : IssueSetup r E B t d Y H w S width t₀ hδ U₁ lifts Q m₀)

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

end IssueSetup

end
end SectionConjecture.LogBound.TorusLevels
