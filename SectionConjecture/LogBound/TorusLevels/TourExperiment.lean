import SectionConjecture.LogBound.SeedEstimates.GridPairing
import SectionConjecture.LogBound.TorusLevels.JointExperiment
import SectionConjecture.LogBound.TorusLevels.PairedTour

/-!
# Simultaneous scalar and moving tests in the issued experiment

Trchoice 371–425 and trcal 114–189. Append both demand lists in
succession. Each list retains its entire prefix at every tested mode.
The comparison is on the original population at the same pair and
amplitude, with the original registers and prices.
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
local instance experimentLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance experimentDigit : Digit := ⟨2, Nat.prime_two⟩
local instance experimentArena : Arena.Facts := Arena.Facts.holds

variable {O : ℕ → Opens D} {w : ∀ j, Working (O j)}

open JointInputs Flags Realization RetainedTests CalibratedSides ChosenModes

open PhysicalLayer
attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric

open SeedEstimates.ArchSlice

open SeedEstimates
namespace PriceSequence
variable {ha : r.Affine} {z₀ : Regime}
  (g : PriceSequence r E B t d place pair L hv he w) (tables : g.Registers z₀)

/-- It suffices to construct the physical readings with the moving
estimates in hand. Both lists are fixed before the amplitude. The
tariff is fixed even before the selection and schedule. -/
def TourExperiment (D H u t C : ℝ) (m n₀ C₀ : ℕ) (G : ℝ) (M₀ : ℕ)
    (S : MarkedWires.Shape) (width : ℝ) (R₀ t₀ : ℕ) (δ Bc : ℝ)
    (ha : r.Affine) : Prop :=
  ∀ q : Selected g.data, ∀ sel, (design ha q.costs z₀).plan.Selected sel →
    ∀ u₀ : ((design ha q.costs z₀).plan.experiments sel).s.Schedule,
    ∀ M : ∀ i, g.modesAt q u₀ i, (∀ i, g.Issued q u₀ i (M i)) →
    ∃ (N l₀ : ℕ) (y : PhysicalLayer u₀ N l₀)
      (E₀ : Set ℝ) (A₀ : ℝ → Set ℝ) (common arc : ℕ → ℚ → ℚ → ℕ → Prop),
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
          (T : y.budget.ListAt a₀ c₀) (scalar moving : ℕ → Demand),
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
        y.TourTests D H u t C m n₀ C₀ G M₀ moving A.m →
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
  {D₁ H₁ u₁ t₁ C G₁ : ℝ} {m₁ n₀ C₀ M₀ : ℕ}

set_option maxHeartbeats 400000 in
/-- Use the two usability guards of the original experiment. The first
now includes the scalar list. The second pays for the moving tests.
Strengthening the common test before retaining the pair secures the
edge bound with no additional thinning or choice of a new mode. -/
theorem TourExperiment.same
    (price : OuterTariff D₁ H₁ u₁ t₁ C m₁ n₀ C₀ G₁ M₀)
    (h : g.TourExperiment tables D₁ H₁ u₁ t₁ C m₁ n₀ C₀ G₁ M₀ S width R₀ t₀ δ Bc ha) :
    g.SameExperiment tables S width R₀ t₀ δ Bc ha := by
  intro q sel hs u₀ M hi
  obtain ⟨N, l, y, E₀, A₀, common, arc, hE, hA, hc, harc, run⟩ := h q sel hs u₀ M hi
  refine ⟨N, l, y, E₀, A₀, y.withEdges common, arc, hE, hA,
    fun a s has n hn => y.withEdges_eventually (hc a s has n hn), harc, ?_⟩
  intro s hs he a ha ha' v slope hv
  let v₀ : (Register.retained u₀ r.round).RetainedPair r.window.toBand y.L
      (fun i a s m => g.Listed q u₀ i a s m ∧ PairedReady common arc i a s m) a s :=
    { v with modes := fun n => (v.modes n).mono fun _ h =>
        ⟨h.1, fun hn => ⟨(h.2 hn).1.1, (h.2 hn).2⟩⟩ }
  obtain ⟨a₀, c₀, ha₀, R, T, scalar, moving, build⟩ := run s hs he a ha ha' v₀ hv
  let T' := CalibratedSides.append (ChosenModes.rates scalar) T
  refine ⟨a₀, c₀, ha₀, R, T', moving, ?_⟩
  intro P A ready usable imposed growth
  have period : y.PeriodEstimate := by
    intro m small edge d h D ε speed he
    exact HodgeState.grid_pairing (a := y.thermalSeed) (U := y.L)
      (grows := (ThermalSamples.input u₀ y.V y.free).Z.grows) (t := GridInputs.cap)
      (W := y.g.W) (η := fun i => Amplitude.dyadic (m i)) y.g.all
      (fun i => by unfold Amplitude.dyadic; positivity) small edge d h speed he
  obtain ⟨passes, tours⟩ :=
    g.paired_tours q u₀ M y common arc price period ha₀ R T' moving A v.α v.σ ready imposed
  exact build A passes (usable.mono fun _ h => ChosenModes.forget (y.region ha₀ R T) scalar h)
    usable growth tours

end PriceSequence
end
end SectionConjecture.LogBound.TorusLevels
