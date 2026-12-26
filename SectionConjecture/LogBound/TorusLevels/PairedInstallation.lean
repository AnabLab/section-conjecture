import SectionConjecture.LogBound.TorusLevels.PairedMode

/-!
# Readiness and one moving mode in the installation step

Trchoice 396–405, trwindow 73–90, Proof-Selection §§4–7.
Fix the layer and its exclusions first. At a retained pair the two
physical tests use one amplitude. The remaining geometric comparison
is on that pair and has its own tail of successful replicas.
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
local instance installPairedLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance installPairedDigit : Digit := ⟨2, Nat.prime_two⟩
local instance installPairedArena : Arena.Facts := Arena.Facts.holds

variable {O : ℕ → Opens D} {w : ∀ j, Working (O j)}


open JointInputs Flags Realization RetainedTests CalibratedSides ChosenModes

namespace PriceSequence

variable (g : PriceSequence r E B t d place pair L hv he w)
  (q : Selected g.data) {ha : r.Affine} {z₀ : Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  (u₀ : ((design ha q.costs z₀).plan.experiments sel).s.Schedule)
  (M : ∀ i, g.modesAt q u₀ i)
  {N l₀ : ℕ} (y : PhysicalLayer u₀ N l₀)
  (common arc : ℕ → ℚ → ℚ → ℕ → Prop)
  {S : MarkedWires.Shape} {width δ Bc : ℝ} {R₀ t₀ : ℕ}

attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric

/-- It suffices to do the frame and replica calculation at a common available
mode. Neither calculation is required at arbitrary rational exponents.
See Lemma 17.1 and Proof-Selection §4. -/
theorem installed_of_paired_mode
    {E₀ : Set ℝ} (hE : E₀.Countable) {A₀ : ℝ → Set ℝ} (hA : ∀ s, (A₀ s).Countable)
    (hc : ∀ a s : ℚ, r.window.admits a s → ∀ n ≥ 2, ∀ᶠ i in y.L.toFilter, common i a s n)
    (ha' : ∀ a s : ℚ, r.window.admits a s → ∀ n ≥ 2, ∀ᶠ i in y.L.toFilter, arc i a s n)
    (h : ∀ s ∈ Active.interval r.window.toBand, s ∉ E₀ →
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
        ∃ (frame : JointPlan.Frame S (2 * f.π.a) d)
          (L : frame.LayerDistances (ThermalSamples.input u₀ y.V y.free) y.g width
            r.window.lambda₀ (fun i => (v.σ i : ℝ)) t₀) (C : ℝ),
          y.Displays frame width (fun i => (v.σ i : ℝ)) ∧
          L.ProductCaps ∧ L.RayBounds C ∧
          L.HasCentres (Register.retained u₀ r.round).k (Register.retained u₀ r.round).depth
            r.window.toBand R₀ ∧
          ∀ᶠ i in y.L.toFilter, ∀ᶠ m in atTop, (u₀.result (i + 2)).success m →
            NativeReplica place (retained u₀ i).reports (thin u₀ i) (result u₀ i) m
              (frame.presentation (Register.schedule u₀ r.round).scale width r.window.lambda₀)
              (Register.schedule u₀ r.round).scale t₀ frame.law frame.good L.distance
              i (δ / 100) Bc z₀) :
    g.Installed q u₀ M S width R₀ t₀ δ Bc := by
  refine ⟨N, l₀, y, E₀, A₀, PairedReady common arc, hE, hA,
    paired_ready common arc (B := r.window.toBand) hc ha', ?_⟩
  intro s hs hse a ha hae v hv _
  obtain ⟨a₀, c₀, ha₀, R, T, π, htest⟩ := h s hs hse a ha hae v hv
  obtain ⟨A, hp, hu, hi, ht⟩ := g.paired_mode q u₀ M y common arc v ha₀ R T π
  exact htest A hp hu hi ht

end PriceSequence
end
end SectionConjecture.LogBound.TorusLevels
