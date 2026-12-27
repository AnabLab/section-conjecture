import SectionConjecture.LogBound.TorusLevels.GateSequence
import SectionConjecture.LogBound.CatalogueLevels.RealizedGeometry

/-!
# The physical displays at the issued temperatures

Proof-Schedule §§4–5 and Proof-Selection §§4–7. Use the original
numbering on the issued levels and the measured profiles on their
common layer. A fixed mode is available only eventually. The raw
programmes are needed from mode two, while the availability tests
of the exponent selection also include the two earlier modes.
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
local instance installedSequenceLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance installedSequenceDigit : Digit := ⟨2, Nat.prime_two⟩
local instance installedSequenceArena : Arena.Facts := Arena.Facts.holds

variable {O : ℕ → Opens D} {w : ∀ j, Working (O j)}


open JointInputs

namespace PriceSequence

variable (g : PriceSequence r E B t d place pair L hv he w)
  (q : Selected g.data) {ha : r.Affine} {z₀ : Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  (u₀ : ((design ha q.costs z₀).plan.experiments sel).s.Schedule)
  {S : MarkedWires.Shape} {width δ Bc : ℝ} {R₀ t₀ : ℕ}

attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric

/-- Data still needed on the selected layer. The same products and
rays occur in the centre calculation and in the late comparisons.
The grid hypothesis is required only at the chosen moving pair. -/
def Installed (M : ∀ j, g.modesAt q u₀ j)
    (S : MarkedWires.Shape) (width : ℝ) (R₀ t₀ : ℕ) (δ Bc : ℝ) : Prop :=
  ∃ (N l₀ : ℕ) (y : PhysicalLayer u₀ N l₀) (E₀ : Set ℝ) (A₀ : ℝ → Set ℝ)
    (ready : ℕ → ℚ → ℚ → ℕ → Prop),
    E₀.Countable ∧ (∀ s, (A₀ s).Countable) ∧
    (∀ a s : ℚ, r.window.admits a s → ∀ m, ∀ᶠ i in y.L.toFilter, ready i a s m) ∧
    ∀ s ∈ Active.interval r.window.toBand, s ∉ E₀ →
      ∀ a ∈ Set.Ioo r.window.lower r.window.upper, a ∉ A₀ s →
      ∀ v : (Register.retained u₀ r.round).RetainedPair r.window.toBand y.L
        (fun i a s m => g.Listed q u₀ i a s m ∧ ready i a s m) a s,
        y.g.Readings (Register.retained u₀ r.round) r.window.toBand S (2 * f.π.a) d R₀ t₀
          width r.window.lambda₀ (fun i => (v.σ i : ℝ)) →
        (∀ m ≥ 2, ∀ᶠ i in y.L.toFilter, (M i).Uses (v.α i) (v.σ i) m) →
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
              i (δ / 100) Bc z₀

variable {g q u₀}

/-- Recover the prescribed positions from the successful schedule
and use them to discharge the availability and probe conditions. -/
theorem realizes_of_installed (hs : (design ha q.costs z₀).plan.Selected sel)
    (X : MarkedAgreement.Plan s c A) (hi : X.Included E)
    (hk : Contains E L.ground.field) (hg : ∀ n, (O n).W ⊆ X.guard D)
    (h : ∀ M : ∀ j, g.modesAt q u₀ j, (∀ j, g.Issued q u₀ j (M j)) →
      g.Installed q u₀ M S width R₀ t₀ δ Bc) :
    g.Realizes q u₀ S width R₀ t₀ δ Bc := by
  obtain ⟨M, hM⟩ := g.issued q u₀ hs X hi hk hg
  obtain ⟨N, l₀, y, E₀, A₀, ready, hE, hA, hr, h⟩ := h M hM
  refine ⟨N, l₀, y, E₀, A₀, ready, hE, hA, hr, ?_⟩
  intro s hs hse a ha hae v hv
  have hp : ∀ m ≥ 2, ∀ᶠ i in y.L.toFilter, (M i).Uses (v.α i) (v.σ i) m := by
    intro m hm
    exact (v.modes m).mono fun i hi => (M i).selected hi.1 hm
  obtain ⟨frame, L, C, hd, hc, hb, ht, hl⟩ := h s hs hse a ha hae v hv hp
  exact hd.realized hc hb ht hl

end PriceSequence
end
end SectionConjecture.LogBound.TorusLevels
