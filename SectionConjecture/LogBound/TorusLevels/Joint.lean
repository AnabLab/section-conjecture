import SectionConjecture.LogBound.TorusLevels.Selected

/-!
# From a geometric construction on the enlarged graph to the grid

Theorem 19.1. Select all comparisons and both scalar
estimates on a single family of arithmetic tests.
-/

namespace SectionConjecture.LogBound.TorusLevels

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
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
local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}


open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists
variable (ha : r.Affine) (place : Reverse.Place p) (pair : Pair p Y)
  (bands : Realization.Bands) (ε : ℝ) (d R₀ t₀ : ℕ) (δ : ℝ)
  (X : MarkedAgreement.Plan s c A)
  (L : RationalRows.ListBound H (F.slots ρ f.π.a))
  (he : A.rate.exponent + A.exponent ≤ C₁)

local instance : Digit := ⟨2, Nat.prime_two⟩

/-- The data still needed on the working opens. At each precision
the program starts with the graph row. All schedules use the
resulting catalogue, including the original scalar row. -/
def ConstructionAt (E : IntermediateField f.π.F ℂ_[p]) (B : Disk l.T ℂ_[p])
    (hv : V.Fits B) (t : ℕ) : Prop :=
  ∃ U₀ : ℕ → Opens D,
    let O := fun j => OrdinaryLevels.refineOpens X H (U₀ j)
    ∀ w : ∀ j, Working (O j),
    (∀ S ∈ 𝓝 (0 : (model f.π.A).pt (base f.π.F ℂ)), ∀ᶠ j in atTop, (w j).U ⊆ S) →
    ∃ P : ∀ j, ListData r E B t d place pair L hv he (w j),
      ∃ z : Construction.Regime, ∀ q : TorusLevels.Selected P,
        ∃ N l₀ : ℕ, 1 ≤ N ∧ ∀ sel, (design ha q.costs z).plan.Selected sel →
        ∀ o₀ : ((design ha q.costs z).plan.experiments sel).s.Schedule,
          ∀ V : ThermalSamples.Series o₀, OnGrid o₀ bands ε R₀ t₀ N l₀ δ V

/-- Build the marked selection conditions. Select the two scalar
rows together and retain the exact signed comparison data. -/
theorem conditions (hs : A.patch.ball.s ⊆ B.s) (hr : B.r ≤ A.patch.ball.r)
    (h : ConstructionAt ha place pair bands ε d R₀ t₀ δ X L he E B hv t) :
    Conditions ha place bands ε d R₀ t₀ δ E B D t Y := by
  obtain ⟨U₀, hu⟩ := h
  refine ⟨fun j => OrdinaryLevels.refineOpens X H (U₀ j), ?_⟩
  intro w hw
  obtain ⟨P, z, hp⟩ := hu w hw
  refine ⟨fun j => (P j).frame.format, fun j => (P j).Verified, ?_, z, ?_⟩
  · exact fun j => (P j).fill A.patch hs hr Set.inter_subset_right
  · intro q
    obtain ⟨N, l₀, hn, hq⟩ := hp q
    exact CatalogueLevels.before (TorusLevels.tested (P := P) q) hn hq

end
end SectionConjecture.LogBound.TorusLevels
