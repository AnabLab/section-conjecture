import SectionConjecture.LogBound.CatalogueLevels.Selected
import SectionConjecture.LogBound.CatalogueLevels.Layers
import SectionConjecture.LogBound.OrdinaryLevels.Lists
import SectionConjecture.LogBound.MarkedSelection.Conditions

/-!
# From prescribed finite catalogues to the simultaneous marked inputs

Theorem 19.1. The finite construction precedes selection, and the grid and demands precede the amplitude.
-/

namespace SectionConjecture.LogBound.CatalogueLevels

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [IsAlgClosed k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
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

open MarkedCentres MarkedAgreement PriceRows Scales
attribute [local instance] Minors.field Minors.number Minors.finite labels_finite
variable [Finite σ] [Finite ρ]
open MeasureTheory VolumeComparison ReceiverCost
open scoped EmbeddingLaw
open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling
attribute [local instance] Packet.positive probability

variable [NumberField f.π.F] [Algebra f.π.F ℂ]
attribute [local instance] Model.space Model.prob Model.aux Model.markov
open RowLaws PadicSchanuel.LocalWeights VolumeComparison.PriceSelection
attribute [local instance] Observation.space JointPlan.Source.finite
open RowAssembly PriceBounds CostedLists MarkedSelection OrdinarySamples

variable {d : ℕ} {Y : Roof qbar Set.univ}

open ThermalSamples RowExtension MarkedCatalogue
local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds


open RowAssembly.Lists MarkedLimits
variable (ha : r.Affine) (place : Reverse.Place p) (pair : Pair p Y)
  (F : Realization.Bands) (ε : ℝ) (d R₀ t₀ : ℕ) (δ : ℝ)
  (X : MarkedAgreement.Plan s c A) (H : D.ListOnOpen z A.rate A.field A.exponent)
  (he : A.exponent ≤ C₁)

local instance : Digit := ⟨2, Nat.prime_two⟩

/-- Specify the working opens then a finite construction at
each list precision. The later comparisons must use its very
catalogues on every schedule. Only the signed comparisons
and the geometric tests are required from the construction. -/
def ConstructionAt (E : IntermediateField f.π.F ℂ_[p]) (B : Disk l.T ℂ_[p]) (t : ℕ) : Prop :=
  ∃ V : ℕ → Opens D,
    let O := fun j => OrdinaryLevels.refineOpens X H (V j)
    ∀ w : ∀ j, Working (O j),
    (∀ S ∈ 𝓝 (0 : (model f.π.A).pt (base f.π.F ℂ)), ∀ᶠ j in atTop, (w j).U ⊆ S) →
    ∃ P : ∀ j, Precision r E B t d place pair H he (w j),
      ∃ z : Construction.Regime, ∀ q : Selected P,
        ∃ N l₀ : ℕ, 1 ≤ N ∧ ∀ sel, (design ha q.costs z).plan.Selected sel →
        ∀ o₀ : ((design ha q.costs z).plan.experiments sel).s.Schedule,
          ∀ V : ThermalSamples.Series o₀, OnGrid o₀ F ε R₀ t₀ N l₀ δ V

/-- Select one actual catalogue with frame estimates at the
same centres. Both template families and the original signed
rows are available for all the geometric tests. -/
theorem conditions (hs : A.patch.ball.s ⊆ B.s) (hr : B.r ≤ A.patch.ball.r)
    (h : ConstructionAt ha place pair F ε d R₀ t₀ δ X H he E B t) :
    Conditions ha place F ε d R₀ t₀ δ E B D t Y := by
  obtain ⟨V, hv⟩ := h
  refine ⟨fun j => OrdinaryLevels.refineOpens X H (V j), ?_⟩
  intro w hw
  obtain ⟨P, z, hp⟩ := hv w hw
  refine ⟨fun j => (P j).frame.format, fun j => (P j).Verified, ?_, z, ?_⟩
  · exact fun j => (P j).fill A.patch hs hr Set.inter_subset_right
  · intro q
    obtain ⟨N, l₀, hn, hq⟩ := hp q
    exact before (tested (P := P) q) hn hq

end
end SectionConjecture.LogBound.CatalogueLevels
