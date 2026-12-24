import SectionConjecture.LogBound.TorusLevels.Level
import SectionConjecture.LogBound.TorusLevels.Present

/-!
# Certification of the exact joint catalogue

Theorem 19.1 and Lemma 17.1. The marked centres are witnesses
for both matrix conditions and the identity of the issued
catalogue. They remain the same through every later restriction.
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
  {H : D.ListOnOpen z α K e}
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


variable {place : Reverse.Place p} {pair : Pair p Y} {he : α.exponent + e ≤ C₁}
  {U : Opens D} {w : Working U}

namespace ListData

variable (b₀ : ListData r E B t d place pair L hv he w)

/-- All retained embeddings of this level satisfy the torus
frame estimate, at the same accuracy as the original frame. -/
def Details (i : ℕ) (v : Level r E B t d Y b₀.frame.plan i)
    (C : ∀ a : v.pkt.Label, Centre v.pkt a H) : Prop :=
  v.params = b₀.params i v.pkt ∧ b₀.Issued i v C ∧ TorusSamples.Present L hv v C b₀.order ∧
    ∀ (sel : ℕ → ℕ) (o : (v.stage.T.retain sel).experiment.Outcome),
      ∀ a s₀, r.window.admits a s₀ →
        TorusSamples.Frames L hv (C (v.basePoint sel o).2.1) b₀.order (v.basePoint sel o).2.2.1
          (Real.exp (b₀.tolerance * (r.round.k i : ℝ) ^ s₀))

/-- The two thermal conditions, the two scalar tests with
their frame estimates, and equality of the issued list. -/
def Verified (i : ℕ) (v : Level r E B t d Y b₀.frame.plan i) : Prop :=
  Certified v H b₀.order b₀.tolerance pair (b₀.Details i v)

omit [IsAlgClosed k] in
/-- Verify the additional scalar row on the initial level before
adding any signed comparisons, at the unthinned mesh. -/
theorem checked (i : ℕ) (P : Packet r E D B U.W t i w.w.q)
    (C : ∀ a : P.Label, Centre P a H) :
    let _ := place.valuation
    Checks (b₀.base i P C).cloud place.phases b₀.first.format.env := by
  let _ := place.valuation
  have h := TorusLevels.enough (b := TorusSamples.amount L b₀.order r he)
    (c := OrdinarySamples.amount r H b₀.order (old he)) b₀.env
    (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ f.π.F))
  exact TorusSamples.checks L hv b₀.first P d (b₀.params i P) Y C b₀.order
    place.phases he h.1

end ListData

end
end SectionConjecture.LogBound.TorusLevels
