import SectionConjecture.LogBound.OrdinaryLevels.One
import SectionConjecture.LogBound.MarkedSelection.Selection
import SectionConjecture.LogBound.ThermalSamples.Series

/-!
# The first selection at every required precision

Use Proposition 12.1 to realize the first list at each depth in §23.8.
-/

namespace SectionConjecture.LogBound.OrdinaryLevels

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {σ ρ : Type} {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {α : Rate T.forms} {K : IntermediateField ℚ k} {e : ℕ}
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

open ThermalSamples RowExtension
local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds



open MarkedLimits
variable (r : Stages f C₁) (E : IntermediateField f.π.F ℂ_[p])
  (B : Disk l.T ℂ_[p]) (t d : ℕ) (Y : Roof qbar Set.univ)
  (place : Reverse.Place p) (pair : Pair p Y)
  {A : MarkedJets.Preparation T z} (X : MarkedAgreement.Plan s c A)
  (H : D.ListOnOpen z A.rate A.field A.exponent)

/-- Keep both original principal opens without disturbing the
prescribed local and complex neighborhoods. -/
def refineOpens (V : Opens D) : Opens D where
  W := (V.W ∩ X.guard D) ∩ MarkedJets.domain H
  near := inter_mem (inter_mem V.near (X.neighborhood D)) (MarkedJets.neighborhood H)
  V := V.V
  zero := V.zero

/-- The initial selection for arbitrary orders, positive tolerances,
watch lists and parameters. All ordinary tests, template tests and
accuracies are installed on the unthinned sequence. Each list has
one ordinary row. Additional geometric rows still have to be supplied
for the full comparison in Theorem 19.1. -/
theorem supply (h : Ready r E B t D)
    (hs : A.patch.ball.s ⊆ B.s) (hr : B.r ≤ A.patch.ball.r)
    (he : A.exponent ≤ C₁) (V : ℕ → Opens D) (watch : ℕ → Finset D.S)
    (R : ℕ → ℕ) (ε : ℕ → ℝ) (hε : ∀ m, 0 < ε m) (params : ℕ → ℕ → Parameters) :
    ∃ a : Lists r E D B t d Y,
      a.Costs place ∧ Contracts a ∧ Tested a pair ∧
      ∀ m, (a.F m).count = 1 ∧ (a.F m).W ⊆ (V m).W ∩ X.guard D ∧
        (a.F m).U ⊆ (V m).V ∧
        ∀ i (hi : a.allowed i m), Accurate r D (watch m) i ∧
          (a.level i m hi).params = params m i ∧ Recorded (a.level i m hi) (R m) (ε m) H := by
  let O := fun m => refineOpens X H (V m)
  obtain ⟨w, hw⟩ := shrinking O
  let g := fun m => extendFrame (blank r H (R m) he (O m) (w m) (watch m)) 1
  let Q := fun m i (v : Level r E B t d Y (g m).plan i) =>
    Recorded v (R m) (ε m) H ∧ Equipped v pair ∧ v.params = params m i
  have hf (m : ℕ) : Fill r E B t d Y place (g m) (Q m) :=
    one r E B t d Y place A.patch H (R m) pair he (O m) (w m) (watch m)
      hs hr Set.inter_subset_right (hε m) (params m)
  obtain ⟨a⟩ := MarkedSelection.select (g := g) (Q := Q) h hf
  exact ⟨a.lists, a.costs, a.contracts hw, fun i m hi => (a.satisfies i m hi).2.1,
    fun m => ⟨rfl, Set.inter_subset_left, (w m).inside, fun i hi =>
      ⟨(a.estimates i m hi).1, (a.satisfies i m hi).2.2, (a.satisfies i m hi).1⟩⟩⟩

end
end SectionConjecture.LogBound.OrdinaryLevels
