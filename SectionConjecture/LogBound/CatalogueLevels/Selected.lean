import SectionConjecture.LogBound.CatalogueLevels.Precision
import SectionConjecture.LogBound.CatalogueLevels.Point
import SectionConjecture.LogBound.MarkedSelection.Retained
import SectionConjecture.LogBound.ThermalSamples.Series

/-!
# The selected catalogue at its marked representative

Sections 19 and 23.8. Do not reselect the lift when comparing the matrix and displacement records.
-/

namespace SectionConjecture.LogBound.CatalogueLevels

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


variable {place : Reverse.Place p} {pair : Pair p Y} {he : A.exponent ≤ C₁}
  {V : ℕ → Opens D} {w : ∀ j, Working (V j)}
  {P : ∀ j, Precision r E B t d place pair H he (w j)}

open RowAssembly.Lists MarkedLimits


/-- Use the issued catalogue at each available depth and scale. -/
abbrev Selected (P : ∀ j, Precision r E B t d place pair H he (w j)) :=
  Selection r E B t d Y place (fun j => (P j).frame) (fun j => (P j).Verified)

variable (q : Selected P)

/-- Both thermal tests hold on the entire selection. -/
theorem tested : Tested q.lists pair := fun i j h => (q.satisfies i j h).2.1

variable {ha : r.Affine} {reg : Construction.Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  (o₀ : ((design ha q.costs reg).plan.experiments sel).s.Schedule)

/-- At a retained scale there is a single system of centres.
It gives the very table on the selected cloud. The complex
bounds hold for every admissible pair of exponents, and the
coefficient identities hold for the original marked receiver
of every request, simultaneously at all Taylor orders. -/
theorem same (X : MarkedAgreement.Plan s c A) (hi : X.Included E)
    (hg : ∀ j, (V j).W ⊆ X.guard D) (i : ℕ) :
    let j := o₀.depth (i + 2)
    let v := retained o₀ i
    let b₀ := P j
    let v₀ := (v.basePoint (thin o₀ i) (result o₀ i)).2
    ∃ C : ∀ a : v.pkt.Label, Centre v.pkt a H,
      b₀.Issued (MarkedLimits.index o₀ i) v C ∧
      (∀ a s₀, r.window.admits a s₀ →
        Frames (C v₀.1) b₀.order v₀.2.1
          (Real.exp (b₀.tolerance * (r.round.k (MarkedLimits.index o₀ i) : ℝ) ^ s₀))) ∧
      ∀ ν : Request (2 * f.π.a) d, AgreesAt v C (thin o₀ i) (result o₀ i) ν (receiver o₀ i ν).j := by
  obtain ⟨C, hC, _, hf⟩ := (q.kept o₀ i).2.2
  exact ⟨C, hC, hf (thin o₀ i) (result o₀ i), fun ν =>
    agreesAt X _ C _ _ ν hi (hg (o₀.depth (i + 2))) (receiver o₀ i ν).seen⟩

end
end SectionConjecture.LogBound.CatalogueLevels
