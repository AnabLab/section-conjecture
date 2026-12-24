import SectionConjecture.LogBound.PathReadings.Detected
import SectionConjecture.LogBound.MarkedLimits.Branch

/-!
# The two path marks at a retained index

Apply the comparison at the actual index used for the receiver in §21.
-/

namespace SectionConjecture.LogBound.PathReadings

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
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


open MeasureTheory OAI.NumberTheory.Transcendence
open PeriodBounds PeriodBounds.ExactCosts VolumeComparison Arith ReceiverCost
open scoped EmbeddingLaw
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling
attribute [local instance] Packet.positive

attribute [local instance] probability

variable [NumberField f.π.F] [Algebra f.π.F ℂ]

variable {d : ℕ} {R : Roof qbar Set.univ}

open RowAssembly RowLaws VolumeComparison.PriceSelection
open PadicSchanuel.LocalWeights Construction

variable {F : Prescription D} {e : Level r E B t d R F i}
  {sel : ℕ → ℕ} {u : (e.stage.T.retain sel).experiment.Outcome}
open AffinePackets.Graph.Extensions

open MarkedLimits MarkedCentres PathCoordinates
attribute [local instance] PathReadings.base
variable {M j : ℕ} {ν : Request (2 * f.π.a) d}
  (C : ∀ a, Centre e.pkt a H)
  (T₀ : l.φ.W.family.B k)
  (v : ∀ a, Full (C a) T₀ j)

/-- Fix the marks of all alternatives before any draw or choice of embedding. -/
theorem assign_all [Algebra.IsAlgebraic ℚ k] (hm : Odd M) (ht : M • T₀ = 0) (j : ℕ) :
    ∃ v : ∀ a, Full (C a) T₀ j, ∀ a, Assigned (C a) T₀ M (v a) :=
  Classical.axiomOfChoice fun a => assign (C a) T₀ hm ht j

/-- Use a retained index, with the same receiver and the same representative
as for the ordinary Taylor matrices. -/
theorem at_index (hm : Odd M) (ht : M • T₀ = 0)
    (h₀ : ∀ a, Assigned (C a) T₀ M (v a))
    {j₀ : e.pkt.point.C.sample.R.reps} (h : AtIndex e sel u ν j₀) :
    let p₀ := (e.basePoint sel u).2
    let w := p₀.2.2 ν
    let ι := receive f.π.toProjector (C p₀.1).ext w
      (Centre.on_base (C p₀.1) w (e.records sel u ν))
    Paired (r.level i) j
      (place f.π.toProjector l.φ.W.family ι (by positivity) (v p₀.1))
      (arcRoot T₀ ι M e.pkt j j₀) ν := by
  obtain ⟨φ, β, hφ⟩ := h
  exact at_offset (C _) T₀ hm ht (h₀ _) _ (e.records sel u ν)
    φ hφ.1 β hφ.2.2.2.1 j₀ hφ.2.2.2.2.1

end
end SectionConjecture.LogBound.PathReadings
