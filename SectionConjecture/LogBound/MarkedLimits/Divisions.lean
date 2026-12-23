import SectionConjecture.LogBound.MarkedLimits.Branch
import SectionConjecture.LogBound.RowAssembly.Arrival

/-!
# Every dyadic level at the selected place

Proposition 12.1 at the marked point used at infinity and
Lemma 12.2 on the same local representative.
-/

namespace SectionConjecture.LogBound.MarkedLimits

noncomputable section

open SAV IntermediateField Filter Topology
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV Marking AffinePackets Fibres SmallDivision
open Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])}
  {t i : ℕ}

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


variable {F : Prescription D} (e : Level r E B t d R F i)
  (sel : ℕ → ℕ) (u : (e.stage.T.retain sel).experiment.Outcome)
open AffinePackets.Graph.Extensions

open AV.Local Counterexample.Original.Charts Projection.Geometry

variable {σ ρ : Type} {V : σ → l.T.R} {T : Division.Tower l.sectionAtZero V}
  {Z : ρ → l.T.R} {J : Finset (PadicAlgCl p)} {A : Patch T (PadicAlgCl p)}
  (h : Nested A B) (L : LocalData A Z J s)

include h in
/-- Every dyadic level, on the same representative as the
short shift. There is no growth factor in the level. -/
theorem dyadic (ν : Request (2 * f.π.a) d) (q : ℕ) :
    let S := e.pkt.point
    Near B.s ((Counterexample.Coordinates.completion k p).comp (L.root q).val)
      (S.lifted.root S.admissible q (pick e sel u ν).j).val
      (Real.exp (-r.accuracy i / 2)) :=
  e.pkt.point.near h L q (pick e sel u ν).j

end
end SectionConjecture.LogBound.MarkedLimits
