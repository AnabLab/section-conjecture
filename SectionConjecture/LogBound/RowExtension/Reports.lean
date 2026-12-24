import SectionConjecture.LogBound.RowExtension.Paid
import SectionConjecture.LogBound.RowExtension.Append

/-!
# Reports on the longer list

Section 23.8. Preserve the probe values as well as their payments at every successful point.
-/

namespace SectionConjecture.LogBound.RowExtension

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
  {U₀ : Set ((model f.π.A).pt (base f.π.F ℂ))}
  (w : Box f.π.A (2 * f.π.a) U₀)
  (P : Packet r E D B W t i w.q)
  (d : ℕ) (v : RowLaws.Parameters) (R : Roof qbar Set.univ)

attribute [local instance] Model.space Model.prob Model.aux Model.markov
open RowLaws

open PriceRows PadicSchanuel.LocalWeights VolumeComparison.PriceSelection
attribute [local instance] Observation.space JointPlan.Source.finite

variable {n j : ℕ}

open RowAssembly PriceBounds
open CostedLists

variable {w P d v R} {N M : ℕ}
  (a : Cloud w P d v R N)
  (extra : ∀ n, ℕ → Fin M → Entry (P.draw w d v R n))

/-- Every original entry is represented on the longer list at
the very same mesh and replica. -/
theorem contains (n j : ℕ) :
    ∀ i, ∃ k, a.rows n j i = (append a extra).rows n j k :=
  fun i => ⟨Fin.castAdd M i, (left a extra n j i).symm⟩

/-- Keep each report, including its thresholds and the actual
function of the draw. A successful draw passes all of the original
tests, and each of the four or five charges keeps the same price. -/
def reports (g : a.Catalogue) : (append a extra).Catalogue where
  I := g.I
  small := g.small
  length := g.length
  report j n i :=
    let y := g.report j n i
    ⟨y.a, y.strike, y.Rp, y.Rc, y.weight, y.allowance, y.read, fun z h hz hp =>
      entries (contains a extra n j)
        (y.paid z h hz (small (contains a extra n j) hp))⟩

/-- Equality of readings on every draw, also away from the
almost-everywhere support. -/
theorem same (g : a.Catalogue) (j n : ℕ) (i : g.I j n) :
    ((reports a extra g).report j n i).read = (g.report j n i).read := rfl

end
end SectionConjecture.LogBound.RowExtension
