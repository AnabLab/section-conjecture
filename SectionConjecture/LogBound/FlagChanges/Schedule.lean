import SectionConjecture.LogBound.FlagChanges.Branch
import SectionConjecture.LogBound.FlagChanges.Common
import SectionConjecture.LogBound.MarkedSelection.Translations
import SectionConjecture.LogBound.MarkedWires.Family

/-!
# Agreement on the retained schedule

Sections 19 and 21.7 (`sec:fivechecks`). The width estimate is taken on the same schedule as the chosen marked division points.
-/

namespace SectionConjecture.LogBound.FlagChanges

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

open RowAssembly.Lists

variable {a : Lists r E D B t d R} {place : Reverse.Place p}
  {ha : r.Affine} {hc : a.Costs place} {z : Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  (u : ((design ha hc z).plan.experiments sel).s.Schedule)

open Realization MarkedLimits MarkedWires ScalarCopy Flags

variable {Z : Systems}

/-- Test a proposed change at an actual receiver. Keep the
representative fixed across all choices of frame, marking and
displacement. In particular the short torsion point has to come
from the very same embedding and basis. -/
def AtReceiver (i : ℕ) (ν : Request (2 * f.π.a) d) {K : Region}
    (v w : Ingress Z K (2 * f.π.a) d) (s₀ : ℕ) : Prop :=
  let j := (receiver u i ν).j
  AtIndex (retained u i) (thin u i) (result u i) ν j ∧
    ∀ φ β, Seen (retained u i) (thin u i) (result u i) ν j φ β →
      ∀ t : Transition v w, Connected (retained u i) (thin u i) (result u i) j φ β t.frame.c →
        Aligned (t.change s₀ ν)

/-- The raw moving groups and the two scalar lists use the
same original band, also at the exceptional early indices. -/
def family {h d : ℕ} {K : ℕ → Region} (v : ∀ i, Ingress Z (K i) h d) :
    Family Z.shape h d := ⟨K, fun i => (v i).central⟩

/-- On a single large set of scales the change works for all
requests. It uses the actual displacement of Proposition 12.1,
and it allows every lift of that displacement to the band. -/
theorem eventual {K : ℕ → Region} (v w : ∀ i, Ingress Z (K i) (2 * f.π.a) d)
    {L : Filter ℕ} {b₀ : ℝ}
    (h : ((family v).wires (Register.schedule u r.round).scale b₀ r.window.lambda₀
      (family w)).Short (Register.retained u r.round).k L) :
    ∀ᶠ i in L, ∀ ν : Request (2 * f.π.a) d,
      let k := (Register.schedule u r.round).scale i
      AtReceiver u i ν (v k) (w k) ((Z.shape.format b₀).levels r.window.lambda₀) := by
  filter_upwards [MarkedSelection.available u _ h] with i hi ν
  refine ⟨(receiver u i ν).seen, ?_⟩
  intro φ β hφ t ht
  exact t.aligned (digits hφ ht) fun j _ => (hi ν j).1

end
end SectionConjecture.LogBound.FlagChanges
