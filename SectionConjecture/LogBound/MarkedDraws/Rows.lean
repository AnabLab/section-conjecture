import SectionConjecture.LogBound.MarkedDraws.Tests
import SectionConjecture.LogBound.PriceRows.Infinity
import SectionConjecture.LogBound.PriceRows.Receiver
import SectionConjecture.LogBound.PriceRows.Alternatives

/-!
# Actual entries on the joint marked tuple

Proposition 12.1 and §23.8. A presentation can depend on
its label. Every entry is evaluated on the common experiment.
-/

namespace SectionConjecture.LogBound.MarkedDraws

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

omit [NumberField f.π.F] in
include P in
/-- The scale is an integer strictly greater than one, as
required for the replica normalization in [S]. -/
theorem Packet.two : 2 ≤ (r.round.k i : ℝ) := by
  have h : 1 < r.round.k i := by exact_mod_cast P.size
  exact_mod_cast (show 2 ≤ r.round.k i from h)

variable (A : P.Label → Suite (P.two w) n j)

/-- The original complex test evaluated at the recorded
alternative, before any further cost of selection. -/
def Packet.archRow (g : ∀ z, ArchTest v (A z)) :
    Priced (P.complex w d v R (fun _ _ => ∅) (fun _ _ => MeasurableSet.empty) n) where
  f := fun z : Arch v n P.Label => (g z.1.1.1).test R z
  q := fun i : P.Label => (A i).allowance 1
  bound := fun i : P.Label => arch_tag v R n i
    (fun j => (g j).test R) ((g i).bound R i)

/-- Its price is exactly the desired function on the original
joint sample, with the private angle in the last slot. -/
theorem Packet.arch_cost (g : ∀ z, ArchTest v (A z))
    (z : v.Point p P.Label (Request (2 * f.π.a) d) n) :
    (P.archRow w d v R A g).row.cost z =
      (g z.1.1.2.1).test R (((z.1.1.2.1, z.1.1.2.2.1), z.1.1.1, z.1.2.1), z.2) :=
  (P.archRow w d v R A g).cost z

variable [HasFullValueGroup] (pool : Fountain p) (u : v.Λ)
  (ν : Request (2 * f.π.a) d)

/-- The original receiver test using exactly one request in
the list and one retained charge. -/
def Packet.localRow (g : ∀ z, FrostTest v (A z) pool u) :
    Priced (P.receiver w d v R (fun _ _ => ∅) (fun _ _ => MeasurableSet.empty) n ν) where
  f := fun z : Frost v n P.Label p => (g z.1.1.1).test R z
  q := fun i : P.Label => (A i).allowance (v.weight u)
  bound := fun i : P.Label => frost_tag v R n i
    (fun j => (g j).test R) ((g i).bound R i)

/-- The label and embedding are read at the prescribed offset.
There is no second independent draw at this receiver. -/
theorem Packet.local_cost (g : ∀ z, FrostTest v (A z) pool u)
    (z : v.Point p P.Label (Request (2 * f.π.a) d) n) :
    (P.localRow w d v R A pool u ν g).row.cost z =
      (g z.1.1.2.1).test R (((z.1.1.2.1, z.1.1.2.2.2 ν), z.1.2.2 ν), z.2) :=
  (P.localRow w d v R A pool u ν g).cost z

end
end SectionConjecture.LogBound.MarkedDraws
