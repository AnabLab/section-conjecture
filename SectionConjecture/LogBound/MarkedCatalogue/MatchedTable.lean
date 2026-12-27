import SectionConjecture.LogBound.MarkedCatalogue.NegativeOrders
import SectionConjecture.LogBound.MarkedCatalogue.Prescribed

/-!
# Use one receiver matching across all strikes and both orders

Proof-BranchPrograms §5. For a fixed request and alternative the
geometric correspondence at the selected embedding matches the
whole list of common markings to arc markings, before choosing
an order or a strike. This file installs it in the raw table.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.MarkedCatalogue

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
open RowLaws PriceRows
attribute [local instance] Observation.space JointPlan.Source.finite

variable {n j : ℕ}

open TraceRows
open PadicSchanuel.LocalWeights VolumeComparison.PriceSelection CostedLists Volume
open Flags SignedSamples RowAssembly
variable [HasFullValueGroup] {pool : Fountain p} {D₀ : ℕ}

open Scales RowExtension

namespace Prescribed

variable {w P d v R} {N : ℕ} {a : Cloud w P d v R N}
  {ρ : Prescribed w P d v R D₀}

/-- The matching may use the receiver embedding of the draw.
The common and arc indices include the entire marking. -/
abbrev Alignment (ρ : Prescribed w P d v R D₀) (pool : Fountain p)
    (a : Cloud w P d v R N) :=
  ∀ j n (ν : Request (2 * f.π.a) d) (_ : ρ.A j) z,
    Success a (ρ.series pool) j (n := n) z → Equiv.Perm (Fin (ρ.len n j ν))

variable (hr : ρ.LossReads pool a) (φ : ρ.Alignment pool a)

def matching (φ : ρ.Alignment pool a) : (ρ.table pool a hr).Matching :=
  fun j n e _ z hz => φ j n e.val.ν e.val.alt z hz

variable (e : {_e : Presc (ρ.A j) (ρ.Q j) (2 * f.π.a) d // ρ.start j ≤ n})
  {z} (hz : Success a (ρ.series pool) j (n := n) z)

/-- The actual H query at success, at the very key prescribed.
Its positive receiver vector and complex data are unchanged. -/
theorem matched_arc (he : e.val.test = .H) :
    (((ρ.table pool a hr).matched (matching hr φ)).data j n e).observation.report.probe.read z =
      ((ρ.arcReading pool a hr n j e.property e.val he).see z hz).matchReceiver
        (φ j n e.val.ν e.val.alt z hz) := by
  have ht := (ρ.table_test hr e).trans he
  refine (Reading.matched_arc _ (matching hr φ j n e) ht hz).trans ?_
  change (((ρ.table pool a hr).data j n e).see z hz).matchReceiver
    (φ j n e.val.ν e.val.alt z hz) = _
  rw [ρ.table_data_of_eq hr e he]
  rfl

/-- At every other test this is the original common query. -/
theorem matched_common (he : e.val.test ≠ .H) :
    (((ρ.table pool a hr).matched (matching hr φ)).data j n e).observation.report.probe.read z =
      (ρ.commonReading pool a n j e.property e.val he).see z hz := by
  have ht : ((ρ.table pool a hr).data j n e).test ≠ .H := by
    rw [ρ.table_test hr e]
    exact he
  refine (Reading.matched_common _ (matching hr φ j n e) ht hz).trans ?_
  rw [ρ.table_data_of_ne hr e he]

end Prescribed
end
end SectionConjecture.LogBound.MarkedCatalogue
