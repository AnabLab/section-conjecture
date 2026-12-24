import SectionConjecture.LogBound.MarkedSelection.Filling
import SectionConjecture.LogBound.MarkedLimits.Schedule

/-!
# Choose before thinning

Use §23.8 with the actual packets, and leave the choice of
thinning and the arithmetic schedule to the subsequent steps.
-/

namespace SectionConjecture.LogBound.MarkedSelection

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


open CostedLists MarkedLimits

variable (r : Stages f C₁) (E : IntermediateField f.π.F ℂ_[p])
  (B : Disk l.T ℂ_[p]) (t d : ℕ) (R : Roof qbar Set.univ) (place : Reverse.Place p)
  (g : ℕ → Frame D)
  (Q : ∀ m i, Level r E B t d R (g m).plan i → Prop)

/-- A single selection of points, rows and catalogues for every
available list. The recorded condition concerns these very rows. -/
structure Selection where
  available : ℕ → ℕ → Prop
  eventual : ∀ m, ∀ᶠ i in atTop, available i m
  level : ∀ i m, available i m → Level r E B t d R (g m).plan i
  estimates : ∀ i m h, Prepared r E B t d R place (g m) i (level i m h)
  satisfies : ∀ i m h, Q m i (level i m h)

variable {r E B t d R place g Q}

/-- The thresholds need only be eventual for each fixed depth.
In particular, no diagonal choice is needed until all rows and
conditions are fixed. -/
theorem select (h : Ready r E B t D)
    (hf : ∀ m, Fill r E B t d R place (g m) (Q m)) :
    Nonempty (Selection r E B t d R place g Q) := by
  let allowed (i m : ℕ) := ∃ z : Level r E B t d R (g m).plan i,
    Prepared r E B t d R place (g m) i z ∧ Q m i z
  exact ⟨{ available := allowed
           eventual := fun m => late h (hf m)
           level := fun _ _ h => h.choose
           estimates := fun _ _ h => h.choose_spec.1
           satisfies := fun _ _ h => h.choose_spec.2 }⟩

namespace Selection

variable (v : Selection r E B t d R place g Q)

/-- Forget only the proofs of estimates and the information
for the later use of each level. -/
def lists : Lists r E D B t d R where
  F m := (g m).plan
  allowed := v.available
  late := v.eventual
  level := v.level

/-- Keep the chosen height, precision and coefficient bounds
on all the list levels. -/
theorem bounds : Bounds v.lists place := by
  let _ := place.valuation
  exact fun m => ⟨(g m).format.env, rfl, (g m).format.degree,
    .of_forall fun i hi => (v.estimates i m hi).2⟩

/-- All six tests are paid for on the original cloud. -/
theorem costs : v.lists.Costs place := CostedLists.costs _ _ v.bounds

/-- Shrinking of the working conditions passes unchanged to
the sequence of catalogues. -/
theorem contracts (hs : Narrows g) : Contracts v.lists := hs

end Selection

end
end SectionConjecture.LogBound.MarkedSelection
