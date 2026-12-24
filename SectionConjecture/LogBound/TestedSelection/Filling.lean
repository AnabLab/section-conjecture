import SectionConjecture.LogBound.TestedSelection.Install

/-!
# Keeping the tests throughout packet selection

Sections 17, 21 and 23. The extra tests can be installed on the
given late packets after the row estimates have been checked.
-/

namespace SectionConjecture.LogBound.TestedSelection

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

open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling Construction
attribute [local instance] Packet.positive

attribute [local instance] probability

variable [NumberField f.π.F] [Algebra f.π.F ℂ]

variable {d : ℕ} {R : Roof qbar Set.univ}

open RowLaws PadicSchanuel.LocalWeights VolumeComparison.PriceSelection


open RowAssembly ThermalSamples CostedLists MarkedSelection
local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable (q : Pair p R) {place : Reverse.Place p}
  {g : ℕ → Frame D} (Q : ∀ m i, Level r E B t d R (g m).plan i → Prop)

/-- Any further condition can be checked on the final level,
before arithmetic subsequences or witnesses have been chosen. -/
def together (m i : ℕ) (v : Level r E B t d R (g m).plan i) : Prop :=
  Equipped v q ∧ Q m i v

/-- Equip every late packet with all the thermal tests at
once, using exactly the cloud for which the caps were proved. -/
theorem fill (m : ℕ)
    (h : Fill r E B t d R place (g m) (fun i v => Q m i (install q v))) :
    Fill r E B t d R place (g m) (together q Q m) := by
  let _ := place.valuation
  filter_upwards [h] with i hi ha P
  obtain ⟨z, hz, he⟩ := hi ha P
  exact ⟨⟨z.v, enlarged q z.level, reports q z.level⟩,
    checks q z.level hz, equipped q z.level, he⟩

variable (a : Selection r E B t d R place g (together q Q))

/-- The common experimental design already includes both
template tests on every available level. -/
theorem tested (v : Selection r E B t d R place g (together q Q)) :
    Tested v.lists q := fun i n hi => (v.satisfies i n hi).1

/-- The auxiliary conditions refer to the very same packets
and reports as the success and pricing events. -/
theorem kept (i n : ℕ) (hi : a.lists.allowed i n) :
    Q n i (a.lists.level i n hi) := (a.satisfies i n hi).2

end
end SectionConjecture.LogBound.TestedSelection
