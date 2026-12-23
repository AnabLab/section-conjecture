import SectionConjecture.LogBound.RowAssembly.Outcome
import SectionConjecture.LogBound.RowAssembly.Series

/-!
# The packet behind each retained stage

Section 23.8 and Lemma 21.1. Preserve the original
division level, labels, arithmetic outcome and sample size
when moving from the scale to the square-root index.
-/

namespace SectionConjecture.LogBound.RowAssembly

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

namespace Lists

variable {a : Lists r E D B t d R} {place : Reverse.Place p}
  {ha : r.Affine} {hc : a.Costs place} {z : Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  (u : ((design ha hc z).plan.experiments sel).s.Schedule)

/-- The retained indices always used levels that were
already present in the original lists. -/
theorem genuine (j : ℕ) :
    a.index (u.index j) (u.depth j) = u.index j :=
  a.original (u.valid j).1

/-- The original arithmetic scale of the packet is exactly
the square of the label used in the geometric calculation. -/
theorem scale (j : ℕ) :
    r.round.k (a.index (u.index (j + 2)) (u.depth (j + 2))) =
      (Register.schedule u r.round).scale j ^ 2 := by
  rw [genuine u]
  exact Register.square u r.round j

/-- Keep the level in its given coordinates. Its original
closed point and all of its volume tests are available. -/
abbrev retained (j : ℕ) :=
  a.atIndex (u.index (j + 2)) (u.depth (j + 2))

/-- The cloud thinning taken at the actual retained depth. -/
abbrev thin (j : ℕ) :=
  (design ha hc z).thinning sel u j

/-- The original outcome with no further selection and
no change of cloud ultrafilter. -/
abbrev result (j : ℕ) :
    ((retained u j).stage.T.retain (thin u j)).experiment.Outcome :=
  u.result (j + 2)

/-- Each retained level has this one realized alternative
and these simultaneous shifts at all of the actual receivers. -/
theorem valid (j : ℕ) :
    let e := retained u j
    e.pkt.Valid (a.F (u.depth (j + 2))).w d (e.basePoint (thin u j) (result u j)).2 :=
  (retained u j).valid (thin u j) (result u j)

/-- All template requirements at fixed indices can use the
original sequence of meshes. -/
theorem keeps (hs : (design ha hc z).plan.Selected sel) (j b : ℕ) :
    ∀ᶠ l in (result u j).cloud, (retained u j).cloud.keep b
      (thin u j ((result u j).index l)) := by
  filter_upwards [((result u j).asc.tendsto_atTop.eventually_ge_atTop b).filter_mono
    (result u j).free] with l hl
  exact (hs _ _ (u.valid (j + 2))).2 _ _ hl

end Lists

end
end SectionConjecture.LogBound.RowAssembly
