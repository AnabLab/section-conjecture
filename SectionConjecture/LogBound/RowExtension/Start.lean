import SectionConjecture.LogBound.RowExtension.Append

/-!
# The initial list on a fixed packet

Section 23.8. Begin with specified tests and a full tail of meshes.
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

/-- The first finite list on a packet. These are the specified
rows at every mesh, without further exclusions or restrictions
on the mesh sequence. -/
def start : Cloud w P d v R M where
  T := ⟨fun _ _ _ => ∅, fun _ _ _ => MeasurableSet.empty⟩
  keep := fun _ _ => True
  exception := fun _ _ => ∅
  measurable := fun _ _ => MeasurableSet.empty
  rows := extra

/-- Start with the original filter of all sufficiently fine meshes.
For instance this applies to a single ordinary test at fixed scale. -/
theorem start_checks [HasFullValueGroup] {pool : Fountain p} {env : Envelope}
    (h : Additional extra pool env) : Checks (start extra) pool env := by
  refine ⟨atTop, inferInstance, le_rfl, ?_, fun _ => Eventually.of_forall fun _ => trivial,
    fun j => ⟨?_, h j⟩⟩
  · intro j b
    simpa only [start, measureReal_empty] using
      (tendsto_const_nhds (x := (0 : ℝ)) (f := (atTop : Filter ℕ)))
  · simpa only [start, measureReal_empty] using
      (tendsto_const_nhds (x := (0 : ℝ)) (f := (atTop : Filter ℕ)))

/-- A catalogue before any probes have been requested. Additional
rows and templates can be installed independently of this choice. -/
def noReports : a.Catalogue where
  I := fun _ _ => Empty
  small := fun _ _ => inferInstance
  length := fun _ _ i => i.elim
  report := fun _ _ i => i.elim

end
end SectionConjecture.LogBound.RowExtension
