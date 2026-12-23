import SectionConjecture.LogBound.MarkedDraws.Readings
import SectionConjecture.LogBound.RowLaws.Conditions
import SectionConjecture.LogBound.RowLaws.Screen

/-!
# Passing the whole list on the marked sample

Proposition 12.1 and §23.8, items 1–4. Numerical prices,
exceptional events and templates can all refer to a single
realization of every marked datum.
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

/-- Start with the single working condition. The numerical
failure sets will be installed simultaneously after all rows
and all their tests have been specified. -/
abbrev Packet.initial : Model :=
  P.experiment w d v R (fun _ _ => ∅) (fun _ _ => MeasurableSet.empty)

/-- Use the very same closed point at every cloud index. -/
abbrev Packet.draw (n : ℕ) : JointPlan.Source (P.initial w d v R) n (2 * f.π.a) :=
  P.source w d v R (fun _ _ => ∅) (fun _ _ => MeasurableSet.empty) n

/-- Full measure on the unmodified joint experiment, before
specifying any numerical tests. -/
theorem Packet.full (n : ℕ) :
    ∀ᵐ z ∂(P.initial w d v R).product n, v.Good R n (P.Valid w d) z := by
  have := P.base_prob w d
  exact v.good R n (P.Valid w d) (fun _ _ => ∅) (fun _ _ => MeasurableSet.empty)
    (P.baseLaw w d) (P.valid w d)

variable {N : ℕ}
  (T : Templates (P.initial w d v R)) (keep : ℕ → ℕ → Prop)
  (X : ∀ n, ℕ → Set ((P.initial w d v R).Point n)) (hx : ∀ n j, MeasurableSet (X n j))
  (rows : ∀ n, ℕ → Fin N → Entry (P.draw w d v R n))

/-- The number of tests is fixed before the cloud selection.
Every retained point must satisfy all the selected support
and embedding conditions as well as the numerical tests. -/
def Packet.batch : Batch (P.initial w d v R) (2 * f.π.a) N w.q where
  draw := P.draw w d v R
  width _ := rfl
  lists n j :=
    { extra := v.Good R n (P.Valid w d)
      full := P.full w d v R n
      exception := X n j
      measurable := hx n j
      entry := rows n j }
  T := T
  keep := keep

/-- All the roots, prices and numerical successes are at the
point given by the retained replica and orbit position. -/
theorem Packet.success (seq : ℕ → ℕ)
    (u : ((P.batch w d v R T keep X hx rows).stage.T.retain seq).experiment.Outcome)
    {j a l : ℕ} (h : u.ok j a l) :
    let M := (P.batch w d v R T keep X hx rows).stage.T.retain seq
    let z := (M.pair u a, M.action.angle u.phase + l • M.action.v)
    let n := seq (u.index a)
    v.Good R n (P.Valid w d) z ∧ z ∉ X n j ∧ ∀ e, (rows n j e).cost z < 1 :=
  (P.batch w d v R T keep X hx rows).accepted seq u h

end
end SectionConjecture.LogBound.MarkedDraws
