import SectionConjecture.LogBound.CostedLists.Cloud

/-!
# Enlarging a costed cloud on the original draw

Section 23.8. Add the ordinary tests after specifying the other rows of an experiment.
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

/-- Enlarge the list, leaving the draw, templates, deterministic
conditions and exceptional sets unchanged. -/
def append : Cloud w P d v R (N + M) where
  T := a.T
  keep := a.keep
  exception := a.exception
  measurable := a.measurable
  rows n j := Fin.append (a.rows n j) (extra n j)

/-- Each previous entry keeps its original position. -/
theorem left (n j : ℕ) (x : Fin N) :
    (append a extra).rows n j (Fin.castAdd M x) = a.rows n j x :=
  Fin.append_left _ _ x

/-- The new entries follow the original list. -/
theorem right (n j : ℕ) (x : Fin M) :
    (append a extra).rows n j (Fin.natAdd N x) = extra n j x :=
  Fin.append_right _ _ x

variable [HasFullValueGroup] {pool : Fountain p} {env : Envelope}

/-- Additional estimates, with the scale offset fixed before
the mesh is refined, just as for the existing rows. -/
def Additional (pool : Fountain p) (env : Envelope) : Prop :=
  ∀ j z, ∃ H : ℝ, ∀ᶠ n in atTop, ∃ α σ : ℝ, r.window.admits α σ ∧
    CostedLists.Priced w P d v R pool env H α σ n j (extra n j z)

/-- Preserve the same common filter. Each new estimate need only
hold on a tail of the mesh sequence at its own fixed replica. -/
theorem checks (h : Checks a pool env) (h' : Additional extra pool env) :
    Checks (append a extra) pool env := by
  obtain ⟨L, hn, ht, hv, hk, he⟩ := h
  refine ⟨L, hn, ht, hv, hk, fun j => ⟨(he j).1, fun z => ?_⟩⟩
  refine Fin.addCases (m := N) (n := M) (fun i => ?_) (fun i => ?_) z
  · simp only [left]
    exact (he j).2 i
  · simp only [right]
    obtain ⟨H, hH⟩ := h' j i
    exact ⟨H, hH.filter_mono ht⟩

end
end SectionConjecture.LogBound.RowExtension
