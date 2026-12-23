import SectionConjecture.LogBound.MarkedSamples.Nearby
import SectionConjecture.LogBound.MarkedSamples.Transfer

/-!
# The actual specialization in the height inequality

Proposition 12.1(3), (11.1). The principal open and the height bound
use exactly the coordinates of the marked ring evaluated by the
sample. In particular the parameter height does not stand in for the
height of the original arithmetic tuple.
-/

open OAI.NumberTheory.Transcendence.Arith (affineHeight)
open SAV IntermediateField Filter
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

namespace SectionConjecture.LogBound.Counterexample.Coordinates.Prepared.Stages

open AV Marking AffinePackets Fibres

noncomputable section

attribute [local instance] completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {n : ℕ} {u : Fin n → PadicAlgCl p}
  {b : c.Prepared u} {f : b.Fixed} {C₁ : ℕ} (r : Stages f C₁)
  (E : IntermediateField f.π.F ℂ_[p])

variable (i : ℕ) {h N : ℕ}
  {D : Generic f.π.A (r.ground E i) h N} (B : D.Charts)

/-- The entire list of arithmetic entries, before dropping the
appended constants, as elements of the marked ring. -/
def markedEntry (j : ((c.s ⊕ c.t) ⊕ Fin n) ⊕ b.model.params) :
    (r.affineGraph E i).model B :=
  ⟨(r.entry E i j).val, Algebra.adjoin_mono Set.subset_union_left (r.entry E i j).property⟩

/-- The original tuple at the closed point b. -/
def closedTuple (s : Sample (fixedField f E) ((r.affineGraph E i).model B))
    (j : (c.s ⊕ c.t) ⊕ Fin n) : s.L :=
  s.point (r.markedEntry E i B (.inl j))

/-- An open condition ensuring the height transfer in (11.1). -/
theorem unmarked_height
    (hs : Branches.cost (Fin b.model.centres.m)
      (((c.s ⊕ c.t) ⊕ Fin n) ⊕ b.model.params)
      (((p ^ b.model.centres.b : ℕ) : ℚ)⁻¹) * b.model.centres.family.H (r.round.index i) ≤
      (b.model.centres.scale (r.round.index i) : ℝ) ^ (r.window.γ / 8)) :
    ∃ a : (r.affineGraph E i).model B, a ≠ 0 ∧
      ∀ s : Sample (fixedField f E) ((r.affineGraph E i).model B), s.point a ≠ 0 →
        1 + affineHeight (r.closedTuple E i B s) ≤
          (b.model.centres.scale (r.round.index i) : ℝ) ^ (r.window.γ / 8) *
            (1 + affineHeight (s.point ∘ (r.affineGraph E i).coord B)) := by
  exact b.model.centres.transfer (r.round.index i) ((r.affineGraph E i).model B)
    ((r.affineGraph E i).coord B) (r.markedEntry E i B) rfl rfl Sum.inl hs

end
end SectionConjecture.LogBound.Counterexample.Coordinates.Prepared.Stages
