import SectionConjecture.LogBound.Gain.Cut

/-!
# The two fills of the signed window identity

The first operand gains a free future, so restriction to its present
already sees the full subquotient. In the second operand we instead keep
those lifts whose nonpast component belongs to the lattice. Their images
give exactly its restriction to the nonpast. These two equalities for
(22.1) `eq:sign5` need only the respective upper bounds.
-/

open Matrix

namespace SectionConjecture.LogBound.Gain

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel Schanuel.Presentation Schanuel.ShiftedLattice Filter
open scoped Classical

variable {ι : Type} {W : Env ι} {d : Bulk ι} {X Y Z A B : Frame ι} [Presentation.Sound]

namespace Cut

variable (c : Cut X Y A) {a b : Lat W d X}

/-- On the first side, adding the future turns the inverse image under the
present inclusion into the present subquotient in (22.1). -/
theorem first (h : a ≤ b) :
    (b.merge a c.future).pull A c.embed c.inj_embed = c.present a := by
  unfold present embed future
  rw [← Lat.pull_pull _ _ _ _ _ c.inj_r c.inj_s, pull_merge]
  let x := a.pull Y c.r c.inj_r
  let f := b.merge x c.tail
  have hf : b.Arrow f c.tail ∧ x ≤ f := Lat.merge_le.mp le_rfl
  apply Lat.pull_eq_of_inverse c.ms
  · rw [Lat.push_arrow]
    have t := hf.1.comp ((a.pull_arrow Y c.r c.inj_r).post h)
    apply ((x.arrow_one.post hf.2).add t.neg).congr
    exact Eventually.of_forall fun i => by
      change 1 + -(c.tail i * c.r i) = _
      rw [c.tail_r, ← sub_eq_add_neg, sub_sub_cancel]
  · rw [Lat.merge_arrow]
    exact ⟨(b.arrow_zero _).congr (Eventually.of_forall fun i => (c.m_tail i).symm),
      x.arrow_push ..⟩

/-- The second fill in (22.1) is available for every lift of a vector
in the restricted nonpast lattice, and its guard forces this restriction. -/
theorem second (h : a ≤ b) :
    (b.guardAlong a c.nonpast).push Y c.n c.surj_n = a.pull Y c.r c.inj_r := by
  apply Lat.push_eq_of_inverse c.nr
  · rw [Lat.arrow_pull]
    exact (Lat.le_guardAlong.mp (le_refl (b.guardAlong a c.nonpast))).2
  · rw [Lat.arrow_guardAlong]
    have g := a.pull_arrow Y c.r c.inj_r
    refine ⟨g.post h, g.congr (Eventually.of_forall fun i => ?_)⟩
    rw [nonpast, Matrix.mul_assoc, c.nr, Matrix.mul_one]

end Cut

end
end SectionConjecture.LogBound.Gain
