import SectionConjecture.LogBound.Gain.Cut
import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.LatticeOperations

/-!
# Restrict a supported fill on the receiving cloud

Equation (22.1) `eq:sign5`, nonarchimedean place. We use the
same split projections as for the complex place. The valued defect
formula and contraction under pullback apply at a common bulk scale.
-/

open Matrix

namespace SectionConjecture.LogBound.ValuedGain

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel Schanuel.Presentation Schanuel.ShiftedLattice Filter
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open OAI.Analysis
open Gain (Cut)
open scoped Classical

variable [HasFullValueGroup] {ι : Type} {W : ValuedEnvironment ι} {d : Bulk ι}
  {X Y Z A B X' Y' A' : Frame ι} [ValuedLatticeLaws]

/-- A fill along `rP` restricts along `r` to a fill along `P` in (22.1) `eq:sign5`. -/
theorem pull_merge (b : ValuedLattice W d A) (a : ValuedLattice W d Y)
    (r : Mats Y X) (hr : ∀ i, Inj (r i)) (P : Mats X A) :
    (b.merge a (fun i => r i * P i)).pull X r hr = b.merge (a.pull X r hr) P := by
  let z := b.merge a (fun i => r i * P i)
  have hz : b.Arrow z (fun i => r i * P i) ∧ a ≤ z := ValuedLattice.merge_le.mp le_rfl
  have hg : b.guardAlong a (fun i => r i * P i) = b.guardAlong (a.pull X r hr) P := by
    apply eq_of_forall_le_iff
    intro u
    rw [ValuedLattice.le_guardAlong, ValuedLattice.le_guardAlong, ValuedLattice.arrow_pull]
  have h := ValuedLattice.pull_mono hz.2 X r hr
  symm
  apply eq_of_le_of_vol (ValuedLattice.merge_le.mpr ⟨ValuedLattice.arrow_pull.mpr hz.1, h⟩)
  have k := ValuedLattice.gap_pull z a X r hr
  rw [gap_eq_sub h, gap_eq_sub hz.2] at k
  have v := ValuedLattice.defect b a (fun i => r i * P i)
  rw [hg] at v
  dsimp only [z] at k
  linarith only [k, v, ValuedLattice.defect b (a.pull X r hr) P]

/-- The receiving subquotient at fixed denominator, after setting
the past to zero and projecting to the present. -/
def present (c : Cut X Y A) (a : ValuedLattice W d X) : ValuedLattice W d A :=
  (a.pull Y c.r c.inj_r).push A c.m c.surj_m

variable (c : Cut X Y A) {a b : ValuedLattice W d X}

/-- On the first side, adding the future turns the inverse image under the
present inclusion into the present subquotient in (22.1). -/
theorem first (h : a ≤ b) :
    (b.merge a c.future).pull A c.embed c.inj_embed = present c a := by
  unfold present Gain.Cut.embed Gain.Cut.future
  rw [← ValuedLattice.pull_pull _ _ _ _ _ c.inj_r c.inj_s, pull_merge]
  let x := a.pull Y c.r c.inj_r
  let f := b.merge x c.tail
  have hf : b.Arrow f c.tail ∧ x ≤ f := ValuedLattice.merge_le.mp le_rfl
  apply ValuedLattice.pull_eq_of_inverse c.ms
  · rw [ValuedLattice.push_arrow]
    have t := hf.1.comp ((a.pull_arrow Y c.r c.inj_r).post h)
    apply ((x.arrow_one.post hf.2).add t.neg).congr
    exact Eventually.of_forall fun i => by
      change 1 + -(c.tail i * c.r i) = _
      rw [c.tail_r, ← sub_eq_add_neg, sub_sub_cancel]
  · rw [ValuedLattice.merge_arrow]
    exact ⟨(b.arrow_zero _).congr (Eventually.of_forall fun i => (c.m_tail i).symm),
      x.arrow_push ..⟩

/-- The second fill in (22.1) is available for every lift of a vector
in the restricted nonpast lattice, and its guard forces this restriction. -/
theorem second (h : a ≤ b) :
    (b.guardAlong a c.nonpast).push Y c.n c.surj_n = a.pull Y c.r c.inj_r := by
  apply ValuedLattice.push_eq_of_inverse c.nr
  · rw [ValuedLattice.arrow_pull]
    exact (ValuedLattice.le_guardAlong.mp (le_refl (b.guardAlong a c.nonpast))).2
  · rw [ValuedLattice.arrow_guardAlong]
    have g := a.pull_arrow Y c.r c.inj_r
    refine ⟨g.post h, g.congr (Eventually.of_forall fun i => ?_)⟩
    rw [Gain.Cut.nonpast, Matrix.mul_assoc, c.nr, Matrix.mul_one]

end
end SectionConjecture.LogBound.ValuedGain
