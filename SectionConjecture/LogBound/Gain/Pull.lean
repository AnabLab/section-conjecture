import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Fiber

/-!
# Restrict a fill supported inside the restriction

For (22.1) `eq:sign5` one first kills the past on the first operand. A fill
supported on the nonpast can be taken either before or after this restriction.
The proof uses the exact defect formula and the contraction of directed gaps
under pullback in [S]. All lattices stay at the same volume scale.
-/

open Matrix

namespace SectionConjecture.LogBound.Gain

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel Schanuel.Presentation Schanuel.ShiftedLattice Filter
open scoped Classical

variable {ι : Type} {W : Env ι} {d : Bulk ι} {X Y Z A B : Frame ι} [Presentation.Sound]

/-- A fill along `rP` restricts along `r` to a fill along `P` in (22.1) `eq:sign5`. -/
theorem pull_merge (b : Lat W d A) (a : Lat W d Y)
    (r : Mats Y X) (hr : ∀ i, Inj (r i)) (P : Mats X A) :
    (b.merge a (fun i => r i * P i)).pull X r hr = b.merge (a.pull X r hr) P := by
  let z := b.merge a (fun i => r i * P i)
  have hz : b.Arrow z (fun i => r i * P i) ∧ a ≤ z := Lat.merge_le.mp le_rfl
  have hg : b.guardAlong a (fun i => r i * P i) = b.guardAlong (a.pull X r hr) P := by
    apply eq_of_forall_le_iff
    intro u
    rw [Lat.le_guardAlong, Lat.le_guardAlong, Lat.arrow_pull]
  have h := Lat.pull_mono hz.2 X r hr
  symm
  apply eq_of_le_of_vol (Lat.merge_le.mpr ⟨Lat.arrow_pull.mpr hz.1, h⟩)
  have k := Lat.gap_pull z a X r hr
  rw [gap_eq_sub h, gap_eq_sub hz.2] at k
  have v := Lat.defect b a (fun i => r i * P i)
  rw [hg] at v
  dsimp only [z] at k
  linarith only [k, v, Lat.defect b (a.pull X r hr) P]

end
end SectionConjecture.LogBound.Gain
