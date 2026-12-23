import SectionConjecture.LogBound.ValuedGain.Shear

/-!
# The finite-place gain from the independent second fill

Subtract the two full volumes in (22.1) `eq:sign5` before
rescaling. The valued defect formula expresses the difference as
a gap on the support of the shear, with the second fill restricted
by its guard.
-/

open Matrix

namespace SectionConjecture.LogBound.ValuedGain

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel Schanuel.Presentation Schanuel.ShiftedLattice Filter
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open OAI.Analysis
open scoped Classical

variable [HasFullValueGroup] {ι : Type} {W : ValuedEnvironment ι} {d : Bulk ι}
  {X Y Z A B X' Y' A' : Frame ι} [ValuedLatticeLaws]

/-- The pair with the second fill added independently, at any off-diagonal block. -/
def filled (x : ValuedLattice W d X) (y : ValuedLattice W d Y)
    (b : ValuedLattice W d A) (N : Mats Y A) (D : Mats X Y) : ValuedLattice W d (X.sum Y) :=
  b.merge (moved x y D) (fun i => fromRows 0 (N i))

/-- The contribution of the shear to the volume with fill, up to terms
independent of the shear. -/
theorem vol_filled (x : ValuedLattice W d X) (y : ValuedLattice W d Y)
    (b : ValuedLattice W d A) (N : Mats Y A) (D : Mats X Y) :
    vol (filled x y b N D) =
      vol ((b.guardAlong y N).merge x (fun i => D i * N i)) +
        (vol b + vol y - vol (b.guardAlong y N)) := by
  have h := ValuedLattice.defect b (moved x y D) (fun i => fromRows 0 (N i))
  rw [guard_moved, vol_moved, ValuedLattice.vol_sum] at h
  unfold filled
  linarith only [h, ValuedLattice.defect (b.guardAlong y N) x (fun i => D i * N i)]

/-- Subtract the unsheared volume with exactly the same second fill. -/
theorem difference (x : ValuedLattice W d X) (y : ValuedLattice W d Y)
    (b : ValuedLattice W d A) (N : Mats Y A) (D : Mats X Y) :
    vol (filled x y b N D) - vol (filled x y b N 0) =
      vol ((b.guardAlong y N).merge x (fun i => D i * N i)) - vol x := by
  rw [vol_filled, vol_filled, add_sub_add_right_eq_sub]
  congr 1
  apply ValuedLattice.arrow_iff_merge_vol.mp
  exact ((b.guardAlong y N).arrow_zero x).congr (Eventually.of_forall fun i => by simp)

/-- Transport the domain of a fill through a surjection. -/
theorem merge_push (b : ValuedLattice W d A) (x : ValuedLattice W d X) (M : Mats B A)
    (hM : ∀ i, Surj (M i)) (R : Mats X B) :
    (b.push B M hM).merge x R = b.merge x (fun i => R i * M i) := by
  apply eq_of_forall_ge_iff
  intro z
  rw [ValuedLattice.merge_le, ValuedLattice.push_arrow, ValuedLattice.merge_le]

/-- For an injective fill the charge is the directed gap on its support. -/
theorem charge (a : ValuedLattice W d A) (x : ValuedLattice W d X) (R : Mats X A)
    (hR : ∀ i, Inj (R i)) :
    vol (a.merge x R) - vol x = gap a (x.pull A R hR) := by
  rw [gap_eq_inf, ← ValuedLattice.guardAlong_eq_inf]
  linarith only [ValuedLattice.defect a x R]

/-- If the shear on the second fill factors through an injection, its gain
is measured entirely on that smaller register, as in (22.1). -/
theorem gain (x : ValuedLattice W d X) (y : ValuedLattice W d Y)
    (b : ValuedLattice W d A) (N : Mats Y A) (D : Mats X Y) (R : Mats X B) (M : Mats B A)
    (hR : ∀ i, Inj (R i)) (hM : ∀ i, Surj (M i))
    (fac : ∀ i, D i * N i = R i * M i) :
    vol (filled x y b N D) - vol (filled x y b N 0) =
      gap ((b.guardAlong y N).push B M hM) (x.pull B R hR) := by
  rw [difference, funext fac, ← merge_push _ _ _ hM, charge _ _ _ hR]

end
end SectionConjecture.LogBound.ValuedGain
