import SectionConjecture.LogBound.Gain.Shear

/-!
# Volume difference for two shears with the same fill

With the first fill already absorbed into `x`, (22.1) `eq:sign5`
reduces to an ordinary lattice merge. We use [S] twice. In the sheared
space the charge for adding the second fill is controlled by its guard.
Undoing the shear identifies this guard with the guard of a map into
the first space. The second defect identity evaluates the latter charge.
-/

open Matrix

namespace SectionConjecture.LogBound.Gain

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel Schanuel.Presentation Schanuel.ShiftedLattice Filter
open scoped Classical

variable {ι : Type} {W : Env ι} {d : Bulk ι} {X Y Z A B : Frame ι} [Presentation.Sound]

/-- The pair with the second fill added independently, at any off-diagonal block. -/
def filled (x : Lat W d X) (y : Lat W d Y) (b : Lat W d A)
    (N : Mats Y A) (D : Mats X Y) : Lat W d (X.sum Y) :=
  b.merge (moved x y D) (fun i => fromRows 0 (N i))

/-- The contribution of the shear to the volume with fill, up to terms
independent of the shear. -/
theorem vol_filled (x : Lat W d X) (y : Lat W d Y) (b : Lat W d A)
    (N : Mats Y A) (D : Mats X Y) :
    vol (filled x y b N D) =
      vol ((b.guardAlong y N).merge x (fun i => D i * N i)) +
        (vol b + vol y - vol (b.guardAlong y N)) := by
  have h := Lat.defect b (moved x y D) (fun i => fromRows 0 (N i))
  rw [guard_moved, vol_moved, Lat.vol_sum] at h
  unfold filled
  linarith only [h, Lat.defect (b.guardAlong y N) x (fun i => D i * N i)]

/-- Subtract the unsheared volume with exactly the same second fill. -/
theorem difference (x : Lat W d X) (y : Lat W d Y) (b : Lat W d A)
    (N : Mats Y A) (D : Mats X Y) :
    vol (filled x y b N D) - vol (filled x y b N 0) =
      vol ((b.guardAlong y N).merge x (fun i => D i * N i)) - vol x := by
  rw [vol_filled, vol_filled, add_sub_add_right_eq_sub]
  congr 1
  apply Lat.arrow_iff_merge_vol.mp
  exact ((b.guardAlong y N).arrow_zero x).congr (Eventually.of_forall fun i => by simp)

/-- Transport the domain of a fill through a surjection. -/
theorem merge_push (b : Lat W d A) (x : Lat W d X) (M : Mats B A)
    (hM : ∀ i, Surj (M i)) (R : Mats X B) :
    (b.push B M hM).merge x R = b.merge x (fun i => R i * M i) := by
  apply eq_of_forall_ge_iff
  intro z
  rw [Lat.merge_le, Lat.push_arrow, Lat.merge_le]

/-- For an injective fill the charge is the directed gap on its support. -/
theorem charge (a : Lat W d A) (x : Lat W d X) (R : Mats X A)
    (hR : ∀ i, Inj (R i)) :
    vol (a.merge x R) - vol x = gap a (x.pull A R hR) := by
  rw [gap_eq_inf, ← Lat.guardAlong_eq_inf]
  linarith only [Lat.defect a x R]

/-- If the shear on the second fill factors through an injection, its gain
is measured entirely on that smaller register, as in (22.1). -/
theorem gain (x : Lat W d X) (y : Lat W d Y) (b : Lat W d A)
    (N : Mats Y A) (D : Mats X Y) (R : Mats X B) (M : Mats B A)
    (hR : ∀ i, Inj (R i)) (hM : ∀ i, Surj (M i))
    (fac : ∀ i, D i * N i = R i * M i) :
    vol (filled x y b N D) - vol (filled x y b N 0) =
      gap ((b.guardAlong y N).push B M hM) (x.pull B R hR) := by
  rw [difference, funext fac, ← merge_push _ _ _ hM, charge _ _ _ hR]

end
end SectionConjecture.LogBound.Gain
