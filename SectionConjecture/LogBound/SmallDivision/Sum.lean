import SectionConjecture.LogBound.SmallDivision.Disk

/-!
# Translation does not change the coordinate radius

The error is strictly smaller than the maximum displacement on a
finite generating set. This keeps all the powers of two in §12
on the same ball without accumulating a loss of precision.
-/

open SAV Filter Topology
open scoped TensorProduct

namespace SectionConjecture.LogBound.SmallDivision

open AV AV.Local

noncomputable section

variable {k : Type} [Field k] {L : Type} [NormedField L] [Algebra k L]
  {G : AbVar k} {O : OriginChart G}

open IsUltrametricDist

namespace Disk

variable [IsUltrametricDist L] (B : Disk O L)

private theorem near_sum (x y : B.Point) {t : ℝ} (ht : 0 < t) (hr : t ≤ B.r)
    (hy : Near B.s (O.atZero L) y.val t) :
    Near B.s x.val (B.A.get (pair x.val y.val)) t := by
  intro a ha
  have h := B.strict t ht hr _ _ x.property hy a ha
  apply le_trans _ (max_le h.le (hy a ha))
  simpa only [sub_add_cancel] using norm_add_le_max
    (B.A.get (pair x.val y.val) a - x.val a - (y.val a - O.atZero L a))
    (y.val a - O.atZero L a)

/-- Sum inside the ball. -/
def plus (x y : B.Point) : B.Point :=
  ⟨B.A.get (pair x.val y.val), by
    intro a ha
    have h := B.near_sum x y B.pos le_rfl y.property a ha
    apply le_trans _ (max_le h (x.property a ha))
    simpa only [sub_add_sub_cancel] using norm_add_le_max
      (B.A.get (pair x.val y.val) a - x.val a) (x.val a - O.atZero L a)⟩

theorem point_plus (x y : B.Point) :
    O.toChart.point (B.plus x y).val = O.toChart.point x.val + O.toChart.point y.val :=
  B.A.point_sum _ _ (B.den _ _)

/-- Translation preserves each smaller ball, in both directions. -/
theorem near_plus (x y : B.Point) {t : ℝ} (ht : 0 < t) :
    Near B.s x.val (B.plus x y).val t ↔ Near B.s (O.atZero L) y.val t := by
  refine ⟨fun h a ha => ?_, fun hy => ?_⟩
  · obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image B.s (fun i => ‖y.val i - O.atZero L i‖)
      ⟨a, ha⟩
    apply (hmax a ha).trans
    by_contra! hm
    let w := ‖y.val b - O.atZero L b‖
    let v := (B.plus x y).val b - x.val b
    have he : ‖v - (y.val b - O.atZero L b)‖ < w :=
      B.strict w (ht.trans hm) (y.property _ hb) _ _ x.property hmax b hb
    rw [norm_sub_rev] at he
    have hv : ‖v‖ < w := (h b hb).trans_lt hm
    have := (norm_add_le_max (y.val b - O.atZero L b - v) v).trans_lt (max_lt he hv)
    rw [sub_add_cancel] at this
    exact (lt_irrefl w) this
  · by_cases hr : t ≤ B.r
    · exact B.near_sum x y ht hr hy
    · exact (B.near_sum x y B.pos le_rfl y.property).mono (le_of_not_ge hr)

theorem plus_tendsto {x y : ℕ → B.Point} {z w : B.Point}
    (hx : ∀ a, Tendsto (fun i => (x i).val a) atTop (𝓝 (z.val a)))
    (hy : ∀ a, Tendsto (fun i => (y i).val a) atTop (𝓝 (w.val a))) (a : O.R) :
    Tendsto (fun i => (B.plus (x i) (y i)).val a) atTop (𝓝 ((B.plus z w).val a)) := by
  obtain ⟨s, n, hs⟩ := B.A.repr a
  have hp := pair_tendsto hx hy
  change Tendsto _ _ (𝓝 (B.A.get (pair z.val w.val) a))
  rw [hs _ (B.den z w)]
  refine ((hp s).div ((hp B.A.den).pow n) (pow_ne_zero _ (B.den z w))).congr' ?_
  exact Eventually.of_forall fun i => (hs _ (B.den (x i) (y i))).symm

end Disk

end
end SectionConjecture.LogBound.SmallDivision
