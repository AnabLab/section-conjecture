import SectionConjecture.LogBound.SmallDivision.Isometry

/-!
# Moving the center of a small dyadic division

For the comparison at the designated prime in §12, closeness of
algebraic centers to the actual center has to pass to roots at an
unbounded depth. The fixed coordinate generators lose no precision.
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

variable (hc : B.CompleteMultiples)

include hc in
/-- The negative is obtained by taking the limit of the multiples
by n! - 1. This avoids any requirement on an inverse chart. -/
theorem negative (x : B.Point) : ∃ y : B.Point, O.toChart.point y.val =
    -O.toChart.point x.val := by
  let u : ℕ → ℕ := fun n => n.factorial - 1
  have hf : Tendsto (fun n : ℕ => (n.factorial : L)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (factorial_limit B.law.hp B.law.hv)
  have hu : Tendsto (fun i => (u i : L)) atTop (𝓝 (0 - 1)) := by
    refine (hf.sub_const 1).congr' (Eventually.of_forall fun n => ?_)
    simp only [u, Nat.cast_sub (Nat.factorial_pos n), Nat.cast_one]
  obtain ⟨y, hy⟩ := B.limit hc x hu.cauchySeq
  have he (i : ℕ) : B.plus (B.mult (u i) x) x = B.mult i.factorial x := by
    apply B.ext
    rw [B.point_plus, B.point_mult, B.point_mult, ← succ_nsmul]
    rw [show u i + 1 = i.factorial from Nat.sub_add_cancel (Nat.factorial_pos _)]
  have hz : (B.plus y x).val = O.atZero L := by
    ext a
    have ht := B.plus_tendsto (y := fun _ => x) (w := x) hy (fun _ => tendsto_const_nhds) a
    simp_rw [he] at ht
    exact tendsto_nhds_unique ht (B.tendsto_zero x hf a)
  refine ⟨y, eq_neg_of_add_eq_zero_left ?_⟩
  rw [← B.point_plus, hz, O.point_atZero]

include hc in
theorem difference (x y : B.Point) : ∃ z : B.Point, y = B.plus x z := by
  obtain ⟨w, hw⟩ := B.negative hc x
  refine ⟨B.plus w y, B.ext ?_⟩
  rw [B.point_plus, B.point_plus, hw, add_neg_cancel_left]

variable {p : ℕ} [CharZero L] (ho : Odd p) (hv : ‖(p : L)‖ < 1)

/-- Small division is additive, including on the varying increments
in the two evaluations of `eq:perturb`. -/
theorem root_plus (r : ℕ) (x y : B.Point) :
    B.root hc ho hv r (B.plus x y) = B.plus (B.root hc ho hv r x) (B.root hc ho hv r y) := by
  apply (B.bijective hc ho hv r).1
  apply B.ext
  rw [B.mult_root, B.point_plus, B.point_mult, B.point_plus, smul_add, B.point_root, B.point_root]

/-- Uniformity in r for every positive coordinate threshold. -/
theorem near_roots (r : ℕ) (x y : B.Point) {t : ℝ} (ht : 0 < t) :
    Near B.s (B.root hc ho hv r x).val (B.root hc ho hv r y).val t ↔ Near B.s x.val y.val t := by
  obtain ⟨z, rfl⟩ := B.difference hc x y
  rw [B.root_plus, B.near_plus _ _ ht, B.near_plus _ _ ht]
  by_cases hr : t ≤ B.r
  · refine ⟨fun h => ?_, B.near_root hc ho hv r z ht.le hr⟩
    have he := B.near_mult (2 ^ r) _ ht.le hr h
    rw [B.mult_root, norm_power ho hv, one_mul] at he
    exact he
  · exact ⟨fun _ => z.property.mono (le_of_not_ge hr),
      fun _ => (B.root hc ho hv r z).property.mono (le_of_not_ge hr)⟩

end Disk

end
end SectionConjecture.LogBound.SmallDivision
