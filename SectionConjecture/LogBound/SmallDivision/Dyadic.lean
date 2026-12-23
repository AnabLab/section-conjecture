import SectionConjecture.LogBound.SmallDivision.Limits

/-!
# The canonical small dyadic root

For odd p, the ordinary integers (pⁱ + 1) / 2 approximate a half.
The same sequence proves injectivity and yields surjectivity on a
ball with complete coordinate orbits. This fixes one inverse at every depth in §12.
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

private theorem double_tendsto {x : ℕ → B.Point} {y : B.Point}
    (h : ∀ a, Tendsto (fun i => (x i).val a) atTop (𝓝 (y.val a))) (a : O.R) :
    Tendsto (fun i => (B.mult 2 (x i)).val a) atTop (𝓝 ((B.mult 2 y).val a)) := by
  have he (z : B.Point) : B.mult 2 z = B.plus z z := by
    apply B.ext
    rw [B.point_mult, two_smul, B.point_plus]
  simp_rw [he]
  exact B.plus_tendsto h h a

variable {p : ℕ}

omit [Algebra k L] [IsUltrametricDist L] in
theorem integers [CharZero L] (ho : Odd p) (hv : ‖(p : L)‖ < 1) :
    ∃ u : ℕ → ℕ, Tendsto (fun i => (u i : L)) atTop (𝓝 (1 / 2)) ∧
      Tendsto (fun i => ((2 * u i : ℕ) : L)) atTop (𝓝 1) := by
  let u := fun i : ℕ => (p ^ i + 1) / 2
  have h (i : ℕ) : 2 * u i = p ^ i + 1 := by
    obtain ⟨j, hj⟩ := ho.pow (n := i)
    unfold u
    omega
  have ht : Tendsto (fun i => ((2 * u i : ℕ) : L)) atTop (𝓝 1) := by
    simp_rw [h, Nat.cast_add, Nat.cast_pow, Nat.cast_one]
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hv).add_const (1 : L)
  refine ⟨u, ?_, ht⟩
  refine (ht.div_const (2 : L)).congr' (Eventually.of_forall fun i => ?_)
  simp [Nat.cast_mul, mul_div_cancel_left₀]

/-- Injectivity works even over a noncomplete field. -/
theorem injective [CharZero L] (ho : Odd p) (hv : ‖(p : L)‖ < 1) :
    Function.Injective (B.mult 2) := by
  obtain ⟨u, _, ht⟩ := integers ho hv
  intro x y h
  have he (i) : B.mult (2 * u i) x = B.mult (2 * u i) y := by
    rw [mul_comm, ← B.mult_mult, ← B.mult_mult, h]
  apply Subtype.ext
  ext a
  apply tendsto_nhds_unique (B.tendsto_one x ht a)
  exact (B.tendsto_one y ht a).congr' (Eventually.of_forall fun i => by rw [← he])

variable [CharZero L] (hc : B.CompleteMultiples)

include hc in
theorem surjective (ho : Odd p) (hv : ‖(p : L)‖ < 1) :
    Function.Surjective (B.mult 2) := by
  obtain ⟨u, hu, ht⟩ := integers ho hv
  intro x
  obtain ⟨y, hy⟩ := B.limit hc x hu.cauchySeq
  refine ⟨y, Subtype.ext ?_⟩
  ext a
  apply tendsto_nhds_unique (B.double_tendsto hy a)
  exact (B.tendsto_one x ht a).congr' (Eventually.of_forall fun i => by rw [← B.mult_mult])

include hc in
theorem bijective (ho : Odd p) (hv : ‖(p : L)‖ < 1) (r : ℕ) :
    Function.Bijective (B.mult (2 ^ r)) := by
  induction r with
  | zero =>
    rw [pow_zero, show B.mult 1 = id from funext B.mult_one]
    exact Function.bijective_id
  | succ r ih =>
    rw [pow_succ, show B.mult (2 ^ r * 2) = B.mult (2 ^ r) ∘ B.mult 2 from
      funext (fun x => (B.mult_mult _ _ x).symm)]
    exact ih.comp ⟨B.injective ho hv, B.surjective hc ho hv⟩

/-- The inverse is taken on one and the same ball for all levels. -/
def root (ho : Odd p) (hv : ‖(p : L)‖ < 1) (r : ℕ) : B.Point → B.Point :=
  (Equiv.ofBijective _ (B.bijective hc ho hv r)).symm

theorem mult_root (ho : Odd p) (hv : ‖(p : L)‖ < 1) (r : ℕ) (x : B.Point) :
    B.mult (2 ^ r) (B.root hc ho hv r x) = x :=
  (Equiv.ofBijective _ (B.bijective hc ho hv r)).apply_symm_apply x

theorem point_root (ho : Odd p) (hv : ‖(p : L)‖ < 1) (r : ℕ) (x : B.Point) :
    2 ^ r • O.toChart.point (B.root hc ho hv r x).val = O.toChart.point x.val := by
  rw [← B.point_mult, B.mult_root]

end Disk

end
end SectionConjecture.LogBound.SmallDivision
