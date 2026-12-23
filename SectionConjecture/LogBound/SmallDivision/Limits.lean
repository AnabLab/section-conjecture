import SectionConjecture.LogBound.SmallDivision.Sum

/-!
# Continuity in the multiplying integer

In a complete field the multiples on our ball have a coordinatewise
limit whenever the integers converge in the field. This gives the
local roots of §12 without specifying any integral model.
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

theorem sum (x : B.Point) (m n : ℕ) :
    B.A.get (pair (B.mult m x).val (B.mult n x).val) = (B.mult (m + n) x).val := by
  apply O.toChart.point_injective
  rw [B.A.point_sum _ _ (B.den _ _), B.point_mult, B.point_mult, B.point_mult, add_smul]

/-- Uniform Lipschitz control in the integer for each regular function. -/
theorem lipschitz (a : O.R) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : B.Point, ∀ m n : ℕ,
      dist ((B.mult m x).val a) ((B.mult n x).val a) ≤ K * dist (m : L) (n : L) := by
  obtain ⟨H, hH, h⟩ := translation B.A B.spans B.small B.positive B.lower a
  have hle (x : B.Point) (m n : ℕ) (hn : n ≤ m) :
      dist ((B.mult m x).val a) ((B.mult n x).val a) ≤ H * dist (m : L) (n : L) := by
    obtain ⟨j, rfl⟩ := Nat.le.dest hn
    have hj := B.near_mult j x B.pos.le le_rfl x.property
    have ht : 0 ≤ ‖(j : L)‖ * B.r := mul_nonneg (norm_nonneg _) B.pos.le
    have hr := mul_le_of_le_one_left B.pos.le (norm_natCast_le_one L j)
    have hm := h _ ht hr _ _ (B.mult n x).property hj
    rw [B.sum] at hm
    rw [dist_eq_norm_sub, dist_eq_norm_sub, Nat.cast_add, add_sub_cancel_left]
    exact hm.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _) B.small) hH)
  refine ⟨H + 1, by positivity, fun x m n => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg)
  rcases le_total n m with hnm | hmn
  · exact hle x m n hnm
  · rw [dist_comm, dist_comm (m : L)]
    exact hle x n m hmn

/-- Completeness only along each progression of multiples. This holds
over an algebraic extension of a complete local field as well. -/
def CompleteMultiples : Prop :=
  ∀ (x : B.Point) (a : O.R), ∃ S : Set L, IsComplete S ∧ ∀ n, (B.mult n x).val a ∈ S

theorem of_complete [CompleteSpace L] : B.CompleteMultiples :=
  fun _ _ => ⟨Set.univ, isComplete_univ, fun _ => Set.mem_univ _⟩

/-- The coordinate limit belongs to the same closed ball. -/
theorem limit (hc : B.CompleteMultiples) (x : B.Point) {u : ℕ → ℕ}
    (hu : CauchySeq (fun n => (u n : L))) :
    ∃ y : B.Point, ∀ a, Tendsto (fun n => (B.mult (u n) x).val a) atTop (𝓝 (y.val a)) := by
  have he (a : O.R) : ∃ b, Tendsto (fun n => (B.mult (u n) x).val a) atTop (𝓝 b) := by
    obtain ⟨K, hk, h⟩ := B.lipschitz a
    obtain ⟨S, hS, hm⟩ := hc x a
    suffices h : CauchySeq (fun n => (B.mult (u n) x).val a) by
      obtain ⟨b, _, hb⟩ := hS _ h (le_principal_iff.mpr
        (show ∀ᶠ n in atTop, (B.mult (u n) x).val a ∈ S from Eventually.of_forall fun n => hm _))
      exact ⟨b, hb⟩
    refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
    obtain ⟨N, hn⟩ := Metric.cauchySeq_iff'.mp hu (ε / K) (by positivity)
    exact ⟨N, fun n hN => (h x _ _).trans_lt ((lt_div_iff₀' hk).mp (hn n hN))⟩
  choose f hf using he
  let y : O.R →ₐ[k] L := {
    toFun := f
    map_zero' := tendsto_nhds_unique (hf 0) (by simp)
    map_one' := tendsto_nhds_unique (hf 1) (by simp)
    map_add' := fun a b => tendsto_nhds_unique (hf (a + b)) (by
      simp only [map_add]; exact (hf a).add (hf b))
    map_mul' := fun a b => tendsto_nhds_unique (hf (a * b)) (by
      simp only [map_mul]; exact (hf a).mul (hf b))
    commutes' := fun a => tendsto_nhds_unique (hf (algebraMap k O.R a)) (by simp)
  }
  refine ⟨⟨y, ?_⟩, hf⟩
  intro a ha
  exact le_of_tendsto ((hf a).sub (tendsto_const_nhds (x := O.atZero L a))).norm
    (Eventually.of_forall fun n => (B.mult (u n) x).property a ha)

theorem tendsto_zero (x : B.Point) {u : ℕ → ℕ}
    (hu : Tendsto (fun n => (u n : L)) atTop (𝓝 0)) (a : O.R) :
    Tendsto (fun n => (B.mult (u n) x).val a) atTop (𝓝 (O.atZero L a)) := by
  obtain ⟨K, hk, h⟩ := B.lipschitz a
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Metric.tendsto_nhds.mp hu (ε / K) (by positivity)] with n hn
  have hm := h x (u n) 0
  rw [B.mult_zero, Nat.cast_zero] at hm
  exact hm.trans_lt ((lt_div_iff₀' hk).mp hn)

/-- When the limiting scalar is one we can identify the limit
even if the field is incomplete. -/
theorem tendsto_one (x : B.Point) {u : ℕ → ℕ}
    (hu : Tendsto (fun n => (u n : L)) atTop (𝓝 1)) (a : O.R) :
    Tendsto (fun n => (B.mult (u n) x).val a) atTop (𝓝 (x.val a)) := by
  obtain ⟨K, hk, h⟩ := B.lipschitz a
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Metric.tendsto_nhds.mp hu (ε / K) (by positivity)] with n hn
  have hm := h x (u n) 1
  rw [B.mult_one, Nat.cast_one] at hm
  exact hm.trans_lt ((lt_div_iff₀' hk).mp hn)

end Disk

end
end SectionConjecture.LogBound.SmallDivision
