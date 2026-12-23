import SectionConjecture.LogBound.SmallDivision.Finite

/-!
# Smaller balls and Lie coordinates under dyadic division

These are the metric assertions just before Proposition 12.1
(`eq:dens5`). The root at a combined level is the successive
canonical root. The absolute values of all logarithm coordinates
and the distances between them are unchanged.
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

variable {p : ℕ}

/-- Points of the ball return to the origin in all regular functions. -/
theorem returns (hp : p.Prime) (hv : ‖(p : L)‖ < 1) (x : B.Point) :
    Returns O (O.toChart.point x.val) := by
  intro s r hr
  have ht : Tendsto (fun i : ℕ => ((p ^ i : ℕ) : L)) atTop (𝓝 0) := by
    simp_rw [Nat.cast_pow]
    exact tendsto_pow_atTop_nhds_zero_of_norm_lt_one hv
  have he (a : O.R) : ∀ᶠ i in atTop, ‖(B.mult (p ^ i) x).val a - O.atZero L a‖ < r := by
    exact (tendsto_iff_norm_sub_tendsto_zero.mp (B.tendsto_zero x ht a)).eventually
      (gt_mem_nhds hr)
  obtain ⟨i, hi⟩ := ((eventually_all_finset s).mpr (fun a _ => he a)).exists
  exact ⟨p ^ i, _, pow_pos hp.pos _, B.point_mult _ _, hi⟩

variable [CharZero L]

omit [Algebra k L] in
theorem norm_power (ho : Odd p) (hv : ‖(p : L)‖ < 1) (r : ℕ) :
    ‖((2 ^ r : ℕ) : L)‖ = 1 := by
  obtain ⟨u, hu, _⟩ := integers ho hv
  have h : ‖(1 : L) / 2‖ ≤ 1 :=
    le_of_tendsto hu.norm (Eventually.of_forall fun _ => norm_natCast_le_one L _)
  have h₂ : ‖(2 : L)‖ = 1 := by
    have ht : 0 < ‖(2 : L)‖ := norm_pos_iff.mpr (by norm_num)
    rw [norm_div, norm_one, div_le_iff₀ ht, one_mul] at h
    exact le_antisymm (by simpa using norm_natCast_le_one L 2) h
  rw [Nat.cast_pow, Nat.cast_ofNat, norm_pow, h₂, one_pow]

variable (hc : B.CompleteMultiples) (ho : Odd p) (hv : ‖(p : L)‖ < 1)

theorem root_add (r s : ℕ) (x : B.Point) :
    B.root hc ho hv (r + s) x = B.root hc ho hv s (B.root hc ho hv r x) := by
  apply (B.bijective hc ho hv (r + s)).1
  rw [B.mult_root, pow_add, ← B.mult_mult, B.mult_root, B.mult_root]

/-- Simultaneous approximation of division by natural multiples. -/
theorem root_tendsto (r : ℕ) :
    ∃ v : ℕ → ℕ, ∀ (x : B.Point) (a : O.R), Tendsto (fun i => (B.mult (v i) x).val a)
      atTop (𝓝 ((B.root hc ho hv r x).val a)) := by
  obtain ⟨u, _, hu⟩ := integers ho hv
  have h : Tendsto (fun i => (((u i) ^ r * 2 ^ r : ℕ) : L)) atTop (𝓝 1) := by
    simp_rw [mul_comm ((u _) ^ r), ← mul_pow, Nat.cast_pow]
    simpa only [one_pow] using hu.pow r
  refine ⟨fun i => u i ^ r, fun x a => ?_⟩
  have he := B.tendsto_one (B.root hc ho hv r x) h a
  simp_rw [← B.mult_mult, B.mult_root] at he
  exact he

/-- There is no increase of radius at any depth. -/
theorem near_root (r : ℕ) (x : B.Point) {t : ℝ} (ht : 0 ≤ t) (hr : t ≤ B.r)
    (hx : Near B.s (O.atZero L) x.val t) :
    Near B.s (O.atZero L) (B.root hc ho hv r x).val t := by
  obtain ⟨v, hv'⟩ := B.root_tendsto hc ho hv r
  intro a ha
  apply le_of_tendsto (((hv' x a).sub (tendsto_const_nhds (x := O.atZero L a))).norm)
  filter_upwards with i
  exact ((B.near_mult _ _ ht hr hx).mono
    (mul_le_of_le_one_left ht (norm_natCast_le_one L _))) a ha

/-- Every regular cotangent coordinate transforms by the same scalar. -/
theorem log_root (r : ℕ) (x : B.Point) {z w : O.R → L}
    (hz : O.HasLog (O.toChart.point x.val) z)
    (hw : O.HasLog (O.toChart.point (B.root hc ho hv r x).val) w) (a : O.R) :
    z a = ((2 ^ r : ℕ) : L) * w a := by
  have h := hw.nsmul (2 ^ r)
  rw [B.point_root] at h
  rw [hz.unique h]
  exact nsmul_eq_mul _ _

theorem norm_log_root (r : ℕ) (x : B.Point) {z w : O.R → L}
    (hz : O.HasLog (O.toChart.point x.val) z)
    (hw : O.HasLog (O.toChart.point (B.root hc ho hv r x).val) w) (a : O.R) :
    ‖w a‖ = ‖z a‖ := by
  rw [B.log_root hc ho hv r x hz hw, norm_mul, norm_power ho hv, one_mul]

theorem dist_log_root (r : ℕ) (x y : B.Point) {z w z' w' : O.R → L}
    (hz : O.HasLog (O.toChart.point x.val) z)
    (hw : O.HasLog (O.toChart.point (B.root hc ho hv r x).val) w)
    (hz' : O.HasLog (O.toChart.point y.val) z')
    (hw' : O.HasLog (O.toChart.point (B.root hc ho hv r y).val) w') (a : O.R) :
    dist (w a) (w' a) = dist (z a) (z' a) := by
  rw [B.log_root hc ho hv r x hz hw, B.log_root hc ho hv r y hz' hw',
    dist_eq_norm_sub, dist_eq_norm_sub, ← mul_sub, norm_mul, norm_power ho hv, one_mul]

end Disk

end
end SectionConjecture.LogBound.SmallDivision
