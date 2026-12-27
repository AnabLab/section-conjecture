import SectionConjecture.LogBound.LocalSeries.DiskGerm

/-!
# Convergence on the open of a regular function

Trperiod 779–855. Normalize the denominator to have constant term
one. Shrink the disk so the remaining part has norm at most one,
then solve the coefficient inequality in increasing total degree.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LocalSeries

open InverseChart MvPowerSeries Finset IsUltrametricDist

variable {k K J : Type} [Field k] [NormedField K] [IsUltrametricDist K]
  {ψ : k →+* K} {r B : ℝ} {x y z : MvPowerSeries J k}

theorem OnDisk.solve (hr : 0 < r) (hx : OnDisk ψ r 1 x) (h₀ : constantCoeff x = 0)
    (hz : OnDisk ψ r B z) (he : y = z + x * y) : OnDisk ψ r B y := by
  classical
  have hb := hz.nonneg
  intro d
  induction d using WellFounded.induction (measure (fun d : J →₀ ℕ => d.degree)).wf with
  | h d ih =>
    rw [he, map_add, map_add]
    refine (mul_le_mul_of_nonneg_right (norm_add_le_max _ _)
      (pow_nonneg hr.le _)).trans ?_
    rw [max_mul_of_nonneg _ _ (pow_nonneg hr.le _)]
    refine max_le (hz d) ?_
    rw [coeff_mul, map_sum, ← le_div_iff₀ (pow_pos hr _)]
    apply norm_sum_le_of_forall_le_of_nonneg (div_nonneg hb (pow_nonneg hr.le _))
    rintro ⟨a, b⟩ hab
    rw [le_div_iff₀ (pow_pos hr _), map_mul]
    by_cases h : a = 0
    · simp [h, h₀, hb]
    have ha := Nat.pos_of_ne_zero ((Finsupp.degree_eq_zero_iff _).not.mpr h)
    have hd : a + b = d := mem_antidiagonal.mp hab
    have hl : b.degree < d.degree := by rw [← hd, map_add]; omega
    have hle := mul_le_mul (hx a) (ih b hl)
      (mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)) zero_le_one
    rw [one_mul] at hle
    rw [norm_mul, ← hd, map_add, pow_add, mul_mul_mul_comm]
    exact hle

theorem quotient (hx : x ∈ convergent ψ J) (hz : z ∈ convergent ψ J)
    (h₀ : constantCoeff x ≠ 0) (he : x * y = z) : y ∈ convergent ψ J := by
  let a := C (σ := J) (constantCoeff x)⁻¹
  have ha : a ∈ convergent ψ J := (convergent ψ J).algebraMap_mem _
  have h : constantCoeff (1 - a * x) = 0 := by
    rw [map_sub, map_one, map_mul, show constantCoeff a = _ from constantCoeff_C _,
      inv_mul_cancel₀ h₀, sub_self]
  obtain ⟨r, hr, hb⟩ := small_disk (sub_mem (one_mem _) (mul_mem ha hx)) h zero_lt_one
  obtain ⟨t, ht, B, hc⟩ := mul_mem ha hz
  have hm := lt_min hr ht
  refine ⟨_, hm, B, OnDisk.solve hm (hb.mono hm.le (min_le_left ..)) h
    (hc.mono hm.le (min_le_right ..)) ?_⟩
  rw [← he]; ring

end SectionConjecture.LogBound.LocalSeries
