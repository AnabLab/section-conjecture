import SectionConjecture.LogBound.LocalSeries.Convergence

/-!
# Convergent series at the origin

Trperiod 779–855. Every finite family of convergent series with
zero constant term is uniformly small on a common positive disk.
This permits formal substitutions into functions with an arbitrary
positive radius of convergence.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LocalSeries

noncomputable section

open InverseChart MvPowerSeries Filter Topology

variable {k K J : Type} [Field k] [NormedField K] [IsUltrametricDist K]
  (ψ : k →+* K) (J : Type)

/-- Series admitting a positive radius with bounded rescaled coefficients. -/
def convergent : Subalgebra k (MvPowerSeries J k) where
  carrier := {f | ∃ r : ℝ, 0 < r ∧ ∃ B : ℝ, OnDisk ψ r B f}
  algebraMap_mem' a := ⟨1, zero_lt_one, _, OnDisk.const a⟩
  zero_mem' := ⟨1, zero_lt_one, _, by simpa using (OnDisk.const (ψ := ψ) (J := J) (r := 1) 0)⟩
  one_mem' := ⟨1, zero_lt_one, 1, OnDisk.one⟩
  add_mem' := by
    rintro f g ⟨r, hr, B, hf⟩ ⟨t, ht, A, hg⟩
    have hm := lt_min hr ht
    refine ⟨_, hm, max B A, OnDisk.add ?_ ?_ hm.le⟩
    · exact (hf.mono hm.le (min_le_left ..)).enlarge (le_max_left ..)
    · exact (hg.mono hm.le (min_le_right ..)).enlarge (le_max_right ..)
  mul_mem' := by
    rintro f g ⟨r, hr, B, hf⟩ ⟨t, ht, A, hg⟩
    have hm := lt_min hr ht
    exact ⟨_, hm, _, (hf.mono hm.le (min_le_left ..)).mul (hg.mono hm.le (min_le_right ..)) hm⟩

variable {ψ J} {r a B : ℝ} {f : MvPowerSeries J k}

omit [IsUltrametricDist K] in
theorem OnDisk.shrink (h : OnDisk ψ r B f) (hf : constantCoeff f = 0)
    {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1) : OnDisk ψ (r * c) (B * c) f := by
  have hb := h.nonneg
  intro d
  by_cases hd : d = 0
  · rw [hd, coeff_zero_eq_constantCoeff_apply, hf, map_zero, norm_zero, zero_mul]
    exact mul_nonneg hb hc.le
  rw [mul_pow, ← mul_assoc]
  have hdeg := Nat.pos_of_ne_zero ((Finsupp.degree_eq_zero_iff _).not.mpr hd)
  exact mul_le_mul (h d) (pow_le_of_le_one hc.le hc' hdeg.ne') (pow_nonneg hc.le _) hb

theorem small_disk (h : f ∈ convergent ψ J) (hf : constantCoeff f = 0) (ha : 0 < a) :
    ∃ r : ℝ, 0 < r ∧ OnDisk ψ r a f := by
  obtain ⟨r, hr, B, hB⟩ := h
  have hb := hB.nonneg
  let c := min 1 (a / (B + 1))
  have hc : 0 < c := by unfold c; positivity
  refine ⟨_, mul_pos hr hc, (hB.shrink hf hc (min_le_left ..)).enlarge ?_⟩
  have h' : c * (B + 1) ≤ a := (le_div_iff₀ (by positivity : 0 < B + 1)).mp (min_le_right ..)
  nlinarith

theorem common_disk {I : Type} [Finite I] {u : I → MvPowerSeries J k}
    (h : ∀ i, u i ∈ convergent ψ J) (h₀ : ∀ i, constantCoeff (u i) = 0)
    (ha : 0 < a) : ∃ r : ℝ, 0 < r ∧ ∀ i, OnDisk ψ r a (u i) := by
  have he : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, OnDisk ψ r a (u i) := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨r, hr, hb⟩ := small_disk (h i) (h₀ i) ha
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hr)]
      with t ht ht'
    exact hb.mono (le_of_lt ht) ht'
  exact (eventually_mem_nhdsWithin.and he).exists

end
end SectionConjecture.LogBound.LocalSeries
