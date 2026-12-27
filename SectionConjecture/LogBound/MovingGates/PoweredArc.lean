import SectionConjecture.LogBound.FullRows.Scalar
import SectionConjecture.LogBound.MarkedCharts.ArcEvaluation
import SectionConjecture.LogBound.MovingGates.Substitute

/-!
# The cost of substituting a powered time and error series

The powers in the time and error series are taken in root coordinates. Their
ordinary degrees pay for the substitution.
The argument uses the powers of the local root orders in trperiod.tex 981–1009
and trmark.tex 127–145.
-/

namespace SectionConjecture.LogBound

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux
open scoped BigOperators

namespace MovingGates.Subst

open Arith HahnSeries

variable {J J' K : Type} [Field K] [Fintype J'] [DecidableEq J'] (s : Subst J J' K)
  {e' : J' → ℕ+}

/-- A term in the moving chart with degree at least one in some new ordinary
coordinate has total ordinary degree at least one (§22.3 and §23.2). -/
theorem one_le_depth_newIndicator {a : J' → ℤ} (ha : 0 ≤ a)
    {x : J'} (hx : x ∈ s.new) (he : (e' x : ℤ) ≤ a x) :
    1 ≤ depth e' s.newIndicator a := by
  have hterm : ∀ y, 0 ≤ (s.newIndicator y / (e' y : ℕ)) * (a y : ℝ) :=
    fun y => mul_nonneg
      (div_nonneg (by simp [newIndicator]; split <;> norm_num) (Nat.cast_nonneg _))
      (by exact_mod_cast ha y)
  have hs := Finset.single_le_sum (fun y (_ : y ∈ Finset.univ) => hterm y) (Finset.mem_univ x)
  refine le_trans ?_ hs
  have he' : ((e' x : ℕ) : ℝ) ≤ (a x : ℝ) := by exact_mod_cast he
  rw [newIndicator, ite_eq_left hx, div_mul_eq_mul_div, one_mul,
    le_div_iff₀ (by positivity), one_mul]
  exact he'

/-- The powered time and error terms need a slope increase per ordinary degree.
This pays the negative offset required by `Subst.Fits.pays` without a factor
from the local root orders (§22.3 and §23.2). -/
theorem bill_U_raise_of_power {j : J} (hj : j ∈ s.moved)
    {v : Option Nat.Primes} {σ : K →+* completedAt v} {h : J' → ℝ} {c δ r : ℝ}
    (hδ : 0 ≤ δ) (hcδ : c + r ≤ δ)
    (hpow : ∀ a ∈ (s.U j).support, ∃ x ∈ s.new, (e' x : ℤ) ≤ a x)
    (H : Bill e' v σ h 0 c (s.U j)) :
    Bill e' v σ (h + δ • s.newIndicator) 0 (-r) (s.U j) := by
  refine (bill_slope (d := δ) (fun a ha => ?_) H).mono_b (by linarith)
  obtain ⟨x, hx, he⟩ := hpow a ha
  have hdeg := s.one_le_depth_newIndicator (s.U_supp j hj a ha).1 hx he
  rw [depth_smul]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hdeg hδ

open MarkedCharts

/-- The powered truncation of the arc pays the moving-base substitution at an ordinary
slope increment. The exponents in the roots of time and error are the local root orders
times their ordinary exponents (trperiod 981–1009 and trmark 127–145). -/
theorem bill_U_raise_of_powered_arc {I : Type} [Fintype I] (φ : I ↪ J')
    (t b : I) (ht : φ t ∈ s.new) (hb : φ b ∈ s.new) (n : ℕ) (c : ℕ → K)
    {j : J} (hj : j ∈ s.moved)
    (hU : s.U j = Puiseux.rename φ (sew I K
      ((∑ m ∈ Finset.range (n + 1), MvPowerSeries.C (c m) *
        (MvPowerSeries.X t ^ (e' (φ t) : ℕ)) ^ m) + MvPowerSeries.X b ^ (e' (φ b) : ℕ))))
    {v : Option Nat.Primes} {σ : K →+* completedAt v} {h : J' → ℝ} {C δ r : ℝ}
    (hδ : 0 ≤ δ) (hCδ : C + r ≤ δ)
    (H : Bill e' v σ h 0 C (s.U j)) :
    Bill e' v σ (h + δ • s.newIndicator) 0 (-r) (s.U j) := by
  classical
  refine s.bill_U_raise_of_power hj hδ hCδ (fun a ha => ?_) H
  have ha0 := (s.U_supp j hj a ha).2.1
  simp only [hU, map_add, map_sum] at ha
  rcases support_add_subset _ _ ha with ha | ha
  · have hm : ∃ m ∈ Finset.range (n + 1), a ∈ (Puiseux.rename φ (sew I K
        (MvPowerSeries.C (c m) * (MvPowerSeries.X t ^ (e' (φ t) : ℕ)) ^ m))).support := by
      by_contra! h
      rw [mem_support, coeff_sum] at ha
      apply ha (Finset.sum_eq_zero _)
      intro m hm
      simpa only [mem_support, not_not] using h m hm
    obtain ⟨m, _, hm⟩ := hm
    rw [arc_term, sew_monomial, rename_single] at hm
    have ea := eq_of_mem_support_single hm
    subst a
    have hm : m ≠ 0 := by
      intro hm
      subst m
      apply ha0
      simp
    refine ⟨φ t, ht, ?_⟩
    rw [pad_apply]
    change (e' (φ t) : ℤ) ≤ ((Finsupp.single t ((e' (φ t) : ℕ) * m) t : ℕ) : ℤ)
    rw [Finsupp.single_eq_same]
    exact_mod_cast Nat.le_mul_of_pos_right (e' (φ t) : ℕ) (Nat.pos_of_ne_zero hm)
  · rw [MvPowerSeries.X_pow_eq, sew_monomial, rename_single] at ha
    have ea := eq_of_mem_support_single ha
    subst a
    refine ⟨φ b, hb, ?_⟩
    rw [pad_apply]
    change (e' (φ b) : ℤ) ≤ ((Finsupp.single b (e' (φ b) : ℕ) b : ℕ) : ℤ)
    rw [Finsupp.single_eq_same]

private theorem depth_powered_single {I : Type} [Fintype I] (φ : I ↪ J')
    (h : J' → ℝ) (i : I) (m : ℕ) :
    depth e' h (pad φ (Sew.extend I (Finsupp.single i ((e' (φ i) : ℕ) * m)))) =
      h (φ i) * m := by
  classical
  rw [depth, Fintype.sum_eq_single (φ i)]
  · rw [pad_apply]
    change h (φ i) / (e' (φ i) : ℕ) *
      (((Finsupp.single i ((e' (φ i) : ℕ) * m) i : ℕ) : ℤ) : ℝ) = _
    rw [Finsupp.single_eq_same]
    push_cast
    field_simp
  · intro j hj
    have hz : pad φ (Sew.extend I (Finsupp.single i ((e' (φ i) : ℕ) * m))) j = 0 := by
      by_cases hjφ : j ∈ Set.range φ
      · obtain ⟨l, rfl⟩ := hjφ
        rw [pad_apply]
        change ((Finsupp.single i ((e' (φ i) : ℕ) * m) l : ℕ) : ℤ) = 0
        rw [Finsupp.single_eq_of_ne (fun he => hj (congrArg φ he)), Nat.cast_zero]
      · exact pad_off _ _ hjφ
    rw [hz, Int.cast_zero, mul_zero]

/-- A single ordinary coordinate expressed in its root. Its slope pays
the entire offset independently of the order of that root. -/
theorem bill_powered_coordinate {I : Type} [Fintype I] (φ : I ↪ J') (b : I)
    {v : Option Nat.Primes} {σ : K →+* completedAt v} {h : J' → ℝ} {C : ℝ}
    (hs : 0 ≤ C + h (φ b)) :
    Bill e' v σ h 0 C (Puiseux.rename φ (sew I K (MvPowerSeries.X b ^ (e' (φ b) : ℕ)))) := by
  classical
  rw [MvPowerSeries.X_pow_eq, sew_monomial, rename_single]
  have hm : 0 ≤ Sew.extend I (Finsupp.single b (e' (φ b) : ℕ)) :=
    Sew.extend_nonneg _
  have hdep : depth e' h (pad φ (Sew.extend I (Finsupp.single b (e' (φ b) : ℕ)))) =
      h (φ b) := by
    simpa only [Nat.mul_one, Nat.cast_one, mul_one] using
      (depth_powered_single (e' := e') φ h b 1)
  refine bill_single ?_ ?_
  · simpa only [add_zero, pad_nonneg] using hm
  · simpa only [add_zero, hdep, map_one, norm_one] using
      (Real.one_le_exp_iff.mpr hs)

/-- Price the powered time polynomial and the single error term from the coefficient
bounds of §13 and §23.2. The offset C may be negative.
In ordinary units the time term of degree `m` uses exactly `m` times the time slope. -/
theorem bill_powered_arc_of_add {I : Type} [Fintype I] (φ : I ↪ J') (t b : I) (n : ℕ)
    (c : ℕ → K) {v : Option Nat.Primes} {σ : K →+* completedAt v}
    {h : J' → ℝ} {C : ℝ} (hs : 0 ≤ C + h (φ b))
    (hc : ∀ m ∈ Finset.range (n + 1), ‖σ (c m)‖ ≤ Real.exp (C + h (φ t) * m)) :
    Bill e' v σ h 0 (C + if v = none then Real.log (n + 2) else 0)
      (Puiseux.rename φ (sew I K
        ((∑ m ∈ Finset.range (n + 1), MvPowerSeries.C (c m) *
          (MvPowerSeries.X t ^ (e' (φ t) : ℕ)) ^ m) +
          MvPowerSeries.X b ^ (e' (φ b) : ℕ)))) := by
  classical
  simp only [map_add, map_sum]
  have hterm (m : ℕ) (hm : m ∈ Finset.range (n + 1)) :
      Bill e' v σ h 0 C (Puiseux.rename φ (sew I K
        (MvPowerSeries.C (c m) * (MvPowerSeries.X t ^ (e' (φ t) : ℕ)) ^ m))) := by
    rw [arc_term, sew_monomial, rename_single]
    have hm' : 0 ≤ Sew.extend I (Finsupp.single t ((e' (φ t) : ℕ) * m)) :=
      Sew.extend_nonneg _
    refine bill_single ?_ ?_
    · simpa only [add_zero, pad_nonneg] using hm'
    · simpa only [add_zero, depth_powered_single] using hc m hm
  let B := C + if v = none then Real.log ((n : ℝ) + 1) else 0
  have htime : Bill e' v σ h 0 B
      (∑ m ∈ Finset.range (n + 1), Puiseux.rename φ (sew I K
        (MvPowerSeries.C (c m) * (MvPowerSeries.X t ^ (e' (φ t) : ℕ)) ^ m))) := by
    refine bill_sum hterm ?_ ?_
    · intro hv
      simp only [B, ite_eq_left hv, Finset.sum_const, nsmul_eq_mul, Finset.card_range,
        Nat.cast_add, Nat.cast_one, Real.exp_add, Real.exp_log (by positivity : 0 < (n : ℝ) + 1)]
      exact (mul_comm ((n : ℝ) + 1) (Real.exp C)).le
    · intro hv _ _
      simp [B, hv]
  have herr := bill_powered_coordinate (e' := e') φ b (σ := σ) hs
  refine htime.add herr ?_ ?_
  · intro hv
    simp only [B, ite_eq_left hv, Real.exp_add,
      Real.exp_log (by positivity : 0 < (n : ℝ) + 1),
      Real.exp_log (by positivity : 0 < (n : ℝ) + 2)]
    exact le_of_eq (by ring)
  · intro hv
    simp [B, hv]

/-- Price the powered time polynomial and the single error term from the coefficient
bounds of §13 and §23.2. The cost of the finite sum is an offset at infinity.
In ordinary units the time term of degree `m` uses exactly `m` times the time slope. -/
theorem bill_powered_arc {I : Type} [Fintype I] (φ : I ↪ J') (t b : I) (n : ℕ)
    (c : ℕ → K) {v : Option Nat.Primes} {σ : K →+* completedAt v}
    {h : J' → ℝ} {C : ℝ} (hC : 0 ≤ C) (hb : 0 ≤ h (φ b))
    (hc : ∀ m ∈ Finset.range (n + 1), ‖σ (c m)‖ ≤ Real.exp (C + h (φ t) * m)) :
    Bill e' v σ h 0 (C + if v = none then Real.log (n + 2) else 0)
      (Puiseux.rename φ (sew I K
        ((∑ m ∈ Finset.range (n + 1), MvPowerSeries.C (c m) *
          (MvPowerSeries.X t ^ (e' (φ t) : ℕ)) ^ m) +
          MvPowerSeries.X b ^ (e' (φ b) : ℕ)))) :=
  bill_powered_arc_of_add φ t b n c (add_nonneg hC hb) hc

/-- A power series with no constant term pays a prescribed negative offset.
At a finite place where the positive-degree coefficients are all small, the
time slope can remain zero. At other places charge the increase per degree.
The logarithmic cost of summing the terms occurs only at infinity. -/
theorem bill_powered_arc_pay {I : Type} [Fintype I] (φ : I ↪ J') (t b : I) (n : ℕ)
    (c : ℕ → K) {v : Option Nat.Primes} {σ : K →+* completedAt v}
    {h : J' → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hc : c 0 = 0)
    (hb : A + (if v = none then Real.log (n + 2) else 0) ≤ h (φ b))
    (hp : (v ≠ none ∧ 0 ≤ h (φ t) ∧
        ∀ m : ℕ, 0 < m → m ≤ n → ‖σ (c m)‖ ≤ Real.exp (-A)) ∨
      ∃ B : ℝ, B + (A + if v = none then Real.log (n + 2) else 0) ≤ h (φ t) ∧
        ∀ m : ℕ, 0 < m → m ≤ n → ‖σ (c m)‖ ≤ Real.exp (B * m)) :
    Bill e' v σ h 0 (-A)
      (Puiseux.rename φ (sew I K
        ((∑ m ∈ Finset.range (n + 1), MvPowerSeries.C (c m) *
          (MvPowerSeries.X t ^ (e' (φ t) : ℕ)) ^ m) +
          MvPowerSeries.X b ^ (e' (φ b) : ℕ)))) := by
  let L := if v = none then Real.log ((n : ℝ) + 2) else 0
  have hL : 0 ≤ L := by
    unfold L
    split
    · exact Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
    · exact le_rfl
  have hn : 0 ≤ -(A + L) + h (φ b) := by
    change A + L ≤ h (φ b) at hb
    linarith only [hb]
  rw [show -A = -(A + L) + L by ring]
  refine bill_powered_arc_of_add φ t b n c hn ?_
  intro m hm
  have hmn := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
  obtain rfl | hm := Nat.eq_zero_or_pos m
  · simp only [hc, map_zero, norm_zero]
    exact (Real.exp_pos _).le
  rcases hp with ⟨hv, ht, hcst⟩ | ⟨B, ht, hcst⟩
  · refine (hcst m hm hmn).trans (Real.exp_le_exp.mpr ?_)
    rw [show L = 0 from ite_eq_right hv, add_zero]
    exact le_add_of_nonneg_right (by positivity)
  · refine (hcst m hm hmn).trans (Real.exp_le_exp.mpr ?_)
    change B + (A + L) ≤ h (φ t) at ht
    have hone : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from hm)
    nlinarith only [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) m),
      mul_le_mul_of_nonneg_left hone (add_nonneg hA hL)]

end MovingGates.Subst

end

end SectionConjecture.LogBound
