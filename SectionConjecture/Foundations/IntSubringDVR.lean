import SectionConjecture.Foundations.CpExtensions
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-!
# `O_E` is a discrete valuation ring

Let `k ⊆ ℂ_p` be discretely valued, `‖kˣ‖ ⊆ p^ℤ`, and `E ⊆ ℂ_p` finite over `k`, of degree `d`.
Then `O_E = {x ∈ E : ‖x‖ ≤ 1}` (`CpExt.intSubring E`) is a discrete valuation ring
(`isDiscreteValuationRing_intSubring`).

For `x ∈ Eˣ` the powers `1, x, …, x^d` are linearly dependent over `k`, so two of the terms of a
vanishing combination have the same norm, and `‖x‖^r ∈ p^ℤ` for some `1 ≤ r ≤ d`
(`exists_pow_norm_eq_zpow`). So `‖x‖^{d!} ∈ p^ℤ`, and an element of least positive exponent is a
uniformizer.
-/

noncomputable section

open IsLocalRing

namespace SectionConjecture.CpExt

variable {p : ℕ} [Fact p.Prime]

/-- `𝒪_{ℂ_p}` is the closed unit ball. -/
theorem mem_padicComplexInt_iff {x : ℂ_[p]} : x ∈ PadicComplexInt p ↔ ‖x‖ ≤ 1 := by
  rw [PadicComplex.norm_eq_norm]
  exact (Valued.toNormedField.norm_le_one_iff (L := ℂ_[p]) (x := x)).symm

variable {k : Type} [Field k] [Algebra k ℂ_[p]]

/-- `O_E` is the closed unit ball of `E`. -/
theorem mem_intSubring_iff {E : IntermediateField k ℂ_[p]} {x : E} :
    x ∈ intSubring p E ↔ ‖(x : ℂ_[p])‖ ≤ 1 :=
  mem_padicComplexInt_iff

/-- The units of `O_E` are the elements of norm `1`. -/
theorem isUnit_intSubring_iff {E : IntermediateField k ℂ_[p]} {z : intSubring p E} :
    IsUnit z ↔ ‖((z : E) : ℂ_[p])‖ = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 := mem_intSubring_iff.1 u.1.2
    have h2 := mem_intSubring_iff.1 u.2.2
    have h3 : ‖((u.1 : E) : ℂ_[p])‖ * ‖((u.2 : E) : ℂ_[p])‖ = 1 := by
      rw [← norm_mul]
      have : ((u.1 : E) : ℂ_[p]) * ((u.2 : E) : ℂ_[p]) = (((u.1 * u.2 : intSubring p E) : E) :
        ℂ_[p]) := rfl
      rw [this, u.val_inv]
      simp
    nlinarith [norm_nonneg ((u.1 : E) : ℂ_[p]), norm_nonneg ((u.2 : E) : ℂ_[p])]
  · intro h
    have hz : (z : E) ≠ 0 := by
      intro h0
      rw [h0] at h
      simp at h
    have hmem : (z : E)⁻¹ ∈ intSubring p E := by
      rw [mem_intSubring_iff, IntermediateField.coe_inv, norm_inv, h, inv_one]
    refine isUnit_iff_exists_inv.2 ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
    change (z : E) * (z : E)⁻¹ = 1
    exact mul_inv_cancel₀ hz

variable (hk : ∀ x : k, x ≠ 0 → ∃ m : ℤ, ‖algebraMap k ℂ_[p] x‖ = (p : ℝ) ^ m)
  (E : IntermediateField k ℂ_[p]) [FiniteDimensional k E]

include hk in
/-- For `x ∈ Eˣ`, some power `‖x‖^r` with `1 ≤ r ≤ [E : k]` lies in `p^ℤ`. -/
theorem exists_pow_norm_eq_zpow {x : E} (hx : x ≠ 0) :
    ∃ r : ℕ, 0 < r ∧ r ≤ Module.finrank k E ∧ ∃ m : ℤ, ‖(x : ℂ_[p])‖ ^ r = (p : ℝ) ^ m := by
  classical
  by_contra H
  push Not at H
  set d := Module.finrank k E
  have hli : ¬ LinearIndependent k (fun i : Fin (d + 1) ↦ x ^ (i : ℕ)) := fun h ↦ by
    have := h.fintype_card_le_finrank
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨g, hg, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.1 hli
  set f : Fin (d + 1) → ℂ_[p] := fun i ↦ algebraMap k ℂ_[p] (g i) * (x : ℂ_[p]) ^ (i : ℕ)
  set s := Finset.univ.filter fun i ↦ g i ≠ 0
  have hsum : ∑ i ∈ s, f i = 0 := by
    rw [Finset.sum_filter_of_ne (fun i _ h ↦ by
      contrapose! h
      simp [f, h])]
    have := congrArg (fun y : E ↦ (y : ℂ_[p])) hg
    simpa [f, Algebra.smul_def, IntermediateField.coe_sum] using this
  have hx' : (x : ℂ_[p]) ≠ 0 := by exact_mod_cast hx
  have hnorm (i : Fin (d + 1)) (hi : g i ≠ 0) :
      ∃ m : ℤ, ‖f i‖ = (p : ℝ) ^ m * ‖(x : ℂ_[p])‖ ^ (i : ℕ) := by
    obtain ⟨m, hm⟩ := hk _ hi
    exact ⟨m, by simp [f, norm_mul, norm_pow, hm]⟩
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpair : Set.Pairwise (s : Set (Fin (d + 1))) fun i j ↦ ‖f i‖ ≠ ‖f j‖ := by
    have key : ∀ i ∈ s, ∀ j ∈ s, (i : ℕ) < j → ‖f i‖ ≠ ‖f j‖ := by
      intro i hi j hj hij heq
      obtain ⟨mi, hmi⟩ := hnorm i (Finset.mem_filter.1 hi).2
      obtain ⟨mj, hmj⟩ := hnorm j (Finset.mem_filter.1 hj).2
      have hxpos : 0 < ‖(x : ℂ_[p])‖ := norm_pos_iff.2 hx'
      have hr : 0 < (j : ℕ) - i := by omega
      have hrd : (j : ℕ) - i ≤ d := by omega
      refine H _ hr hrd (mi - mj) ?_
      have hsplit : ‖(x : ℂ_[p])‖ ^ (j : ℕ) = ‖(x : ℂ_[p])‖ ^ (i : ℕ) *
          ‖(x : ℂ_[p])‖ ^ ((j : ℕ) - i) := by
        rw [← pow_add]; congr 1; omega
      rw [hmi, hmj, hsplit] at heq
      have hxi : 0 < ‖(x : ℂ_[p])‖ ^ (i : ℕ) := pow_pos hxpos _
      have hpj : 0 < (p : ℝ) ^ mj := zpow_pos hp0 _
      rw [zpow_sub₀ hp0.ne', eq_div_iff hpj.ne']
      have := mul_left_cancel₀ hxi.ne' (by linear_combination heq :
        ‖(x : ℂ_[p])‖ ^ (i : ℕ) * (p : ℝ) ^ mi = ‖(x : ℂ_[p])‖ ^ (i : ℕ) *
          (‖(x : ℂ_[p])‖ ^ ((j : ℕ) - i) * (p : ℝ) ^ mj))
      linarith
    intro i hi j hj hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · exact key i hi j hj h
    · exact (key j hj i hi h).symm
  have hne : s.Nonempty := ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi₀⟩⟩
  have := IsUltrametricDist.norm_sum_eq_sup'_of_pairwise_ne hne hpair
  rw [hsum, norm_zero] at this
  obtain ⟨i, hi, hieq⟩ := Finset.exists_mem_eq_sup' hne fun i ↦ ‖f i‖
  rw [hieq] at this
  obtain ⟨m, hm⟩ := hnorm i (Finset.mem_filter.1 hi).2
  rw [hm] at this
  have : 0 < (p : ℝ) ^ m * ‖(x : ℂ_[p])‖ ^ (i : ℕ) :=
    mul_pos (zpow_pos hp0 _) (pow_pos (norm_pos_iff.2 hx') _)
  linarith


include hk in
/-- For `x ∈ Eˣ`, `‖x‖^{d!} ∈ p^ℤ`, where `d = [E : k]`. -/
theorem exists_norm_pow_factorial_eq_zpow {x : E} (hx : x ≠ 0) :
    ∃ m : ℤ, ‖(x : ℂ_[p])‖ ^ (Module.finrank k E).factorial = (p : ℝ) ^ m := by
  obtain ⟨r, hr, hrd, m, hm⟩ := exists_pow_norm_eq_zpow hk E hx
  obtain ⟨c, hc⟩ := Nat.dvd_factorial hr hrd
  exact ⟨m * c, by rw [hc, pow_mul, hm, zpow_mul, zpow_natCast]⟩

/-- `‖p‖ = p⁻¹` in `ℂ_p`. -/
theorem norm_natCast_p : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  have := PadicComplex.norm_extends' p (p : ℚ_[p])
  simp at this ⊢
  exact this

include hk in
/-- `O_E` is a discrete valuation ring, for `E` finite over a discretely valued `k ⊆ ℂ_p`. -/
theorem isDiscreteValuationRing_intSubring : IsDiscreteValuationRing (intSubring p E) := by
  classical
  set N := (Module.finrank k E).factorial
  have hN : 0 < N := Nat.factorial_pos _
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hinj := zpow_right_injective₀ hp0 hp1.ne'
  have hint : ∀ x : E, x ≠ 0 → ‖(x : ℂ_[p])‖ ≤ 1 →
      ∃ a : ℕ, ‖(x : ℂ_[p])‖ ^ N = (p : ℝ) ^ (-(a : ℤ)) := by
    intro x hx hle
    obtain ⟨m, hm⟩ := exists_norm_pow_factorial_eq_zpow hk E hx
    have hm1 : (p : ℝ) ^ m ≤ 1 := hm ▸ pow_le_one₀ (norm_nonneg _) hle
    have : m ≤ 0 := by
      by_contra h
      exact absurd hm1 (not_le.2 (one_lt_zpow₀ hp1 (by omega)))
    exact ⟨(-m).toNat, by rw [hm]; congr 1; omega⟩
  have hone : ∀ x : E, ‖(x : ℂ_[p])‖ ^ N = 1 → ‖(x : ℂ_[p])‖ = 1 := fun x h ↦
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN.ne').1 h
  have hP : ∃ a : ℕ, 0 < a ∧ ∃ x : E, x ≠ 0 ∧ ‖(x : ℂ_[p])‖ ^ N = (p : ℝ) ^ (-(a : ℤ)) := by
    refine ⟨N, hN, (p : E), by exact_mod_cast (Fact.out : p.Prime).ne_zero, ?_⟩
    rw [show (((p : E) : ℂ_[p])) = (p : ℂ_[p]) by simp, norm_natCast_p, inv_pow, ← zpow_natCast,
      ← zpow_neg]
  obtain ⟨ha₀, π, hπ0, hπ⟩ := Nat.find_spec hP
  have hmin : ∀ a : ℕ, 0 < a → a < Nat.find hP → ∀ x : E, x ≠ 0 →
      ‖(x : ℂ_[p])‖ ^ N ≠ (p : ℝ) ^ (-(a : ℤ)) := fun a ha hlt x hx h ↦
    Nat.find_min hP hlt ⟨ha, x, hx, h⟩
  have hπ1 : ‖(π : ℂ_[p])‖ ≤ 1 := by
    refine (pow_le_one_iff_of_nonneg (norm_nonneg _) hN.ne').1 ?_
    rw [hπ]
    exact zpow_le_one_of_nonpos₀ hp1.le (by omega)
  let π' : intSubring p E := ⟨π, mem_intSubring_iff.2 hπ1⟩
  have hunit : ∀ z : intSubring p E, (z : E) ≠ 0 → ‖((z : E) : ℂ_[p])‖ ^ N = 1 → IsUnit z :=
    fun z _ h ↦ isUnit_intSubring_iff.2 (hone _ h)
  refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization ⟨π', ?_, ?_⟩
  · refine Irreducible.mk (fun h ↦ ?_) (fun a b hab ↦ ?_)
    · have := isUnit_intSubring_iff.1 h
      change ‖(π : ℂ_[p])‖ = 1 at this
      rw [this, one_pow] at hπ
      have := hinj (hπ.symm.trans (zpow_zero _).symm)
      omega
    · have hab' : (π : E) = (a : E) * (b : E) := congrArg Subtype.val hab
      have ha0 : (a : E) ≠ 0 := fun h ↦ hπ0 (by rw [hab', h, zero_mul])
      have hb0 : (b : E) ≠ 0 := fun h ↦ hπ0 (by rw [hab', h, mul_zero])
      obtain ⟨α, hα⟩ := hint _ ha0 (mem_intSubring_iff.1 a.2)
      obtain ⟨β, hβ⟩ := hint _ hb0 (mem_intSubring_iff.1 b.2)
      have hsum : α + β = Nat.find hP := by
        have h1 : ‖(π : ℂ_[p])‖ ^ N = ‖((a : E) : ℂ_[p])‖ ^ N * ‖((b : E) : ℂ_[p])‖ ^ N := by
          rw [← mul_pow, ← norm_mul, hab']
          rfl
        rw [hπ, hα, hβ, ← zpow_add₀ hp0.ne'] at h1
        have := hinj h1
        omega
      rcases Nat.eq_zero_or_pos α with h0 | hpos
      · left
        exact hunit a ha0 (by rw [hα, h0]; simp)
      · right
        rcases Nat.eq_zero_or_pos β with h0' | hpos'
        · exact hunit b hb0 (by rw [hβ, h0']; simp)
        · exact absurd hα (hmin α hpos (by omega) _ ha0)
  · intro x hx
    have hx0 : (x : E) ≠ 0 := fun h ↦ hx (Subtype.ext h)
    obtain ⟨a, ha⟩ := hint _ hx0 (mem_intSubring_iff.1 x.2)
    set a₀ := Nat.find hP
    set n := a / a₀
    set y : E := (x : E) / (π : E) ^ n
    have hπn : (π : E) ^ n ≠ 0 := pow_ne_zero _ hπ0
    have hy0 : y ≠ 0 := div_ne_zero hx0 hπn
    have hyN : ‖(y : ℂ_[p])‖ ^ N = (p : ℝ) ^ (-((a % a₀ : ℕ) : ℤ)) := by
      have hdiv : (a : ℤ) = a₀ * n + (a % a₀ : ℕ) := by
        have := Nat.div_add_mod a a₀
        exact_mod_cast this.symm
      have h1 : ‖(y : ℂ_[p])‖ ^ N * (‖(π : ℂ_[p])‖ ^ N) ^ n = ‖((x : E) : ℂ_[p])‖ ^ N := by
        rw [← pow_mul, mul_comm N n, pow_mul, ← mul_pow, ← norm_pow, ← norm_mul]
        congr 3
        change ((y * (π : E) ^ n : E) : ℂ_[p]) = _
        rw [div_mul_cancel₀ _ hπn]
      have h2 : ((p : ℝ) ^ (-(a₀ : ℤ))) ^ n = (p : ℝ) ^ (-(a₀ : ℤ) * n) := by
        rw [zpow_mul, zpow_natCast]
      have h3 : (p : ℝ) ^ (-(a : ℤ)) =
          (p : ℝ) ^ (-((a % a₀ : ℕ) : ℤ)) * (p : ℝ) ^ (-(a₀ : ℤ) * n) := by
        rw [← zpow_add₀ hp0.ne', hdiv]
        congr 1
        ring
      rw [hπ, ha, h2, h3] at h1
      exact mul_right_cancel₀ (zpow_pos hp0 _).ne' h1
    have hb : a % a₀ = 0 := by
      by_contra hb
      exact hmin _ (Nat.pos_of_ne_zero hb) (Nat.mod_lt _ ha₀) _ hy0 hyN
    rw [hb] at hyN
    have hy1 : ‖(y : ℂ_[p])‖ = 1 := hone _ (by rw [hyN]; simp)
    let y' : intSubring p E := ⟨y, mem_intSubring_iff.2 hy1.le⟩
    obtain ⟨u, hu⟩ := isUnit_intSubring_iff.2 (show ‖((y' : E) : ℂ_[p])‖ = 1 from hy1)
    refine ⟨n, u, Subtype.ext ?_⟩
    rw [hu]
    change (π : E) ^ n * y = x
    rw [mul_div_cancel₀ _ hπn]

end SectionConjecture.CpExt
