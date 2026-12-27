import SectionConjecture.Phase2.NodeAnnulusLaurent

/-!
# Laurent tails of a function of absolute value one on a node annulus

The estimate of §5 of *The p-adic section conjecture* (6 October 2026), proof of
`prop:arbitrary-roots`, lines 150–167, with `lem:annular-unit` of §4. A function `G` of the
cyclic cover `z ^ ℓ = t (t - 1) / (t - α)` with `|G| = 1` on a node annulus over `|α| < |t| < 1`
is `c (1 + h)` there, where `c` is a constant and the coefficients of `h = ∑_{n ≠ 0} hₙ tⁿ`
satisfy `|hₙ| ≤ 1` and `|h₋ₙ| ≤ |α| ^ n` for `n > 0`: the constant term dominates at every
radius, and one takes the limit at the two ends of the annulus. So the positive and negative
tails are `t` and `α/t` times functions bounded by one.
-/

namespace SectionConjecture.Phase2

open Polynomial
open scoped IntermediateField Pointwise

namespace NodeAnnulus

section Ordered

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

/-- If `p s ^ i ≤ s ^ N` with `s > 0` and `i ≤ N`, then `p ≤ s ^ (N - i)`. -/
theorem le_pow_of_mul_pow_le {p s : Γ} (hs : 0 < s) {i N : ℕ} (hi : i ≤ N)
    (h : p * s ^ i ≤ s ^ N) : p ≤ s ^ (N - i) := by
  rw [← Nat.sub_add_cancel hi, pow_add] at h
  simpa using le_of_mul_le_mul_right h (pow_pos hs i)

/-- If `p s ^ i ≤ s ^ N` with `s > 0` and `N ≤ i`, then `p s ^ (i - N) ≤ 1`. -/
theorem mul_pow_le_one_of_mul_pow_le {p s : Γ} (hs : 0 < s) {i N : ℕ} (hi : N ≤ i)
    (h : p * s ^ i ≤ s ^ N) : p * s ^ (i - N) ≤ 1 := by
  rw [← Nat.sub_add_cancel hi, pow_add, ← mul_assoc] at h
  exact le_of_mul_le_mul_right (by simpa using h) (pow_pos hs N)

end Ordered

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

namespace IsCyclicCover

variable {W : ValuationSubring L} {t z : L} {α η : K} {ℓ : ℕ} {ρ₁ ρ₂ : K}

/-- A function of value one on an open node annulus admits, on each closed subannulus,
a Laurent approximation `c (1 + t P(t) + (α/t) R(α/t))` with `|c| = 1` and both tail
polynomials bounded by one. This is the endpoint coefficient estimate of §5,
`prop:arbitrary-roots`, using §4, `lem:annular-unit`, of *The p-adic section conjecture*
(6 October 2026). -/
theorem exists_laurent [IsAlgClosed K] [IsAlgClosed L] [Algebra.IsAlgebraic K⟮t⟯ L]
    [CharZero L] (D : IsCyclicCover W t z α η ℓ)
    (h₂ : W.valuation (algebraMap K L α) < W.valuation (algebraMap K L ρ₂))
    (h₂₁ : W.valuation (algebraMap K L ρ₂) ≤ W.valuation (algebraMap K L ρ₁))
    (h₁ : W.valuation (algebraMap K L ρ₁) < 1) {G : L} (hG : G ∈ K⟮t⟯⟮z⟯)
    (hG1 : ∀ V ∈ annulus W t z α η, V.valuation G = 1) {ε : K} (hε : ε ≠ 0) :
    ∃ (c : K) (P R : K[X]), W.valuation (algebraMap K L c) = 1 ∧
      (∀ V : ValuationSubring L, SameConst K W V →
        V.valuation (algebraMap K L ρ₂) ≤ V.valuation t →
        V.valuation t ≤ V.valuation (algebraMap K L ρ₁) →
          V.valuation (aeval t P) ≤ 1 ∧ V.valuation (aeval (algebraMap K L α / t) R) ≤ 1) ∧
      ∀ V ∈ closedAnnulus W t z α η ρ₁ ρ₂,
        V.valuation (G - algebraMap K L c * (1 + t * aeval t P +
          algebraMap K L α / t * aeval (algebraMap K L α / t) R)) ≤
            V.valuation (algebraMap K L ε) := by
  let w : Valuation K W.ValueGroup := W.valuation.comap (algebraMap K L)
  change w α < w ρ₂ at h₂
  change w ρ₂ ≤ w ρ₁ at h₂₁
  change w ρ₁ < 1 at h₁
  have hα1 : w α < 1 := D.lt_one
  have hα0 : 0 < w α := (Valuation.pos_iff _).mpr D.ne_zero
  have hρ₂0 : 0 < w ρ₂ := hα0.trans h₂
  have hρ₁0 : 0 < w ρ₁ := hρ₂0.trans_le h₂₁
  -- a larger closed annulus
  obtain ⟨σ₁, hσ₁⟩ := IsAlgClosed.exists_pow_nat_eq ρ₁ two_pos
  obtain ⟨σ₂, hσ₂⟩ := IsAlgClosed.exists_pow_nat_eq (α * ρ₂) two_pos
  have hs₁ : w σ₁ ^ 2 = w ρ₁ := by rw [← map_pow, hσ₁]
  have hs₂ : w σ₂ ^ 2 = w α * w ρ₂ := by rw [← map_pow, hσ₂, map_mul]
  have hσ₁0 : 0 < w σ₁ := by
    refine zero_lt_iff.mpr fun h ↦ hρ₁0.ne' ?_
    rw [← hs₁, h, zero_pow two_ne_zero]
  have hσ₂0 : 0 < w σ₂ := by
    refine zero_lt_iff.mpr fun h ↦ (mul_pos hα0 hρ₂0).ne' ?_
    rw [← hs₂, h, zero_pow two_ne_zero]
  have hσ₁1 : w σ₁ < 1 := (pow_lt_one_iff_of_nonneg zero_le two_ne_zero).mp (hs₁ ▸ h₁)
  have hρσ₁ : w ρ₁ < w σ₁ := by
    rw [← hs₁, sq]
    exact mul_lt_of_lt_one_right hσ₁0 hσ₁1
  have hασ₂ : w α < w σ₂ := by
    refine lt_of_pow_lt_pow_left₀ 2 zero_le ?_
    rw [hs₂, sq]
    exact mul_lt_mul_of_pos_left h₂ hα0
  have hσρ₂ : w σ₂ < w ρ₂ := by
    refine lt_of_pow_lt_pow_left₀ 2 zero_le ?_
    rw [hs₂, sq]
    exact mul_lt_mul_of_pos_right h₂ hρ₂0
  have hσ₂₁ : w σ₂ < w σ₁ := (hσρ₂.trans_le h₂₁).trans hρσ₁
  obtain ⟨ε₀, hε₀, hε₀v⟩ := exists_min_const W ε α
  have hε₀0 : ε₀ ≠ 0 := by rcases hε₀ with rfl | rfl <;> [exact hε; exact D.ne_zero]
  have hε₀α : w ε₀ ≤ w α := (hε₀v W fun _ ↦ Iff.rfl).2
  have hε₀1 : w ε₀ < 1 := hε₀α.trans_lt hα1
  -- approximation by a Laurent polynomial on a closed annulus
  have happ (r₁ r₂ : K) (hr₂ : w α < w r₂) (hr₁ : w r₁ < 1) : ∃ (n : ℕ) (P : K[X]),
      ∀ V ∈ closedAnnulus W t z α η r₁ r₂,
        V.valuation (G - t⁻¹ ^ (n + 1) * aeval t P) ≤ V.valuation (algebraMap K L ε₀) := by
    obtain ⟨f, hf, hfv⟩ := D.approx_of_bdd hr₂ hr₁ hG
      (.of_le_one fun V hV ↦ (hG1 V hV.1).le) ε₀ hε₀0
    obtain ⟨N, P, rfl⟩ := exists_eq_inv_pow_mul_aeval D.transcendental.ne_zero hf
    refine ⟨N, X * P, fun V hV ↦ ?_⟩
    have ht0 := D.transcendental.ne_zero
    rw [show t⁻¹ ^ (N + 1) * aeval t (X * P) = t⁻¹ ^ N * aeval t P by
      rw [map_mul, aeval_X, pow_succ]; field_simp]
    exact hfv V hV
  obtain ⟨n, P, hP⟩ := happ σ₁ σ₂ hασ₂ hσ₁1
  have hbd {ρ : K} (h : w σ₂ ≤ w ρ) (h' : w ρ ≤ w σ₁) (i : ℕ) :
      w (P.coeff i) * w ρ ^ i ≤ w ρ ^ (n + 1) :=
    D.valuation_coeff_le hG1 hε₀1 hP (hασ₂.trans_le h) (h'.trans_lt hσ₁1) h h' i
  -- the coefficients on the two sides
  have hpos (i : ℕ) : w (P.coeff (n + 2 + i)) * w σ₁ ^ (i + 1) ≤ 1 := by
    have := mul_pow_le_one_of_mul_pow_le hσ₁0 (by omega) (hbd hσ₂₁.le le_rfl (n + 2 + i))
    rwa [show n + 2 + i - (n + 1) = i + 1 by omega] at this
  have hneg (i : ℕ) (hi : i ≤ n) : w (P.coeff (n - i)) ≤ w σ₂ ^ (i + 1) := by
    have := le_pow_of_mul_pow_le hσ₂0 (by omega) (hbd le_rfl hσ₂₁.le (n - i))
    rwa [show n + 1 - (n - i) = i + 1 by omega] at this
  -- the constant term has absolute value one
  have hc : w (P.coeff (n + 1)) = 1 := by
    refine le_antisymm ?_ (not_lt.mp fun hlt ↦ ?_)
    · simpa using mul_pow_le_one_of_mul_pow_le hσ₁0 le_rfl (hbd hσ₂₁.le le_rfl (n + 1))
    obtain ⟨V, hV, hVt, -⟩ := D.exists_gauss_point_zero (ρ := ρ₁) (h₂.trans_le h₂₁) h₁
    have hVc := hV.2.1
    have hsmall (i : ℕ) : w (P.coeff i) * w ρ₁ ^ i < w ρ₁ ^ (n + 1) := by
      rcases lt_trichotomy i (n + 1) with hi | rfl | hi
      · have h3 := le_pow_of_mul_pow_le hσ₂0 hi.le (hbd le_rfl hσ₂₁.le i)
        calc w (P.coeff i) * w ρ₁ ^ i ≤ w σ₂ ^ (n + 1 - i) * w ρ₁ ^ i := mul_le_mul_left h3 _
          _ < w ρ₁ ^ (n + 1 - i) * w ρ₁ ^ i := by
              refine mul_lt_mul_of_pos_right ?_ (pow_pos hρ₁0 _)
              exact pow_lt_pow_left₀ (hσρ₂.trans_le h₂₁) zero_le (by omega)
          _ = w ρ₁ ^ (n + 1) := by rw [← pow_add]; congr 1; omega
      · exact mul_lt_of_lt_one_left (pow_pos hρ₁0 _) hlt
      · have h3 := mul_pow_le_one_of_mul_pow_le hσ₁0 hi.le (hbd hσ₂₁.le le_rfl i)
        have h4 : w (P.coeff i) * w ρ₁ ^ (i - (n + 1)) < 1 := by
          rcases eq_or_ne (w (P.coeff i)) 0 with h0 | h0
          · simp [h0]
          refine lt_of_lt_of_le (mul_lt_mul_of_pos_left ?_ (zero_lt_iff.mpr h0)) h3
          exact pow_lt_pow_left₀ hρσ₁ zero_le (by omega)
        calc w (P.coeff i) * w ρ₁ ^ i =
              w (P.coeff i) * w ρ₁ ^ (i - (n + 1)) * w ρ₁ ^ (n + 1) := by
              rw [mul_assoc, ← pow_add]; congr 2; omega
          _ < w ρ₁ ^ (n + 1) := mul_lt_of_lt_one_left (pow_pos hρ₁0 _) h4
    have h5 : V.valuation (aeval t P) < V.valuation (algebraMap K L (ρ₁ ^ (n + 1))) := by
      rw [aeval_eq_sum_range]
      refine V.valuation.map_sum_lt ?_ fun i _ ↦ ?_
      · exact (Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr
          (pow_ne_zero _ ((Valuation.pos_iff w).mp hρ₁0)))
      · rw [Algebra.smul_def, map_mul, map_pow, hVt, ← map_pow, ← map_mul, ← map_pow, ← map_mul]
        apply (hVc.isEquiv.lt_iff_lt (x := P.coeff i * ρ₁ ^ i) (y := ρ₁ ^ (n + 1))).mpr
        change w (P.coeff i * ρ₁ ^ i) < w (ρ₁ ^ (n + 1))
        rw [map_mul, map_pow, map_pow]
        exact hsmall i
    have h6 : V.valuation (t⁻¹ ^ (n + 1) * aeval t P) = 1 := by
      rw [← hG1 V hV]
      refine V.valuation.map_eq_of_sub_lt ?_
      rw [V.valuation.map_sub_swap, hG1 V hV]
      exact (hP V ⟨hV, by rw [hVt]; exact (hVc.isEquiv.le_iff_le).mpr (hσρ₂.le.trans h₂₁),
        by rw [hVt]; exact (hVc.isEquiv.le_iff_le).mpr hρσ₁.le⟩).trans_lt
        ((hVc.isEquiv.lt_one_iff_lt_one).mpr hε₀1)
    rw [map_mul, map_pow, map_inv₀, hVt, inv_pow, ← map_pow, ← map_pow] at h6
    have h7 := (inv_mul_eq_one₀ ((zero_le.trans_lt h5).ne')).mp h6
    exact h5.ne h7.symm
  have hc0 : P.coeff (n + 1) ≠ 0 := fun h ↦ by simp [h] at hc
  -- the coefficient of `t` is integral
  have hsharp₁ : w (P.coeff (n + 2)) ≤ 1 := by
    by_contra! hlt
    set a := P.coeff (n + 2)
    have ha0 : 0 < w a := zero_lt_one.trans hlt
    obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_pow_nat_eq a⁻¹ two_pos
    have hτ' : w τ ^ 2 = (w a)⁻¹ := by rw [← map_pow, hτ, map_inv₀]
    have hτ1 : w τ < 1 := (pow_lt_one_iff_of_nonneg zero_le two_ne_zero).mp
      (by rw [hτ']; exact inv_lt_one_of_one_lt₀ hlt)
    have h3 : w a * w σ₁ ≤ 1 := by simpa using hpos 0
    have hσ₁τ : w σ₁ ≤ w τ := by
      refine le_of_pow_le_pow_left₀ two_ne_zero zero_le ?_
      rw [hτ']
      refine (pow_le_of_le_one zero_le hσ₁1.le two_ne_zero).trans ?_
      rwa [← one_div, le_div_iff₀ ha0, mul_comm]
    have hτ0 : 0 < w τ := hσ₁0.trans_le hσ₁τ
    obtain ⟨n', P', hP'⟩ := happ τ σ₂ hασ₂ hτ1
    have h4 : w (P'.coeff (n' + 2)) * w τ ≤ 1 := by
      have := mul_pow_le_one_of_mul_pow_le hτ0 (by omega) (D.valuation_coeff_le hG1 hε₀1 hP'
        (hασ₂.trans_le (hσ₂₁.le.trans hσ₁τ)) hτ1 (hσ₂₁.le.trans hσ₁τ) le_rfl (n' + 2))
      rwa [show n' + 2 - (n' + 1) = 1 by omega, pow_one] at this
    have h5 : w (P'.coeff (n' + 2)) < w a := by
      refine lt_of_mul_lt_mul_right (h4.trans_lt ?_) (zero_le (a := w τ))
      refine lt_of_lt_of_le ((one_lt_inv₀ hτ0).mpr hτ1) (le_of_eq ?_)
      rw [← inv_inv (w a), ← hτ']
      field_simp
    have h6 : w (a - P'.coeff (n' + 2)) < 1 := by
      have := D.valuation_coeff_sub_le hP hP' (ρ := σ₁) (hασ₂.trans hσ₂₁) hσ₁1 hσ₂₁.le le_rfl
        hσ₂₁.le hσ₁τ (i := n + 2) (j := n' + 2) (by omega)
      change w (a - P'.coeff (n' + 2)) * w σ₁ ^ (n + 2) ≤ w ε₀ * w σ₁ ^ (n + 1) at this
      rw [pow_succ _ (n + 1), ← mul_assoc, mul_right_comm] at this
      have h7 := le_of_mul_le_mul_right this (pow_pos hσ₁0 _)
      refine lt_of_mul_lt_mul_right (h7.trans_lt ?_) (zero_le (a := w σ₁))
      rw [one_mul]
      exact hε₀α.trans_lt (hασ₂.trans hσ₂₁)
    have h8 : w a < w a := by
      conv_lhs => rw [← sub_add_cancel a (P'.coeff (n' + 2))]
      exact w.map_add_lt (h6.trans hlt) h5
    exact h8.false
  -- the coefficient of `t⁻¹` is at most `|α|`
  have hsharp₂ : w (P.coeff n) ≤ w α := by
    by_contra! hlt
    set a := P.coeff n
    have ha0 : 0 < w a := hα0.trans hlt
    obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_pow_nat_eq (α * a) two_pos
    have hτ' : w τ ^ 2 = w α * w a := by rw [← map_pow, hτ, map_mul]
    have h3 : w a ≤ w σ₂ := by simpa using hneg 0 (Nat.zero_le _)
    have hτσ₂ : w τ ≤ w σ₂ := by
      refine le_of_pow_le_pow_left₀ two_ne_zero zero_le ?_
      rw [hτ', sq]
      exact mul_le_mul' hασ₂.le h3
    have hατ : w α < w τ := by
      refine lt_of_pow_lt_pow_left₀ 2 zero_le ?_
      rw [hτ', sq]
      exact mul_lt_mul_of_pos_left hlt hα0
    have hτa : w τ < w a := by
      refine lt_of_pow_lt_pow_left₀ 2 zero_le ?_
      rw [hτ', sq]
      exact mul_lt_mul_of_pos_right hlt ha0
    have hτ0 : 0 < w τ := hα0.trans hατ
    obtain ⟨n', P', hP'⟩ := happ σ₁ τ hατ hσ₁1
    have h4 : w (P'.coeff n') ≤ w τ := by
      have := le_pow_of_mul_pow_le hτ0 (by omega) (D.valuation_coeff_le hG1 hε₀1 hP'
        hατ (hτσ₂.trans_lt (hσ₂₁.trans hσ₁1)) le_rfl (hτσ₂.trans hσ₂₁.le) n')
      rwa [show n' + 1 - n' = 1 by omega, pow_one] at this
    have h6 : w (a - P'.coeff n') < w a := by
      have := D.valuation_coeff_sub_le hP hP' (ρ := σ₂) hασ₂ (hσ₂₁.trans hσ₁1) le_rfl hσ₂₁.le
        hτσ₂ hσ₂₁.le (i := n) (j := n') (by omega)
      change w (a - P'.coeff n') * w σ₂ ^ n ≤ w ε₀ * w σ₂ ^ (n + 1) at this
      rw [pow_succ' _ n, ← mul_assoc] at this
      have h7 := le_of_mul_le_mul_right this (pow_pos hσ₂0 _)
      refine (h7.trans (mul_le_of_le_one_right zero_le (hσ₂₁.trans hσ₁1).le)).trans_lt ?_
      exact hε₀α.trans_lt hlt
    have h8 : w a < w a := by
      conv_lhs => rw [← sub_add_cancel a (P'.coeff n')]
      exact w.map_add_lt h6 (h4.trans_lt hτa)
    exact h8.false
  refine ⟨P.coeff (n + 1), ∑ i ∈ Finset.range (P.natDegree + 1),
      C (P.coeff (n + 2 + i) / P.coeff (n + 1)) * X ^ i, ∑ i ∈ Finset.range (n + 1),
      C (P.coeff (n - i) / (P.coeff (n + 1) * α ^ (i + 1))) * X ^ i, hc,
      fun V hVc hV₂ hV₁ ↦ ⟨?_, ?_⟩, fun V hV ↦ ?_⟩
  · -- the positive tail
    rw [map_sum]
    refine V.valuation.map_sum_le fun i _ ↦ ?_
    rw [map_mul, aeval_C, map_pow, aeval_X, map_mul, map_pow]
    refine (mul_le_mul_right (pow_le_pow_left₀ zero_le hV₁ i) _).trans ?_
    rw [← map_pow, ← map_pow, ← map_mul, ← map_mul]
    apply (hVc.isEquiv.le_one_iff_le_one
      (x := P.coeff (n + 2 + i) / P.coeff (n + 1) * ρ₁ ^ i)).mpr
    change w (_ * _) ≤ 1
    rw [map_mul, map_div₀, hc, div_one, map_pow]
    rcases i with _ | i
    · simpa using hsharp₁
    · refine le_trans (mul_le_mul_right ?_ _) (hpos (i + 1))
      rw [← hs₁, ← pow_mul]
      exact pow_le_pow_right_of_le_one' hσ₁1.le (by omega)
  · -- the negative tail
    rw [map_sum]
    refine V.valuation.map_sum_le fun i hi ↦ ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h3 : V.valuation (algebraMap K L α / t) ≤ V.valuation (algebraMap K L (α / ρ₂)) := by
      rw [map_div₀, map_div₀, map_div₀, div_eq_mul_inv, div_eq_mul_inv]
      refine mul_le_mul_right (inv_anti₀ ((Valuation.pos_iff _).mpr
        ((_root_.map_ne_zero _).mpr ((Valuation.pos_iff w).mp hρ₂0))) hV₂) _
    rw [map_mul, aeval_C, map_pow, aeval_X, map_mul, map_pow]
    refine (mul_le_mul_right (pow_le_pow_left₀ zero_le h3 i) _).trans ?_
    rw [← map_pow, ← map_pow, ← map_mul, ← map_mul]
    apply (hVc.isEquiv.le_one_iff_le_one
      (x := P.coeff (n - i) / (P.coeff (n + 1) * α ^ (i + 1)) * (α / ρ₂) ^ i)).mpr
    change w (_ * _) ≤ 1
    rw [map_mul, map_div₀, map_mul, hc, one_mul, map_pow, map_pow, map_div₀, div_pow,
      div_mul_div_comm,
      div_le_one₀ (mul_pos (pow_pos hα0 _) (pow_pos hρ₂0 _))]
    rcases i with _ | i
    · simpa using hsharp₂
    · calc w (P.coeff (n - (i + 1))) * w α ^ (i + 1)
          ≤ w σ₂ ^ (i + 1 + 1) * w α ^ (i + 1) := mul_le_mul_left (hneg (i + 1) hi') _
        _ ≤ w α ^ (i + 1 + 1) * w ρ₂ ^ (i + 1) := by
            have h4 : w σ₂ ^ (i + 1 + 1) = w σ₂ ^ i * w ρ₂ * w α := by
              rw [show i + 1 + 1 = i + 2 by ring, pow_add, hs₂, mul_assoc, mul_comm (w α)]
            rw [h4, mul_assoc, ← pow_succ', mul_comm, pow_succ (w ρ₂)]
            exact mul_le_mul_right (mul_le_mul_left (pow_le_pow_left₀ zero_le hσρ₂.le i) _) _
  · rw [← inv_pow_mul_aeval_eq D.transcendental.ne_zero D.ne_zero hc0]
    exact (hP V ⟨hV.1, ((sameConst_of_mem V hV).isEquiv.le_iff_le).mpr hσρ₂.le |>.trans hV.2.1,
      hV.2.2.trans (((sameConst_of_mem V hV).isEquiv.le_iff_le).mpr hρσ₁.le)⟩).trans
        (hε₀v V (sameConst_of_mem V hV)).1

end IsCyclicCover

end NodeAnnulus

end SectionConjecture.Phase2
