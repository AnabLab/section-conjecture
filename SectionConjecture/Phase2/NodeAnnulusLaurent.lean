import SectionConjecture.Phase2.NodeAnnulusPoints

/-!
# Laurent expansions of functions on a node annulus

With the notation of `SectionConjecture.Phase2.NodeAnnulusPoints`: a function of the cyclic cover
bounded on a closed subannulus of a node annulus is there a uniform limit of Laurent polynomials
in `t` (`IsCyclicCover.approx_of_bdd`). If it has absolute value one on the whole open annulus,
its Laurent expansion is `c (1 + t P(t) + (α/t) R(α/t))` with both tails bounded by one
(`IsCyclicCover.exists_laurent`). This is the estimate of §5 of *The p-adic section conjecture*
(6 October 2026), proof of `prop:arbitrary-roots`, lines 150–167, with `lem:annular-unit`.
-/

namespace SectionConjecture.Phase2

open Polynomial
open scoped IntermediateField Pointwise

namespace NodeAnnulus

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

theorem Bdd.of_mem_adjoin {W : ValuationSubring L} {S : Set (ValuationSubring L)}
    (hS : ∀ V ∈ S, SameConst K W V) {t : L} (h1 : Bdd K S t) (h2 : Bdd K S t⁻¹) {f : L}
    (hf : f ∈ Algebra.adjoin K {t, t⁻¹}) : Bdd K S f := by
  induction hf using Algebra.adjoin_induction with
  | mem y hy => rcases hy with rfl | rfl <;> assumption
  | algebraMap c => exact .const c
  | add y z _ _ hy hz => exact hy.add hS hz
  | mul y z _ _ hy hz => exact hy.mul hz

namespace IsCyclicCover

variable {W : ValuationSubring L} {t z : L} {α η : K} {ℓ : ℕ} {ρ₁ ρ₂ : K}

theorem ne_zero_of_lt {W : ValuationSubring L} {a b : K}
    (h : W.valuation (algebraMap K L a) < W.valuation (algebraMap K L b)) : b ≠ 0 := by
  rintro rfl
  simp at h

theorem bdd_t (h₂ : W.valuation (algebraMap K L α) <
      W.valuation (algebraMap K L ρ₂)) :
    Bdd K (closedAnnulus W t z α η ρ₁ ρ₂) t ∧ Bdd K (closedAnnulus W t z α η ρ₁ ρ₂) t⁻¹ := by
  have h0 := ne_zero_of_lt h₂
  refine ⟨.of_le_one fun V hV ↦ hV.1.2.2.2.1.le, ρ₂⁻¹, inv_ne_zero h0, fun V hV ↦ ?_⟩
  rw [map_inv₀, map_inv₀, map_inv₀]
  exact inv_anti₀ ((Valuation.pos_iff _).mpr ((_root_.map_ne_zero _).mpr h0)) hV.2.1

/-- Division by a linear factor: if `h` is bounded on the closed annulus and `(t - β) h` is a
uniform limit of Laurent polynomials, so is `h`. For `β` in the annulus this uses the maximum
principle on a disk around `β`. -/
theorem approx_of_sub_mul [IsAlgClosed K] [IsAlgClosed L] [Algebra.IsAlgebraic K⟮t⟯ L]
    [CharZero L] (D : IsCyclicCover W t z α η ℓ)
    (h₂ : W.valuation (algebraMap K L α) < W.valuation (algebraMap K L ρ₂))
    (h₁ : W.valuation (algebraMap K L ρ₁) < 1) {h : L}
    (hb : Bdd K (closedAnnulus W t z α η ρ₁ ρ₂) h) (β : K)
    (hh : Approx K (closedAnnulus W t z α η ρ₁ ρ₂) t ((t - algebraMap K L β) * h)) :
    Approx K (closedAnnulus W t z α η ρ₁ ρ₂) t h := by
  set S := closedAnnulus W t z α η ρ₁ ρ₂
  have hS : ∀ V ∈ S, SameConst K W V := sameConst_of_mem
  have ht0 := D.t_ne_zero
  have htβ := D.t_ne β
  obtain ⟨bt, bt'⟩ := bdd_t (t := t) (z := z) (η := η) (ρ₁ := ρ₁) h₂
  have hρ₂ := ne_zero_of_lt h₂
  have bth : Bdd K S ((t - algebraMap K L β) * h) := by
    refine .mul ?_ hb
    rw [sub_eq_add_neg, ← map_neg]
    exact bt.add hS (.const _)
  have at' : Approx K S t t⁻¹ := .of_mem (Algebra.subset_adjoin (by simp))
  have at1 : Approx K S t t := .of_mem (Algebra.subset_adjoin (by simp))
  have hval (u : L) (κ : K) (hκ : W.valuation (algebraMap K L κ) < 1)
      (hu : ∀ V ∈ S, V.valuation u ≤ V.valuation (algebraMap K L κ)) :
      Bdd K S (1 + u)⁻¹ := .of_le_one fun V hV ↦ by
    have h3 := (hu V hV).trans_lt (((hS V hV).lt_one_iff κ).mpr hκ)
    have h4 : V.valuation (1 + u) = 1 := by
      rw [add_comm]
      simpa using V.valuation.map_add_eq_of_lt_right (x := u) (y := 1) (by simpa using h3)
    rw [map_inv₀, h4, inv_one]
  rcases lt_or_ge (W.valuation (algebraMap K L β)) (W.valuation (algebraMap K L ρ₂)) with hβ | hβ
  · -- `β` inside the inner circle
    have hκ : W.valuation (algebraMap K L (β / ρ₂)) < 1 := by
      rw [map_div₀, map_div₀]
      exact (div_lt_one₀ ((Valuation.pos_iff _).mpr ((_root_.map_ne_zero _).mpr hρ₂))).mpr hβ
    have hu (V) (hV : V ∈ S) : V.valuation (algebraMap K L (-β) * t⁻¹) ≤
        V.valuation (algebraMap K L (β / ρ₂)) := by
      rw [map_mul, map_neg, V.valuation.map_neg, div_eq_mul_inv, map_mul, map_mul, map_inv₀,
        map_inv₀, map_inv₀]
      exact mul_le_mul_right (inv_anti₀ ((Valuation.pos_iff _).mpr
        ((_root_.map_ne_zero _).mpr hρ₂)) hV.2.1) _
    have hau : Approx K S t (algebraMap K L (-β) * t⁻¹) := .of_mem
      (mul_mem (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin (by simp)))
    have he : h = ((t - algebraMap K L β) * h * t⁻¹) * (1 + algebraMap K L (-β) * t⁻¹)⁻¹ := by
      have : 1 + algebraMap K L (-β) * t⁻¹ = (t - algebraMap K L β) * t⁻¹ := by
        rw [map_neg]; field_simp; ring
      rw [this]
      field_simp
    rw [he]
    exact (hh.mul hS at' bth bt').mul hS (hau.inv_one_add D.isCoatom hS hκ hu) (bth.mul bt')
      (hval _ _ hκ hu)
  rcases lt_or_ge (W.valuation (algebraMap K L ρ₁)) (W.valuation (algebraMap K L β)) with hβ' | hβ'
  · -- `β` outside the outer circle
    have hβ0 := ne_zero_of_lt hβ'
    have hβ0' : algebraMap K L β ≠ 0 := (_root_.map_ne_zero _).mpr hβ0
    have hκ : W.valuation (algebraMap K L (ρ₁ / β)) < 1 := by
      rw [map_div₀, map_div₀]
      exact (div_lt_one₀ ((Valuation.pos_iff _).mpr hβ0')).mpr hβ'
    have hu (V) (hV : V ∈ S) : V.valuation (algebraMap K L (-β⁻¹) * t) ≤
        V.valuation (algebraMap K L (ρ₁ / β)) := by
      rw [map_mul, map_neg, V.valuation.map_neg, div_eq_mul_inv, map_mul, map_mul, mul_comm]
      exact mul_le_mul_left hV.2.2 _
    have hau : Approx K S t (algebraMap K L (-β⁻¹) * t) := .of_mem
      (mul_mem (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin (by simp)))
    have he : h = ((t - algebraMap K L β) * h * algebraMap K L (-β⁻¹)) *
        (1 + algebraMap K L (-β⁻¹) * t)⁻¹ := by
      have : 1 + algebraMap K L (-β⁻¹) * t = (t - algebraMap K L β) * algebraMap K L (-β⁻¹) := by
        rw [map_neg, map_inv₀]; field_simp; ring
      have h5 : algebraMap K L (-β⁻¹) ≠ 0 :=
        (_root_.map_ne_zero _).mpr (neg_ne_zero.mpr (inv_ne_zero hβ0))
      rw [this]
      exact eq_mul_inv_of_mul_eq₀ (mul_ne_zero htβ h5) (by ring)
    rw [he]
    exact (hh.mul hS (.const _) bth (.const _)).mul hS (hau.inv_one_add D.isCoatom hS hκ hu)
      (bth.mul (.const _)) (hval _ _ hκ hu)
  -- `β` in the closed annulus
  have hβ0 : β ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero] at hβ
    exact hρ₂ (by simpa using hβ)
  have hβ0' : algebraMap K L β ≠ 0 := (_root_.map_ne_zero _).mpr hβ0
  -- points of the annulus on the circle of radius `r < |β|` around `β`
  have hpt (r : K) (hr0 : r ≠ 0)
      (hrβ : W.valuation (algebraMap K L r) < W.valuation (algebraMap K L β)) :
      ∃ V ∈ S, V.valuation (t - algebraMap K L β) = V.valuation (algebraMap K L r) ∧
        ∀ (P : K[X]) (i : ℕ), V.valuation (algebraMap K L ((P.comp (C r * X + C β)).coeff i)) ≤
          V.valuation (aeval t P) := by
    have htv (V : ValuationSubring L) (hV : SameConst K W V)
        (hVt : V.valuation (t - algebraMap K L β) = V.valuation (algebraMap K L r)) :
        V.valuation t = V.valuation (algebraMap K L β) :=
      V.valuation.map_eq_of_sub_lt (by rw [hVt]; exact (hV.lt_iff _ _).mpr hrβ)
    obtain ⟨V, hV, hVt, hG⟩ := D.exists_gauss_point β hr0 fun V hV hVt ↦ by
      rw [htv V hV hVt]
      exact ⟨(hV.lt_iff _ _).mpr (h₂.trans_le hβ), (hV.lt_one_iff _).mpr (hβ'.trans_lt h₁)⟩
    refine ⟨V, ⟨hV, ?_, ?_⟩, hVt, hG⟩ <;> rw [htv V hV.2.1 hVt]
    · exact (hV.2.1.le_iff _ _).mpr hβ
    · exact (hV.2.1.le_iff _ _).mpr hβ'
  -- quotients of Laurent polynomials close to `(t - β) h`
  have hquot (ε : K) (hε : ε ≠ 0) : ∃ M ∈ Algebra.adjoin K {t, t⁻¹}, ∀ V ∈ S,
      V.valuation ((t - algebraMap K L β) * (h - M)) ≤ V.valuation (algebraMap K L ε) := by
    obtain ⟨f, hf, hfv⟩ := hh ε hε
    obtain ⟨N, P, rfl⟩ := exists_eq_inv_pow_mul_aeval ht0 hf
    let c := P.eval β
    obtain ⟨Q, hQ⟩ := X_sub_C_dvd_sub_C_eval (p := P) (a := β)
    have hQ' : aeval t P = algebraMap K L c + (t - algebraMap K L β) * aeval t Q := by
      have := congrArg (aeval t) hQ
      simp only [map_sub, map_mul, aeval_X, aeval_C] at this
      rw [← this]
      ring
    -- the value at `β` is small
    let e := β⁻¹ ^ N * c
    have hc : W.valuation (algebraMap K L e) ≤ W.valuation (algebraMap K L ε) := by
      obtain ⟨B, hB, hBv⟩ := hb
      obtain ⟨A, hA, hAv⟩ := Bdd.of_mem_adjoin hS bt bt' (inv_pow_mul_aeval_mem (t := t) N Q)
      obtain ⟨r, hr, hrv⟩ := exists_min_const W (ε / B) (ε / A)
      have hr0 : r ≠ 0 := by
        rcases hr with rfl | rfl <;> [exact div_ne_zero hε hB; exact div_ne_zero hε hA]
      obtain ⟨r', hr', hrv'⟩ := exists_min_const W r (β * α)
      have hr0' : r' ≠ 0 := by
        rcases hr' with rfl | rfl <;> [exact hr0; exact mul_ne_zero hβ0 D.ne_zero]
      obtain ⟨V, hV, hVt, -⟩ := hpt r' hr0' (by
        refine (hrv' W fun _ ↦ Iff.rfl).2.trans_lt ?_
        rw [map_mul, map_mul]
        exact mul_lt_of_lt_one_right ((Valuation.pos_iff _).mpr hβ0') D.lt_one)
      have hVr := hVt.le.trans (hrv' V (hS V hV)).1
      have hVβ : V.valuation t = V.valuation (algebraMap K L β) := by
        refine V.valuation.map_eq_of_sub_lt (hVt.le.trans (hrv' V (hS V hV)).2 |>.trans_lt ?_)
        rw [map_mul, map_mul]
        exact mul_lt_of_lt_one_right ((Valuation.pos_iff _).mpr hβ0')
          (((hS V hV).lt_one_iff _).mpr D.lt_one)
      have hB' : V.valuation ((t - algebraMap K L β) * h) ≤ V.valuation (algebraMap K L ε) := by
        rw [map_mul, show algebraMap K L ε = algebraMap K L (ε / B) * algebraMap K L B by
          rw [← map_mul, div_mul_cancel₀ _ hB], map_mul]
        exact mul_le_mul' (hVr.trans (hrv V (hS V hV)).1) (hBv V hV)
      have hA' : V.valuation ((t - algebraMap K L β) * (t⁻¹ ^ N * aeval t Q)) ≤
          V.valuation (algebraMap K L ε) := by
        rw [map_mul, show algebraMap K L ε = algebraMap K L (ε / A) * algebraMap K L A by
          rw [← map_mul, div_mul_cancel₀ _ hA], map_mul]
        exact mul_le_mul' (hVr.trans (hrv V (hS V hV)).2) (hAv V hV)
      rw [← (hS V hV).le_iff]
      have h6 : V.valuation (algebraMap K L e) = V.valuation (t⁻¹ ^ N * algebraMap K L c) := by
        simp only [e, map_mul, map_pow, map_inv₀, hVβ]
      rw [h6, show t⁻¹ ^ N * algebraMap K L c = (t - algebraMap K L β) * h -
        ((t - algebraMap K L β) * h - t⁻¹ ^ N * aeval t P) -
        (t - algebraMap K L β) * (t⁻¹ ^ N * aeval t Q) by rw [hQ']; ring]
      exact V.valuation.map_sub_le (V.valuation.map_sub_le hB' (hfv V hV)) hA'
    -- subtract the value and divide
    obtain ⟨T, hT⟩ := X_sub_C_dvd_sub_C_eval (p := P - C e * X ^ N) (a := β)
    have heval : (P - C e * X ^ N).eval β = 0 := by
      have h8 : β⁻¹ ^ N * β ^ N = 1 := by rw [← mul_pow, inv_mul_cancel₀ hβ0, one_pow]
      simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, e, c]
      linear_combination -(P.eval β) * h8
    rw [heval, map_zero, sub_zero] at hT
    have hT' : aeval t P - algebraMap K L e * t ^ N =
        (t - algebraMap K L β) * aeval t T := by
      have := congrArg (aeval t) hT
      simpa only [map_sub, map_mul, aeval_X, aeval_C, map_pow] using this
    refine ⟨_, inv_pow_mul_aeval_mem N T, fun V hV ↦ ?_⟩
    have h7 : (t - algebraMap K L β) * (h - t⁻¹ ^ N * aeval t T) =
        ((t - algebraMap K L β) * h - t⁻¹ ^ N * aeval t P) + algebraMap K L e := by
      have h8 : t⁻¹ ^ N * t ^ N = 1 := by rw [← mul_pow, inv_mul_cancel₀ ht0, one_pow]
      linear_combination t⁻¹ ^ N * hT' + algebraMap K L e * h8
    rw [h7]
    exact V.valuation.map_add_le (hfv V hV) (((hS V hV).le_iff _ _).mpr hc)
  -- a fixed radius around `β`
  intro ε hε
  let r := β * α
  have hr0 : r ≠ 0 := mul_ne_zero hβ0 D.ne_zero
  have hrβ : W.valuation (algebraMap K L r) < W.valuation (algebraMap K L β) := by
    simp only [r]
    rw [map_mul, map_mul]
    exact mul_lt_of_lt_one_right ((Valuation.pos_iff _).mpr hβ0') D.lt_one
  obtain ⟨V', hV', hVt', hG⟩ := hpt r hr0 hrβ
  obtain ⟨M, hM, hMv⟩ := hquot (ε * r) (mul_ne_zero hε hr0)
  refine ⟨M, hM, fun V hV ↦ ?_⟩
  rcases le_or_gt (V.valuation (algebraMap K L r)) (V.valuation (t - algebraMap K L β)) with hle | hlt
  · have h9 := hMv V hV
    rw [map_mul, map_mul, map_mul, mul_comm] at h9
    have h10 := h9.trans (mul_le_mul_right hle _)
    exact le_of_mul_le_mul_right h10 ((Valuation.pos_iff _).mpr htβ)
  -- close to `β`, compare with a better approximation
  obtain ⟨n, hn⟩ := exists_pow_lt_valuation_of_isCoatom hV.1.1
    (((hS V hV).lt_one_iff _).mpr D.lt_one) htβ
  obtain ⟨M₂, hM₂, hMv₂⟩ := hquot (ε * r * α ^ n)
    (mul_ne_zero (mul_ne_zero hε hr0) (pow_ne_zero _ D.ne_zero))
  have h11 : V.valuation (h - M₂) ≤ V.valuation (algebraMap K L ε) := by
    have h9 := hMv₂ V hV
    rw [map_mul, map_mul, map_mul, mul_comm] at h9
    refine le_of_mul_le_mul_right (h9.trans (mul_le_mul' ?_ ?_))
      ((Valuation.pos_iff _).mpr htβ)
    · rw [map_mul, map_mul]
      refine mul_le_of_le_one_right zero_le (((hS V hV).le_one_iff _).mpr ?_)
      exact hrβ.le.trans (hβ'.trans h₁.le)
    · rw [map_pow, map_pow]
      exact hn.le
  have h12 : V.valuation (M₂ - M) ≤ V.valuation (algebraMap K L ε) := by
    obtain ⟨N, P, hP⟩ := exists_eq_inv_pow_mul_aeval ht0 (sub_mem hM₂ hM)
    have hαn (V) (hV : V ∈ S) : V.valuation (algebraMap K L (α ^ n)) ≤ 1 := by
      rw [map_pow, map_pow]
      exact pow_le_one₀ zero_le (((hS V hV).lt_one_iff _).mpr D.lt_one).le
    have hval (V) (hV : V ∈ S)
        (hVβ : V.valuation (t - algebraMap K L β) ≤ V.valuation (algebraMap K L r)) :
        V.valuation (aeval t P) = V.valuation (M₂ - M) * V.valuation (algebraMap K L (β ^ N)) := by
      have : V.valuation t = V.valuation (algebraMap K L β) :=
        V.valuation.map_eq_of_sub_lt (hVβ.trans_lt (((hS V hV).lt_iff _ _).mpr hrβ))
      rw [map_pow, map_pow, ← this, ← map_pow, ← map_mul, hP]
      congr 1
      have h8 : t⁻¹ ^ N * t ^ N = 1 := by rw [← mul_pow, inv_mul_cancel₀ ht0, one_pow]
      linear_combination -(aeval t P) * h8
    have h13 : V'.valuation (aeval t P) ≤ V'.valuation (algebraMap K L (ε * β ^ N)) := by
      rw [hval V' hV' hVt'.le, map_mul, map_mul]
      refine mul_le_mul_left ?_ _
      have h14 : V'.valuation ((t - algebraMap K L β) * (M₂ - M)) ≤
          V'.valuation (algebraMap K L (ε * r)) := by
        rw [show (t - algebraMap K L β) * (M₂ - M) = (t - algebraMap K L β) * (h - M) -
          (t - algebraMap K L β) * (h - M₂) by ring]
        refine V'.valuation.map_sub_le (hMv V' hV') ((hMv₂ V' hV').trans ?_)
        rw [map_mul, map_mul]
        exact mul_le_of_le_one_right zero_le (hαn V' hV')
      rw [map_mul, hVt', map_mul, map_mul, mul_comm] at h14
      have hr0' : algebraMap K L r ≠ 0 := (_root_.map_ne_zero _).mpr hr0
      exact le_of_mul_le_mul_right h14 ((Valuation.pos_iff _).mpr hr0')
    have h15 := valuation_aeval_le_of_gauss (hS V hV) (hS V' hV') hr0 hlt.le hG h13
    rw [hval V hV hlt.le, map_mul, map_mul] at h15
    exact le_of_mul_le_mul_right h15
      ((Valuation.pos_iff _).mpr ((_root_.map_ne_zero _).mpr (pow_ne_zero _ hβ0)))
  rw [← sub_add_sub_cancel h M₂ M]
  exact V.valuation.map_add_le h11 h12

end IsCyclicCover

end NodeAnnulus

end SectionConjecture.Phase2
