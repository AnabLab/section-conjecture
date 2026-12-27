import SectionConjecture.Phase2.NodeAnnulusPoints

/-!
# Laurent expansions of functions on a node annulus

With the notation of `SectionConjecture.Phase2.NodeAnnulusPoints`: a function of the cyclic cover
bounded on a closed subannulus of a node annulus is there a uniform limit of Laurent polynomials
in `t` (`IsCyclicCover.approx_of_bdd`). Gauss points bound the coefficients of these
approximants and compare approximants on overlapping closed subannuli; splitting at the
constant coefficient prepares the two-tail estimate in `NodeAnnulusUnit`. These are steps of
§5 of *The p-adic section conjecture*
(6 October 2026), proof of `prop:arbitrary-roots`, lines 150–167, with `lem:annular-unit`.
-/

namespace SectionConjecture.Phase2

open Polynomial
open scoped IntermediateField Pointwise

namespace NodeAnnulus

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Every Laurent polynomial is bounded by a constant when the coordinate and its inverse are
so bounded and the valuations agree on constants. -/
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

/-- A constant whose value is strictly larger than another value is nonzero. -/
theorem ne_zero_of_lt {W : ValuationSubring L} {a b : K}
    (h : W.valuation (algebraMap K L a) < W.valuation (algebraMap K L b)) : b ≠ 0 := by
  rintro rfl
  simp at h

/-- The coordinate and its inverse are bounded by constants on a closed node annulus, as used in
§5, `prop:arbitrary-roots`, of *The p-adic section conjecture* (6 October 2026). -/
theorem bdd_t (h₂ : W.valuation (algebraMap K L α) <
      W.valuation (algebraMap K L ρ₂)) :
    Bdd K (closedAnnulus W t z α η ρ₁ ρ₂) t ∧ Bdd K (closedAnnulus W t z α η ρ₁ ρ₂) t⁻¹ := by
  have h0 := ne_zero_of_lt h₂
  refine ⟨.of_le_one fun V hV ↦ hV.1.2.2.2.1.le, ρ₂⁻¹, inv_ne_zero h0, fun V hV ↦ ?_⟩
  rw [map_inv₀, map_inv₀, map_inv₀]
  exact inv_anti₀ ((Valuation.pos_iff _).mpr ((_root_.map_ne_zero _).mpr h0)) hV.2.1

/-- Division by a linear factor: if `h` is bounded on the closed annulus and `(t - β) h` is a
uniform limit of Laurent polynomials, so is `h`. For `β` in the annulus this uses the maximum
principle on a disk around `β`, in the Laurent estimate of §5, `prop:arbitrary-roots`, of
*The p-adic section conjecture* (6 October 2026). -/
theorem approx_of_sub_mul [IsAlgClosed K] [IsAlgClosed L] [Algebra.IsAlgebraic K⟮t⟯ L]
    [CharZero L] (D : IsCyclicCover W t z α η ℓ)
    (h₂ : W.valuation (algebraMap K L α) < W.valuation (algebraMap K L ρ₂))
    (h₁ : W.valuation (algebraMap K L ρ₁) < 1) {h : L}
    (hb : Bdd K (closedAnnulus W t z α η ρ₁ ρ₂) h) (β : K)
    (hh : Approx K (closedAnnulus W t z α η ρ₁ ρ₂) t ((t - algebraMap K L β) * h)) :
    Approx K (closedAnnulus W t z α η ρ₁ ρ₂) t h := by
  set S := closedAnnulus W t z α η ρ₁ ρ₂
  have hS : ∀ V ∈ S, SameConst K W V := sameConst_of_mem
  have ht0 := D.transcendental.ne_zero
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
    have h3 := (hu V hV).trans_lt (((hS V hV).isEquiv.lt_one_iff_lt_one (x := κ)).mpr hκ)
    have h4 : V.valuation (1 + u) = 1 := V.valuation.map_one_add_of_lt h3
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
      exact (eq_mul_inv_iff_mul_eq₀ (mul_ne_zero htβ h5)).mpr (by ring)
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
      V.valuation.map_eq_of_sub_lt (by rw [hVt]; exact (hV.isEquiv.lt_iff_lt).mpr hrβ)
    obtain ⟨V, hV, hVt, hG⟩ := D.exists_gauss_point β hr0 fun V hV hVt ↦ by
      rw [htv V hV hVt]
      exact ⟨hV.isEquiv.lt_iff_lt.mpr (h₂.trans_le hβ),
        hV.isEquiv.lt_one_iff_lt_one.mpr (hβ'.trans_lt h₁)⟩
    refine ⟨V, ⟨hV, ?_, ?_⟩, hVt, hG⟩ <;> rw [htv V hV.2.1 hVt]
    · exact (hV.2.1.isEquiv.le_iff_le).mpr hβ
    · exact (hV.2.1.isEquiv.le_iff_le).mpr hβ'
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
          (((hS V hV).isEquiv.lt_one_iff_lt_one).mpr D.lt_one)
      have hB' : V.valuation ((t - algebraMap K L β) * h) ≤ V.valuation (algebraMap K L ε) := by
        rw [map_mul, show algebraMap K L ε = algebraMap K L (ε / B) * algebraMap K L B by
          rw [← map_mul, div_mul_cancel₀ _ hB], map_mul]
        exact mul_le_mul' (hVr.trans (hrv V (hS V hV)).1) (hBv V hV)
      have hA' : V.valuation ((t - algebraMap K L β) * (t⁻¹ ^ N * aeval t Q)) ≤
          V.valuation (algebraMap K L ε) := by
        rw [map_mul, show algebraMap K L ε = algebraMap K L (ε / A) * algebraMap K L A by
          rw [← map_mul, div_mul_cancel₀ _ hA], map_mul]
        exact mul_le_mul' (hVr.trans (hrv V (hS V hV)).2) (hAv V hV)
      apply ((hS V hV).isEquiv.le_iff_le (x := e) (y := ε)).mp
      change V.valuation (algebraMap K L e) ≤ V.valuation (algebraMap K L ε)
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
    exact V.valuation.map_add_le (hfv V hV) (((hS V hV).isEquiv.le_iff_le).mpr hc)
  -- a fixed radius around `β`
  intro ε hε
  obtain ⟨r, hr⟩ : ∃ r, r = β * α := ⟨_, rfl⟩
  have hr0 : r ≠ 0 := hr ▸ mul_ne_zero hβ0 D.ne_zero
  have hrβ : W.valuation (algebraMap K L r) < W.valuation (algebraMap K L β) := by
    rw [hr, map_mul, map_mul]
    exact mul_lt_of_lt_one_right ((Valuation.pos_iff _).mpr hβ0') D.lt_one
  obtain ⟨V', hV', hVt', hG⟩ := hpt r hr0 hrβ
  obtain ⟨M, hM, hMv⟩ := hquot (ε * r) (mul_ne_zero hε hr0)
  refine ⟨M, hM, fun V hV ↦ ?_⟩
  rcases le_or_gt (V.valuation (algebraMap K L r)) (V.valuation (t - algebraMap K L β))
    with hle | hlt
  · have h9 := hMv V hV
    rw [map_mul, map_mul, map_mul, mul_comm] at h9
    have h10 := h9.trans (mul_le_mul_right hle _)
    exact le_of_mul_le_mul_right h10 ((Valuation.pos_iff _).mpr htβ)
  -- close to `β`, compare with a better approximation
  obtain ⟨n, hn⟩ := exists_pow_lt_valuation_of_isCoatom hV.1.1
    (((hS V hV).isEquiv.lt_one_iff_lt_one).mpr D.lt_one) htβ
  obtain ⟨M₂, hM₂, hMv₂⟩ := hquot (ε * r * α ^ n)
    (mul_ne_zero (mul_ne_zero hε hr0) (pow_ne_zero _ D.ne_zero))
  have h11 : V.valuation (h - M₂) ≤ V.valuation (algebraMap K L ε) := by
    have h9 := hMv₂ V hV
    rw [map_mul, map_mul, map_mul, mul_comm] at h9
    refine le_of_mul_le_mul_right (h9.trans (mul_le_mul' ?_ ?_))
      ((Valuation.pos_iff _).mpr htβ)
    · rw [map_mul, map_mul]
      refine mul_le_of_le_one_right zero_le (((hS V hV).isEquiv.le_one_iff_le_one).mpr ?_)
      exact hrβ.le.trans (hβ'.trans h₁.le)
    · rw [map_pow, map_pow]
      exact hn.le
  have h12 : V.valuation (M₂ - M) ≤ V.valuation (algebraMap K L ε) := by
    obtain ⟨N, P, hP⟩ := exists_eq_inv_pow_mul_aeval ht0 (sub_mem hM₂ hM)
    have hαn (V) (hV : V ∈ S) : V.valuation (algebraMap K L (α ^ n)) ≤ 1 := by
      rw [map_pow, map_pow]
      exact pow_le_one₀ zero_le (((hS V hV).isEquiv.lt_one_iff_lt_one).mpr D.lt_one).le
    have hval (V) (hV : V ∈ S)
        (hVβ : V.valuation (t - algebraMap K L β) ≤ V.valuation (algebraMap K L r)) :
        V.valuation (aeval t P) = V.valuation (M₂ - M) * V.valuation (algebraMap K L (β ^ N)) := by
      have : V.valuation t = V.valuation (algebraMap K L β) :=
        V.valuation.map_eq_of_sub_lt (hVβ.trans_lt (((hS V hV).isEquiv.lt_iff_lt).mpr hrβ))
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
      rw [map_mul, hVt', mul_comm, map_mul (algebraMap K L) ε r, map_mul] at h14
      have hr0' : algebraMap K L r ≠ 0 := (_root_.map_ne_zero _).mpr hr0
      exact le_of_mul_le_mul_right h14 ((Valuation.pos_iff _).mpr hr0')
    have h15 := valuation_aeval_le_of_gauss (hS V hV) (hS V' hV') hr0 hlt.le hG h13
    rw [hval V hV hlt.le, map_mul, map_mul] at h15
    exact le_of_mul_le_mul_right h15
      ((Valuation.pos_iff _).mpr ((_root_.map_ne_zero _).mpr (pow_ne_zero _ hβ0)))
  rw [← sub_add_sub_cancel h M₂ M]
  exact V.valuation.map_add_le h11 h12

/-- The coordinate `z` of the cover is a uniform limit of Laurent polynomials: it is `η` times
an `ℓ`-th root of the principal unit `(1 - t) / (1 - α / t)`. This is the node-annulus
calculation of §5, `prop:arbitrary-roots`, of *The p-adic section conjecture* (6 October 2026). -/
theorem approx_z (D : IsCyclicCover W t z α η ℓ)
    (h₂ : W.valuation (algebraMap K L α) < W.valuation (algebraMap K L ρ₂))
    (h₁ : W.valuation (algebraMap K L ρ₁) < 1) :
    Approx K (closedAnnulus W t z α η ρ₁ ρ₂) t z ∧ Bdd K (closedAnnulus W t z α η ρ₁ ρ₂) z := by
  set S := closedAnnulus W t z α η ρ₁ ρ₂
  have hS : ∀ V ∈ S, SameConst K W V := sameConst_of_mem
  obtain ⟨bt, bt'⟩ := bdd_t (t := t) (z := z) (η := η) (ρ₁ := ρ₁) h₂
  have hρ₂ := ne_zero_of_lt h₂
  have hρ₂' : algebraMap K L ρ₂ ≠ 0 := (_root_.map_ne_zero _).mpr hρ₂
  have hη : algebraMap K L η ≠ 0 := (_root_.map_ne_zero _).mpr D.root_ne_zero
  have h3 : W.valuation (algebraMap K L (α / ρ₂)) < 1 := by
    rw [map_div₀, map_div₀]
    exact (div_lt_one₀ ((Valuation.pos_iff _).mpr hρ₂')).mpr h₂
  have hu (V) (hV : V ∈ S) : V.valuation (algebraMap K L (-α) * t⁻¹) ≤
      V.valuation (algebraMap K L (α / ρ₂)) := by
    rw [map_mul, map_neg, V.valuation.map_neg, div_eq_mul_inv, map_mul, map_mul, map_inv₀,
      map_inv₀, map_inv₀]
    exact mul_le_mul_right (inv_anti₀ ((Valuation.pos_iff _).mpr hρ₂') hV.2.1) _
  have hau : Approx K S t (algebraMap K L (-α) * t⁻¹) := .of_mem
    (mul_mem (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin (by simp)))
  have hue : 1 + algebraMap K L (-α) * t⁻¹ = 1 + -(algebraMap K L α / t) := by
    rw [map_neg]; ring
  have hinv1 (V) (hV : V ∈ S) : V.valuation (1 + algebraMap K L (-α) * t⁻¹)⁻¹ ≤ 1 := by
    rw [hue, map_inv₀, D.valuation_one_add hV.1.2.2.1, inv_one]
  have at1 : Approx K S t (1 + algebraMap K L (-1) * t) := .of_mem
    (add_mem (one_mem _) (mul_mem (Subalgebra.algebraMap_mem _ _)
      (Algebra.subset_adjoin (by simp))))
  have bt1 : Bdd K S (1 + algebraMap K L (-1) * t) := by
    refine .add hS (.of_le_one fun V _ ↦ by simp) ((Bdd.const _).mul bt)
  have hzℓ : Approx K S t (-(z ^ ℓ + 1)) := by
    have : z ^ ℓ + 1 = -((1 + algebraMap K L (-1) * t) * (1 + algebraMap K L (-α) * t⁻¹)⁻¹) +
        algebraMap K L 1 := by
      rw [D.pow_eq', hue, map_neg, map_one]
      ring
    rw [this]
    exact .neg (.add (.neg (at1.mul hS (hau.inv_one_add D.isCoatom hS h3 hu) bt1
      (.of_le_one hinv1))) (.const _))
  obtain ⟨κ, hκ, hκv⟩ := exists_max_const W ρ₁ (α / ρ₂)
  have hκ1 : W.valuation (algebraMap K L κ) < 1 := by rcases hκ with rfl | rfl <;> assumption
  have hw (V) (hV : V ∈ S) : V.valuation (-(z ^ ℓ + 1)) ≤ V.valuation (algebraMap K L κ) := by
    rw [V.valuation.map_neg]
    refine (D.valuation_pow_add_one_le hV.1.2.2.1).trans (max_le
      (hV.2.2.trans (hκv V (hS V hV)).1) (le_trans ?_ (hκv V (hS V hV)).2))
    have := hu V hV
    rwa [map_neg, neg_mul, V.valuation.map_neg, ← div_eq_mul_inv] at this
  have hy : (z * (algebraMap K L η)⁻¹) ^ ℓ = 1 + -(z ^ ℓ + 1) := by
    rw [mul_pow, inv_pow, ← map_pow, D.root, map_neg, map_one]
    ring
  have hy1 (V) (hV : V ∈ S) : V.valuation (z * (algebraMap K L η)⁻¹ - 1) < 1 := by
    rw [show z * (algebraMap K L η)⁻¹ - 1 = (z - algebraMap K L η) * (algebraMap K L η)⁻¹ by
      rw [sub_mul, mul_inv_cancel₀ hη], map_mul, map_inv₀, D.valuation_root V D.root, inv_one,
      mul_one]
    exact hV.1.2.2.2.2
  have hya := hzℓ.root D.isCoatom hS D.valuation_prime hy hy1 hκ1 hw
  have hby : Bdd K S (z * (algebraMap K L η)⁻¹) := .of_le_one fun V hV ↦ by
    rw [← sub_add_cancel (z * (algebraMap K L η)⁻¹) 1]
    exact V.valuation.map_add_le (hy1 V hV).le (by simp)
  have he : z = z * (algebraMap K L η)⁻¹ * algebraMap K L η := by field_simp
  rw [he]
  exact ⟨hya.mul hS (.const _) hby (.const _), hby.mul (.const _)⟩

/-- A function of the cyclic cover is a polynomial in `t` and `z` divided by a polynomial
in `t`, by clearing polynomial denominators as used in §5, `prop:arbitrary-roots`, of
*The p-adic section conjecture* (6 October 2026). -/
theorem exists_aeval_mul_mem (D : IsCyclicCover W t z α η ℓ) {G : L} (hG : G ∈ K⟮t⟯⟮z⟯) :
    ∃ q : K[X], q ≠ 0 ∧ aeval t q * G ∈ Algebra.adjoin K {t, z} := by
  have htK : t ∈ K⟮t⟯ := IntermediateField.mem_adjoin_simple_self K t
  have hz : IsIntegral K⟮t⟯ z := by
    let φ : K⟮t⟯ := ⟨z ^ ℓ, D.pow_eq ▸ div_mem (mul_mem htK
      (sub_mem htK (one_mem _))) (sub_mem htK (IntermediateField.algebraMap_mem _ α))⟩
    exact .of_pow D.prime.pos (show IsIntegral K⟮t⟯ (algebraMap K⟮t⟯ L φ) from
      isIntegral_algebraMap)
  have hinj := transcendental_iff_injective.mp D.transcendental
  have hP (q : K[X]) : aeval t q ∈ Algebra.adjoin K {t, z} :=
    Algebra.adjoin_mono (by simp) (aeval_mem_adjoin_singleton K t)
  rw [← IntermediateField.mem_toSubalgebra,
    IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hz.isAlgebraic] at hG
  induction hG using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with rfl
    exact ⟨1, one_ne_zero, by simpa using Algebra.subset_adjoin (by simp)⟩
  | algebraMap c =>
    obtain ⟨f, g, hfg⟩ := (IntermediateField.mem_adjoin_simple_iff K (c : L)).mp c.2
    rcases eq_or_ne g 0 with rfl | hg
    · refine ⟨1, one_ne_zero, ?_⟩
      change _ * (c : L) ∈ _
      simp [hfg]
    · refine ⟨g, hg, ?_⟩
      change _ * (c : L) ∈ _
      rw [hfg, mul_div_cancel₀ _ (by rwa [Ne, map_eq_zero_iff _ hinj])]
      exact hP f
  | add x y _ _ hx hy =>
    obtain ⟨p, hp, hpx⟩ := hx
    obtain ⟨q, hq, hqy⟩ := hy
    refine ⟨p * q, mul_ne_zero hp hq, ?_⟩
    rw [map_mul, show aeval t p * aeval t q * (x + y) = aeval t q * (aeval t p * x) +
      aeval t p * (aeval t q * y) by ring]
    exact add_mem (mul_mem (hP q) hpx) (mul_mem (hP p) hqy)
  | mul x y _ _ hx hy =>
    obtain ⟨p, hp, hpx⟩ := hx
    obtain ⟨q, hq, hqy⟩ := hy
    refine ⟨p * q, mul_ne_zero hp hq, ?_⟩
    rw [map_mul, show aeval t p * aeval t q * (x * y) = (aeval t p * x) *
      (aeval t q * y) by ring]
    exact mul_mem hpx hqy

/-- **Runge approximation on a node annulus**: a function of the cyclic cover which is bounded on
a closed subannulus is there a uniform limit of Laurent polynomials in `t`. This supplies
the Laurent expansions in §5, `prop:arbitrary-roots`, of *The p-adic section conjecture*
(6 October 2026). -/
theorem approx_of_bdd [IsAlgClosed K] [IsAlgClosed L] [Algebra.IsAlgebraic K⟮t⟯ L]
    [CharZero L] (D : IsCyclicCover W t z α η ℓ)
    (h₂ : W.valuation (algebraMap K L α) < W.valuation (algebraMap K L ρ₂))
    (h₁ : W.valuation (algebraMap K L ρ₁) < 1) {G : L} (hG : G ∈ K⟮t⟯⟮z⟯)
    (hb : Bdd K (closedAnnulus W t z α η ρ₁ ρ₂) G) :
    Approx K (closedAnnulus W t z α η ρ₁ ρ₂) t G := by
  set S := closedAnnulus W t z α η ρ₁ ρ₂
  have hS : ∀ V ∈ S, SameConst K W V := sameConst_of_mem
  obtain ⟨bt, -⟩ := bdd_t (t := t) (z := z) (η := η) (ρ₁ := ρ₁) h₂
  obtain ⟨az, bz⟩ := D.approx_z (ρ₁ := ρ₁) h₂ h₁
  obtain ⟨q, hq, hqG⟩ := D.exists_aeval_mul_mem hG
  have hadj (x : L) (hx : x ∈ Algebra.adjoin K {t, z}) : Approx K S t x ∧ Bdd K S x := by
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with rfl | rfl
      · exact ⟨.of_mem (Algebra.subset_adjoin (by simp)), bt⟩
      · exact ⟨az, bz⟩
    | algebraMap c => exact ⟨.const c, .const c⟩
    | add x y _ _ hx hy => exact ⟨hx.1.add hy.1, hx.2.add hS hy.2⟩
    | mul x y _ _ hx hy => exact ⟨hx.1.mul hS hy.1 hx.2 hy.2, hx.2.mul hy.2⟩
  have key (s : Multiset K) (h : L) (hh : Bdd K S h)
      (ha : Approx K S t (aeval t (s.map fun a ↦ X - C a).prod * h)) : Approx K S t h := by
    induction s using Multiset.induction_on generalizing h with
    | empty => simpa using ha
    | cons a s ih =>
      refine D.approx_of_sub_mul h₂ h₁ hh a (ih _ ?_ ?_)
      · refine .mul ?_ hh
        rw [sub_eq_add_neg, ← map_neg]
        exact bt.add hS (.const _)
      · rw [Multiset.map_cons, Multiset.prod_cons, map_mul, map_sub, aeval_X, aeval_C] at ha
        convert ha using 1
        ring
  refine key q.roots G hb ?_
  have hlc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq
  have hlc' : algebraMap K L q.leadingCoeff ≠ 0 := (_root_.map_ne_zero _).mpr hlc
  have : aeval t (q.roots.map fun a ↦ X - C a).prod * G =
      algebraMap K L q.leadingCoeff⁻¹ * (aeval t q * G) := by
    have h9 : aeval t q = algebraMap K L q.leadingCoeff *
        aeval t (q.roots.map fun a ↦ X - C a).prod := by
      conv_lhs => rw [(IsAlgClosed.splits q).eq_prod_roots]
      rw [map_mul, aeval_C]
    rw [h9, map_inv₀]
    field_simp
  rw [this]
  exact Approx.mul hS (.const _) (hadj _ hqG).1 (.const _) (hadj _ hqG).2

/-- Every constant radius strictly between `|α|` and one has a Gauss point on the chosen
node annulus, for the coefficient estimates in §5, `prop:arbitrary-roots`, of
*The p-adic section conjecture* (6 October 2026). -/
theorem exists_gauss_point_zero [IsAlgClosed K] [IsAlgClosed L] [Algebra.IsAlgebraic K⟮t⟯ L]
    [CharZero L] (D : IsCyclicCover W t z α η ℓ) {ρ : K}
    (h₂ : W.valuation (algebraMap K L α) < W.valuation (algebraMap K L ρ))
    (h₁ : W.valuation (algebraMap K L ρ) < 1) :
    ∃ V ∈ annulus W t z α η, V.valuation t = V.valuation (algebraMap K L ρ) ∧
      ∀ (P : K[X]) (i : ℕ), V.valuation (algebraMap K L (P.coeff i * ρ ^ i)) ≤
        V.valuation (aeval t P) := by
  obtain ⟨V, hV, hVt, hG⟩ := D.exists_gauss_point 0 (ne_zero_of_lt h₂) fun V hV hVt ↦ by
    rw [map_zero, sub_zero] at hVt
    rw [hVt]
    exact ⟨(hV.isEquiv.lt_iff_lt).mpr h₂, (hV.isEquiv.lt_one_iff_lt_one).mpr h₁⟩
  refine ⟨V, hV, by simpa using hVt, fun P i ↦ ?_⟩
  have := hG P i
  rwa [map_zero, add_zero, comp_C_mul_X_coeff] at this

/-- A Laurent polynomial approximating a function of absolute value one has every weighted
coefficient bounded by one at each radius of its closed annulus, as used in §5,
`prop:arbitrary-roots`, of *The p-adic section conjecture* (6 October 2026). -/
theorem valuation_coeff_le [IsAlgClosed K] [IsAlgClosed L] [Algebra.IsAlgebraic K⟮t⟯ L]
    [CharZero L] (D : IsCyclicCover W t z α η ℓ) {G : L}
    (hG1 : ∀ V ∈ annulus W t z α η, V.valuation G = 1) {ε : K}
    (hε : W.valuation (algebraMap K L ε) < 1) {N : ℕ} {P : K[X]}
    (hP : ∀ V ∈ closedAnnulus W t z α η ρ₁ ρ₂,
      V.valuation (G - t⁻¹ ^ N * aeval t P) ≤ V.valuation (algebraMap K L ε)) {ρ : K}
    (h₂ : W.valuation (algebraMap K L α) < W.valuation (algebraMap K L ρ))
    (h₁ : W.valuation (algebraMap K L ρ) < 1)
    (h₂' : W.valuation (algebraMap K L ρ₂) ≤ W.valuation (algebraMap K L ρ))
    (h₁' : W.valuation (algebraMap K L ρ) ≤ W.valuation (algebraMap K L ρ₁)) (i : ℕ) :
    W.valuation (algebraMap K L (P.coeff i)) * W.valuation (algebraMap K L ρ) ^ i ≤
      W.valuation (algebraMap K L ρ) ^ N := by
  obtain ⟨V, hV, hVt, hG⟩ := D.exists_gauss_point_zero h₂ h₁
  have hVc := hV.2.1
  have hVS : V ∈ closedAnnulus W t z α η ρ₁ ρ₂ :=
    ⟨hV, by rw [hVt]; exact hVc.isEquiv.le_iff_le.mpr h₂', by
      rw [hVt]; exact hVc.isEquiv.le_iff_le.mpr h₁'⟩
  have h3 : V.valuation (t⁻¹ ^ N * aeval t P) ≤ 1 := by
    rw [← sub_sub_cancel G (t⁻¹ ^ N * aeval t P)]
    exact V.valuation.map_sub_le (hG1 V hV).le
      ((hP V hVS).trans ((hVc.isEquiv.lt_one_iff_lt_one).mpr hε).le)
  have h4 : V.valuation (aeval t P) ≤ V.valuation (algebraMap K L (ρ ^ N)) := by
    have ht0 := D.transcendental.ne_zero
    have h8 : t⁻¹ ^ N * t ^ N = 1 := by rw [← mul_pow, inv_mul_cancel₀ ht0, one_pow]
    rw [show aeval t P = (t⁻¹ ^ N * aeval t P) * t ^ N by
      linear_combination -(aeval t P) * h8, map_mul, map_pow, map_pow, map_pow, hVt]
    exact mul_le_of_le_one_left zero_le h3
  have h5 := (hG P i).trans h4
  have h5' := hVc.isEquiv.le_iff_le.mp h5
  simpa only [Valuation.comap_apply, map_mul, map_pow] using h5'

/-- Laurent polynomials approximating the same function have close coefficients of each
common Laurent degree on their overlap, in the estimate of §5, `prop:arbitrary-roots`, of
*The p-adic section conjecture* (6 October 2026). -/
theorem valuation_coeff_sub_le [IsAlgClosed K] [IsAlgClosed L] [Algebra.IsAlgebraic K⟮t⟯ L]
    [CharZero L] (D : IsCyclicCover W t z α η ℓ) {G : L} {ρ₁' ρ₂' ε : K} {N N' : ℕ} {P P' : K[X]}
    (hP : ∀ V ∈ closedAnnulus W t z α η ρ₁ ρ₂,
      V.valuation (G - t⁻¹ ^ N * aeval t P) ≤ V.valuation (algebraMap K L ε))
    (hP' : ∀ V ∈ closedAnnulus W t z α η ρ₁' ρ₂',
      V.valuation (G - t⁻¹ ^ N' * aeval t P') ≤ V.valuation (algebraMap K L ε)) {ρ : K}
    (h₂ : W.valuation (algebraMap K L α) < W.valuation (algebraMap K L ρ))
    (h₁ : W.valuation (algebraMap K L ρ) < 1)
    (h₂' : W.valuation (algebraMap K L ρ₂) ≤ W.valuation (algebraMap K L ρ))
    (h₁' : W.valuation (algebraMap K L ρ) ≤ W.valuation (algebraMap K L ρ₁))
    (h₂'' : W.valuation (algebraMap K L ρ₂') ≤ W.valuation (algebraMap K L ρ))
    (h₁'' : W.valuation (algebraMap K L ρ) ≤ W.valuation (algebraMap K L ρ₁')) {i j : ℕ}
    (hij : i + N' = j + N) :
    W.valuation (algebraMap K L (P.coeff i - P'.coeff j)) * W.valuation (algebraMap K L ρ) ^ i ≤
      W.valuation (algebraMap K L ε) * W.valuation (algebraMap K L ρ) ^ N := by
  obtain ⟨V, hV, hVt, hG⟩ := D.exists_gauss_point_zero h₂ h₁
  have hVc := hV.2.1
  have hρ := ne_zero_of_lt h₂
  have h3 := hP V ⟨hV, by rw [hVt]; exact (hVc.isEquiv.le_iff_le).mpr h₂', by
    rw [hVt]; exact (hVc.isEquiv.le_iff_le).mpr h₁'⟩
  have h4 := hP' V ⟨hV, by rw [hVt]; exact (hVc.isEquiv.le_iff_le).mpr h₂'', by
    rw [hVt]; exact (hVc.isEquiv.le_iff_le).mpr h₁''⟩
  have ht0 := D.transcendental.ne_zero
  have h5 : V.valuation (aeval t (P * X ^ N' - P' * X ^ N)) ≤
      V.valuation (algebraMap K L (ε * ρ ^ (N + N'))) := by
    have h8 (n : ℕ) : t⁻¹ ^ n * t ^ n = 1 := by rw [← mul_pow, inv_mul_cancel₀ ht0, one_pow]
    have : aeval t (P * X ^ N' - P' * X ^ N) = ((G - t⁻¹ ^ N' * aeval t P') -
        (G - t⁻¹ ^ N * aeval t P)) * t ^ (N + N') := by
      simp only [map_sub, map_mul, map_pow, aeval_X, pow_add]
      linear_combination -(aeval t P * t ^ N') * h8 N + (aeval t P' * t ^ N) * h8 N'
    rw [this, map_mul, map_pow, hVt, map_mul, map_mul, map_pow, map_pow]
    exact mul_le_mul_left (V.valuation.map_sub_le h4 h3) _
  have h6 := (hG _ (i + N')).trans h5
  rw [coeff_sub, coeff_mul_X_pow, hij, coeff_mul_X_pow, ← hij] at h6
  have h6' := hVc.isEquiv.le_iff_le.mp h6
  simp only [Valuation.comap_apply, map_mul, map_pow, pow_add, ← mul_assoc] at h6'
  exact le_of_mul_le_mul_right h6'
    (pow_pos ((Valuation.pos_iff _).mpr ((_root_.map_ne_zero _).mpr hρ)) _)

/-- A Laurent polynomial with nonzero constant coefficient splits into its normalized
constant term and positive and negative tails, as used in §5, `prop:arbitrary-roots`, of
*The p-adic section conjecture* (6 October 2026). -/
theorem inv_pow_mul_aeval_eq (ht0 : t ≠ 0) (hα : α ≠ 0) {n : ℕ} {P : K[X]}
    (hc : P.coeff (n + 1) ≠ 0) :
    t⁻¹ ^ (n + 1) * aeval t P = algebraMap K L (P.coeff (n + 1)) * (1 +
      t * aeval t (∑ i ∈ Finset.range (P.natDegree + 1),
        C (P.coeff (n + 2 + i) / P.coeff (n + 1)) * X ^ i) +
      algebraMap K L α / t * aeval (algebraMap K L α / t) (∑ i ∈ Finset.range (n + 1),
        C (P.coeff (n - i) / (P.coeff (n + 1) * α ^ (i + 1))) * X ^ i)) := by
  have hc' : algebraMap K L (P.coeff (n + 1)) ≠ 0 := (_root_.map_ne_zero _).mpr hc
  have hα' : algebraMap K L α ≠ 0 := (_root_.map_ne_zero _).mpr hα
  have h1 : aeval t P = (∑ i ∈ Finset.range (n + 1), algebraMap K L (P.coeff (n - i)) *
      t ^ (n - i) + algebraMap K L (P.coeff (n + 1)) * t ^ (n + 1)) +
      ∑ i ∈ Finset.range (P.natDegree + 1),
        algebraMap K L (P.coeff (n + 2 + i)) * t ^ (n + 2 + i) := by
    rw [aeval_eq_sum_range' (n := (n + 2) + (P.natDegree + 1)) (by omega), Finset.sum_range_add,
      Finset.sum_range_succ, ← Finset.sum_range_reflect]
    simp only [Algebra.smul_def, Nat.add_sub_cancel]
  rw [h1, map_sum, map_sum, mul_add, mul_add, mul_add, mul_add, mul_one, Finset.mul_sum,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  have h2 : t⁻¹ ^ (n + 1) * (algebraMap K L (P.coeff (n + 1)) * t ^ (n + 1)) =
      algebraMap K L (P.coeff (n + 1)) := by
    rw [inv_pow]; field_simp
  have e1 (i) (hi : i ∈ Finset.range (n + 1)) :
      t⁻¹ ^ (n + 1) * (algebraMap K L (P.coeff (n - i)) * t ^ (n - i)) =
        algebraMap K L (P.coeff (n + 1)) * (algebraMap K L α / t * aeval (algebraMap K L α / t)
          (C (P.coeff (n - i) / (P.coeff (n + 1) * α ^ (i + 1))) * X ^ i)) := by
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have : t ^ (n + 1) = t ^ (n - i) * t ^ (i + 1) := by rw [← pow_add]; congr 1; omega
    simp only [map_mul, aeval_C, map_pow, aeval_X, map_div₀, div_pow]
    rw [inv_pow, this, pow_succ, pow_succ]
    field_simp
  have e2 (i) (_ : i ∈ Finset.range (P.natDegree + 1)) :
      t⁻¹ ^ (n + 1) * (algebraMap K L (P.coeff (n + 2 + i)) * t ^ (n + 2 + i)) =
        algebraMap K L (P.coeff (n + 1)) *
          (t * aeval t (C (P.coeff (n + 2 + i) / P.coeff (n + 1)) * X ^ i)) := by
    simp only [map_mul, aeval_C, map_pow, aeval_X, map_div₀]
    rw [show n + 2 + i = (n + 1) + (i + 1) by ring, pow_add t (n + 1), pow_succ t i, inv_pow]
    field_simp
  rw [h2, Finset.sum_congr rfl e1, Finset.sum_congr rfl e2]
  ring

end IsCyclicCover

end NodeAnnulus

end SectionConjecture.Phase2
