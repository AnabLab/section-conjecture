/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.LSeries.SumCoeff

/-!
# Auxiliary facts on Dedekind zeta functions and finite Euler products
-/

open Complex Filter Topology NumberField

namespace SectionConjecture.Standard.CyclotomicClassNumber

variable (F : Type*) [Field F] [NumberField F]

/-- The number of ideals of `𝓞 F` of absolute norm `n`. -/
noncomputable def idealCount (n : ℕ) : ℝ := Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = n}

/-- The ideal counts are nonnegative. -/
lemma idealCount_nonneg (n : ℕ) : 0 ≤ idealCount F n := Nat.cast_nonneg _

/-- Only the unit ideal has norm `1`. -/
lemma idealCount_one : idealCount F 1 = 1 := by
  rw [idealCount]
  have : {I : Ideal (𝓞 F) // Ideal.absNorm I = 1} ≃ Unit :=
    { toFun := fun _ => (), invFun := fun _ => ⟨⊤, Ideal.absNorm_top⟩,
      left_inv := fun I => Subtype.ext (Ideal.absNorm_eq_one_iff.mp I.2).symm,
      right_inv := fun _ => rfl }
  rw [Nat.card_congr this, Nat.card_eq_fintype_card, Fintype.card_unit, Nat.cast_one]

/-- The Dedekind zeta function is the L-series of the ideal counts. -/
lemma dedekindZeta_eq_LSeries (s : ℂ) :
    dedekindZeta F s = LSeries (fun n => (idealCount F n : ℂ)) s := by
  simp only [dedekindZeta, idealCount, Complex.ofReal_natCast]

/-- The L-series of the ideal counts converges absolutely for `Re s > 1`. -/
lemma LSeriesSummable_idealCount {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (idealCount F n : ℂ)) s := by
  have hf : Tendsto (fun n ↦ (∑ k ∈ Finset.Icc 1 n, idealCount F k) / (n : ℝ)) atTop
      (𝓝 (dedekindZeta_residue F)) := by
    refine ((Ideal.tendsto_norm_le_div_atTop₀ F).comp tendsto_natCast_atTop_atTop).congr
      fun n ↦ ?_
    simp only [idealCount, Function.comp_apply, Nat.cast_le, ← Nat.cast_sum]
    congr
    rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
      show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
      show 1 = Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = 0} by
        simp [Ideal.absNorm_eq_zero_iff],
      Finset.sum_Ioc_add_eq_sum_Icc (n.zero_le),
      ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ ↦ Ideal.finite_setOfPred_absNorm_eq k)]
    simp [Set.coe_eq_subtype]
  exact LSeriesSummable_of_sum_norm_bigO_and_nonneg
    (Asymptotics.isBigO_atTop_natCast_rpow_of_tendsto_div_rpow (by simpa using hf))
    (idealCount_nonneg F) zero_le_one hs

/-- A function continuous at `1` that agrees with `(s - 1) ζ_F(s)` for real `s > 1` takes the
value `κ_F` at `1`. -/
lemma eq_residue_of_continuousAt {Φ : ℂ → ℂ} (hΦ : ContinuousAt Φ 1)
    (heq : ∀ s : ℝ, 1 < s → Φ s = (s - 1) * dedekindZeta F s) :
    Φ 1 = dedekindZeta_residue F := by
  have h1 : Tendsto (fun s : ℝ => Φ s) (𝓝[>] 1) (𝓝 (Φ 1)) := by
    have := (hΦ.tendsto.comp (Complex.continuous_ofReal.tendsto 1))
    exact this.mono_left nhdsWithin_le_nhds
  have h2 := (tendsto_sub_one_mul_dedekindZeta_nhdsGT F).congr'
    (eventually_nhdsWithin_of_forall fun s hs => (heq s hs).symm)
  exact tendsto_nhds_unique h1 h2


section EulerFactor

variable {m : ℕ} (a : Fin m → ℕ)

/-- A finite product of inverted Euler factors `∏ᵢ (1 - aᵢ ^ (-s))⁻¹`. -/
noncomputable def eulerProd (s : ℂ) : ℂ := ∏ i, (1 - (a i : ℂ) ^ (-s))⁻¹

variable {a}

/-- A bound for `‖n ^ (-s)‖` when `n ≥ 2`. -/
lemma norm_natCast_cpow_neg_le {n : ℕ} (hn : 2 ≤ n) {s : ℂ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hs : σ ≤ s.re) : ‖(n : ℂ) ^ (-s)‖ ≤ (2 : ℝ) ^ (-σ) := by
  rw [Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re]
  calc (n : ℝ) ^ (-s.re) ≤ (n : ℝ) ^ (-σ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
    _ ≤ (2 : ℝ) ^ (-σ) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
        exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by norm_num)
          (by exact_mod_cast hn) hσ)

/-- A bound for `‖(1 - x)⁻¹‖` when `‖x‖ ≤ r < 1`. -/
lemma norm_inv_one_sub_le {x : ℂ} {r : ℝ} (hx : ‖x‖ ≤ r) (hr : r < 1) :
    ‖(1 - x)⁻¹‖ ≤ 1 / (1 - r) := by
  have h : 1 - r ≤ ‖1 - x‖ := by
    have := norm_sub_norm_le (1 : ℂ) x
    rw [norm_one] at this
    linarith
  rw [norm_inv, one_div]
  exact inv_anti₀ (by linarith) h

/-- The Euler factor `1 - n ^ (-s)` does not vanish for `n ≥ 2` and `Re s > 0`. -/
lemma one_sub_natCast_cpow_neg_ne_zero {n : ℕ} (hn : 2 ≤ n) {s : ℂ} (hs : 0 < s.re) :
    1 - (n : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have h1 : ‖(n : ℂ) ^ (-s)‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
  rw [Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re] at h1
  have : (n : ℝ) ^ (-s.re) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by omega : 1 < n)) (by linarith)
  linarith

/-- The product `eulerProd a` is holomorphic on `Re s > 0`. -/
lemma differentiableOn_eulerProd (ha : ∀ i, 2 ≤ a i) :
    DifferentiableOn ℂ (eulerProd a) {s | 0 < s.re} := by
  intro s hs
  refine DifferentiableAt.differentiableWithinAt ?_
  refine (DifferentiableAt.finsetProd (u := Finset.univ)
    (f := fun i (s : ℂ) => (1 - (a i : ℂ) ^ (-s))⁻¹) fun i _ => ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun s => by simp [eulerProd, Finset.prod_apply])
  refine ((differentiableAt_const _).sub ?_).inv (one_sub_natCast_cpow_neg_ne_zero (ha i) hs)
  exact (differentiableAt_id.neg).const_cpow (Or.inl (by exact_mod_cast (by have := ha i; omega)))

/-- The product `eulerProd a` does not vanish on `Re s > 0`. -/
lemma eulerProd_ne_zero (ha : ∀ i, 2 ≤ a i) {s : ℂ} (hs : 0 < s.re) : eulerProd a s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (one_sub_natCast_cpow_neg_ne_zero (ha i) hs)

/-- The product `eulerProd a` is bounded by `4 ^ m` on `Re s ≥ 1/2`. -/
lemma norm_eulerProd_le_four_pow (ha : ∀ i, 2 ≤ a i) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖eulerProd a s‖ ≤ 4 ^ m := by
  have h2 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, inv_le_comm₀ (by positivity)
      (by norm_num), Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  unfold eulerProd
  rw [norm_prod]
  calc ∏ i, ‖(1 - (a i : ℂ) ^ (-s))⁻¹‖ ≤ ∏ _i : Fin m, (4 : ℝ) := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
        have := norm_inv_one_sub_le ((norm_natCast_cpow_neg_le (ha i) (by norm_num) hs).trans h2)
          (by norm_num)
        norm_num at this ⊢
        exact this
    _ = 4 ^ m := by simp

/-- The product `eulerProd a` is bounded by `2 ^ m` at `s = 1`. -/
lemma norm_eulerProd_one_le (ha : ∀ i, 2 ≤ a i) : ‖eulerProd a 1‖ ≤ 2 ^ m := by
  unfold eulerProd
  rw [norm_prod]
  calc ∏ i, ‖(1 - (a i : ℂ) ^ (-(1 : ℂ)))⁻¹‖ ≤ ∏ _i : Fin m, (2 : ℝ) := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
        have := norm_inv_one_sub_le (norm_natCast_cpow_neg_le (ha i) (s := 1) (σ := 1) (by norm_num)
          (by simp)) (by norm_num)
        refine this.trans (le_of_eq ?_)
        norm_num
    _ = 2 ^ m := by simp

end EulerFactor

end SectionConjecture.Standard.CyclotomicClassNumber
