import SectionConjecture.Phase2.PrefixSequence

/-!
# Integral approximation for sections of positive index

The scales in §6 of *The Abelian Zilber–Pink Conjecture* convert the normalized
height estimate for a real matrix into one for integral homomorphisms. First
round the scale in each column, then round the matrix coefficients at that scale.
-/

namespace SectionConjecture.Phase2

open AV SAV Filter
open scoped Topology

/-- The integers of §6 (`06-arithmetic.tex`, lines 41–50). Choose the common
denominator above every `(i + 1) R i l`, then round its quotients by the scales.
In particular, the relative error tends to zero even at the largest scale. -/
theorem exists_index_scales {t : ℕ} (R : ℕ → Fin t → ℝ) (hR : ∀ i l, 1 ≤ R i l)
    (hsep : ∀ j l, j < l → Tendsto (fun i => R i j / R i l) atTop (𝓝 0))
    (l₀ : Fin t) (hR₀ : ∀ i, R i l₀ = 1) :
    ∃ (M : ℕ → ℕ) (b : ℕ → Fin t → ℕ),
      (∀ i, 0 < M i) ∧ Tendsto M atTop atTop ∧
      (∀ i l, 0 < b i l) ∧ (∀ i, b i l₀ = M i) ∧
      (∀ l, Tendsto (fun i => b i l) atTop atTop) ∧
      (∀ l, Tendsto (fun i => (b i l : ℝ) / (M i / R i l)) atTop (𝓝 1)) ∧
      ∀ j l, j < l → Tendsto (fun i => (b i l : ℝ) / b i j) atTop (𝓝 0) := by
  let M (i : ℕ) := ⌈((i : ℝ) + 1) * ∑ l, R i l⌉₊
  let b (i : ℕ) (l : Fin t) := ⌈(M i : ℝ) / R i l⌉₊
  have hr (i l) : 0 < R i l := zero_lt_one.trans_le (hR i l)
  have hlo (i : ℕ) (l : Fin t) : (i : ℝ) + 1 ≤ M i / R i l := by
    refine (le_div_iff₀ (hr i l)).mpr (le_trans ?_ (Nat.le_ceil _))
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := R i) (fun j _ => (hr i j).le) (Finset.mem_univ l))
      (by positivity)
  have hM (i) : 0 < M i := by
    have h := hlo i l₀
    rw [hR₀, div_one] at h
    exact (Nat.cast_pos (α := ℝ)).mp (lt_of_lt_of_le (by positivity) h)
  have hbl (i l) : 0 < b i l := Nat.ceil_pos.mpr (lt_of_lt_of_le (by positivity) (hlo i l))
  have hb₀ (i) : b i l₀ = M i := by simp [b, hR₀]
  have hq (l) : Tendsto (fun i => (M i : ℝ) / R i l) atTop atTop :=
    Filter.tendsto_atTop_mono (fun i => (le_add_of_nonneg_right zero_le_one).trans (hlo i l))
      tendsto_natCast_atTop_atTop
  have hb (l) : Tendsto (fun i => b i l) atTop atTop := tendsto_nat_ceil_atTop.comp (hq l)
  have ha (l) : Tendsto (fun i => (b i l : ℝ) / (M i / R i l)) atTop (𝓝 1) :=
    tendsto_nat_ceil_div_atTop.comp (hq l)
  refine ⟨M, b, hM, by simpa only [hb₀] using hb l₀, hbl, hb₀, hb, ha, ?_⟩
  intro j l hjl
  have h := ((ha l).div (ha j) one_ne_zero).mul (hsep j l hjl)
  rw [mul_zero] at h
  refine h.congr fun i => ?_
  have hi : (M i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hM i).ne'
  have hj : (b i j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hbl i j).ne'
  have hj' := (hr i j).ne'
  have hl' := (hr i l).ne'
  dsimp
  field_simp

/-- Integer coefficients approximate the real matrix at the chosen column scales,
and its marked image divided by the common scale tends to zero. This supplies
`eq:scaled-homomorphisms` and the height-norm estimate for `eq:small-marked-height`
in §6 (lines 41–72) of *The Abelian Zilber–Pink Conjecture*. -/
theorem exists_small_integral_approximation {k : Type} [Field k] [CharZero k]
    [Algebra.IsAlgebraic ℚ k] {G : AbVar k} {t m : ℕ} {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : G.Point k →+ V) (hh : IsHeightNorm h) (y : ℕ → Fin t → G.Point k)
    (R : ℕ → Fin t → ℝ) (hR : ∀ i l, 1 ≤ R i l)
    (hbound : ∀ l, ∃ C : ℝ, ∀ᶠ i in atTop, ‖(R i l)⁻¹ • h (y i l)‖ ≤ C)
    (F : Fin m → Fin t → Fin t → (G.Point k →+ G.Point k)) (hF : ∀ a l j, Represented (F a l j))
    (w : Fin m → ℝ)
    (hsmall : ∀ l, Tendsto (fun i => normalizedHighImage h F w (y i) (R i) l) atTop (𝓝 0))
    (M : ℕ → ℕ) (b : ℕ → Fin t → ℕ) (hM : ∀ i, 0 < M i) (hb : ∀ i l, 0 < b i l)
    (hg : ∀ l, Tendsto (fun i => b i l) atTop atTop)
    (ha : ∀ l, Tendsto (fun i => (b i l : ℝ) / (M i / R i l)) atTop (𝓝 1)) :
    ∃ c : ℕ → Fin m → Fin t → ℤ,
      (∀ a j, Tendsto (fun i => (c i a j : ℝ) / b i j) atTop (𝓝 (w a))) ∧
      ∀ l, Tendsto (fun i => (M i : ℝ)⁻¹ • h (∑ a, ∑ j, c i a j • F a l j (y i j)))
        atTop (𝓝 0) := by
  let c (i : ℕ) (a : Fin m) (j : Fin t) : ℤ := ⌊w a * (b i j : ℝ)⌋
  have hRat (a : Fin m) (j : Fin t) :
      Tendsto (fun i => (c i a j : ℝ) / b i j) atTop (𝓝 (w a)) := by
    have hinv := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (hg j)
    have hlo : Tendsto (fun i => w a - (b i j : ℝ)⁻¹) atTop (𝓝 (w a)) := by
      simpa only [Function.comp_apply, sub_zero] using tendsto_const_nhds.sub hinv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
      (Eventually.of_forall fun i => ?_) (Eventually.of_forall fun i => ?_)
    · have hpos : (0 : ℝ) < b i j := Nat.cast_pos.mpr (hb i j)
      rw [le_div_iff₀ hpos, sub_mul, inv_mul_cancel₀ hpos.ne']
      dsimp [c]
      linarith only [Int.lt_floor_add_one (w a * (b i j : ℝ))]
    · rw [div_le_iff₀ (Nat.cast_pos.mpr (hb i j))]
      exact Int.floor_le _
  let q (i : ℕ) (a : Fin m) (j : Fin t) : ℝ :=
    ((c i a j : ℝ) / b i j) * ((b i j : ℝ) / (M i / R i j))
  have hq (a : Fin m) (j : Fin t) : Tendsto (fun i => q i a j) atTop (𝓝 (w a)) := by
    simpa only [mul_one] using (hRat a j).mul (ha j)
  have hqscale (i : ℕ) (a : Fin m) (j : Fin t) :
      q i a j * (R i j)⁻¹ = (M i : ℝ)⁻¹ * (c i a j : ℝ) := by
    have hM0 : (M i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hM i).ne'
    have hb0 : (b i j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hb i j).ne'
    have hR0 : R i j ≠ 0 := (zero_lt_one.trans_le (hR i j)).ne'
    dsimp [q]
    field_simp
  refine ⟨c, hRat, fun l => ?_⟩
  have hterm (a : Fin m) (j : Fin t) :
      Tendsto (fun i => (q i a j - w a) • ((R i j)⁻¹ • h (F a l j (y i j)))) atTop (𝓝 0) := by
    refine (tendsto_sub_nhds_zero_iff.2 (hq a j)).zero_smul_isBoundedUnder_le ?_
    exact exists_bound_normalized_high_map h hh (fun i => y i j) (fun i => R i j)
      (hbound j) (hF a l j)
  have herror := tendsto_finsetSum Finset.univ fun a _ =>
    tendsto_finsetSum Finset.univ fun j _ => hterm a j
  have himage : Tendsto (fun i => ∑ a, ∑ j, q i a j • ((R i j)⁻¹ • h (F a l j (y i j))))
      atTop (𝓝 0) := by
    simpa only [normalizedHighImage, sub_smul, Finset.sum_sub_distrib, Finset.sum_const_zero,
      sub_add_cancel, add_zero] using herror.add (hsmall l)
  refine himage.congr fun i => ?_
  simp only [map_sum, map_zsmul, Finset.smul_sum, ← Int.cast_smul_eq_zsmul ℝ, smul_smul, hqscale]

end SectionConjecture.Phase2
