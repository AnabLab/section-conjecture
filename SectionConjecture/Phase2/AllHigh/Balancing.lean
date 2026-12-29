import SectionConjecture.Phase2.AllHigh.HeightInequality
import SectionConjecture.Phase2.RealCalculus

/-!
# Balancing the height scales

The end of the proof of `thm:all-high` in §4 of *The Abelian Zilber–Pink Conjecture* (24 September
2026, `04-high.tex`, lines 245–261 and 379–433). Integer multipliers from a dyadic family bring all
factors to the same height scale up to a fixed relative error. The height inequality then bounds
the normalized images of the marked points from below. The bound depends on the constant of the
height inequality and on the bounds for the normalized heights, but not on the rational
homomorphism.
-/

open SAV
open Filter (Tendsto atTop)
open scoped Topology

namespace SectionConjecture.Phase2.AllHigh

open AV

/-- **Dyadic multipliers** (`eq:dyadic-multipliers`, `04-high.tex`, lines 245–261). The numbers
`u * 2 ^ e` with `N ≤ u ≤ 2 N` approximate every real number `x ≥ N` to relative error `1 / N`. -/
theorem exists_dyadic {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : N ≤ x) :
    ∃ u e : ℕ, 1 ≤ u ∧ u ≤ 2 * N ∧ |((u * 2 ^ e : ℕ) : ℝ) - x| ≤ x / N := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  obtain ⟨e, he, he'⟩ := exists_nat_pow_near ((one_le_div hN0).mpr hx) one_lt_two
  have h2 : (0 : ℝ) < 2 ^ e := by positivity
  have hxe : (N : ℝ) ≤ x / 2 ^ e := by
    rw [le_div_iff₀ h2]
    rw [le_div_iff₀ hN0] at he
    linarith
  have hxe' : x / 2 ^ e < (2 * N + 1 : ℕ) := by
    rw [div_lt_iff₀ hN0, pow_succ] at he'
    rw [div_lt_iff₀ h2]
    push_cast
    nlinarith
  refine ⟨⌊x / 2 ^ e⌋₊, e, hN.trans (Nat.le_floor hxe),
    Nat.lt_succ_iff.mp ((Nat.floor_lt (hN0.le.trans hxe)).mpr hxe'), ?_⟩
  have h3 := Nat.floor_le (hN0.le.trans hxe)
  have h4 := Nat.lt_floor_add_one (x / 2 ^ e)
  rw [le_div_iff₀ h2] at h3
  rw [div_lt_iff₀ h2] at h4
  push_cast
  rw [abs_le]
  constructor <;> nlinarith

/-- **Comparison of the two sides** (`eq:high-small-image` and `eq:high-large-source`,
`04-high.tex`, lines 379–433), after division by the common scale. The vectors `x l` are the
normalized points, `z a l j` their images, `ρ j` the balancing ratios and `t` the error of the
height inequality. -/
theorem lt_of_balanced {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {s m : ℕ}
    [Nonempty (Fin s)] {c₁ κ A c t : ℝ} {N : ℕ} (hc₁ : 0 < c₁) (hκ : 0 < κ) (hN : 2 ≤ N)
    (hNA : c₁ * (2 * (s * (A / N) ^ 2)) ≤ κ ^ 2 / 16) (hc : c₁ * (2 * c ^ 2) ≤ κ ^ 2 / 16)
    (ht : c₁ * t ≤ κ ^ 2 / 16) (x : Fin s → V) (hx : ∀ l, κ ≤ ‖x l‖)
    (z : Fin m → Fin s → Fin s → V) (q : Fin m → ℝ)
    (hz : ∀ l, ∑ a, ∑ j, |q a| * ‖z a l j‖ ≤ A) (ρ : Fin s → ℝ) (hρ : ∀ l, |ρ l - 1| ≤ 1 / N)
    (h : ∑ l, ρ l ^ 2 * ‖x l‖ ^ 2 ≤ c₁ * (∑ l, ‖∑ a, ∑ j, (q a * ρ j) • z a l j‖ ^ 2 + t)) :
    c ≤ ∑ l, ‖∑ a, ∑ j, q a • z a l j‖ := by
  by_contra hlt
  rw [not_le] at hlt
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN2 : 1 / (N : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le two_pos (by exact_mod_cast hN)
  let n (l : Fin s) : ℝ := ‖∑ a, ∑ j, q a • z a l j‖
  have hn (l : Fin s) : 0 ≤ n l := norm_nonneg _
  obtain ⟨l₀⟩ := ‹Nonempty (Fin s)›
  have hleft : κ ^ 2 / 4 ≤ ∑ l, ρ l ^ 2 * ‖x l‖ ^ 2 := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun l => ρ l ^ 2 * ‖x l‖ ^ 2)
      (fun l _ => by positivity) (Finset.mem_univ l₀))
    have h1 : 1 / 2 ≤ ρ l₀ := by linarith [(abs_le.mp (hρ l₀)).1]
    have h2 : (1 / 2 : ℝ) ^ 2 ≤ ρ l₀ ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
    have h3 : κ ^ 2 ≤ ‖x l₀‖ ^ 2 := pow_le_pow_left₀ hκ.le (hx l₀) 2
    have h4 := mul_le_mul h2 h3 (sq_nonneg κ) (sq_nonneg _)
    linarith
  have hrow (l : Fin s) : ‖∑ a, ∑ j, (q a * ρ j) • z a l j‖ ≤ n l + A / N := by
    have h1 : ∑ a, ∑ j, (q a * ρ j) • z a l j =
        ∑ a, ∑ j, q a • z a l j + ∑ a, ∑ j, (q a * (ρ j - 1)) • z a l j := by
      simp only [← Finset.sum_add_distrib, ← add_smul]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by
        congr 1
        ring
    rw [h1]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    calc
      _ ≤ ∑ a, ∑ j, |q a| * ‖z a l j‖ * (1 / N) := by
        refine norm_sum_le_of_le _ fun a _ => norm_sum_le_of_le _ fun j _ => ?_
        rw [norm_smul, Real.norm_eq_abs, abs_mul, mul_right_comm]
        exact mul_le_mul_of_nonneg_left (hρ j) (by positivity)
      _ = (∑ a, ∑ j, |q a| * ‖z a l j‖) * (1 / N) := by simp only [Finset.sum_mul]
      _ ≤ A / N := by
        rw [div_eq_mul_one_div A]
        exact mul_le_mul_of_nonneg_right (hz l) (by positivity)
  have hsq : ∑ l, ‖∑ a, ∑ j, (q a * ρ j) • z a l j‖ ^ 2 ≤ 2 * c ^ 2 + 2 * (s * (A / N) ^ 2) := by
    calc
      _ ≤ ∑ l, (2 * n l ^ 2 + 2 * (A / N) ^ 2) := by
        refine Finset.sum_le_sum fun l _ => ?_
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (hrow l) 2
        nlinarith [sq_nonneg (n l - A / N)]
      _ = 2 * ∑ l, n l ^ 2 + 2 * (s * (A / N) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring
      _ ≤ _ := by
        have h1 : ∑ l, n l ^ 2 ≤ (∑ l, n l) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg fun l _ => hn l
        have h2 : (∑ l, n l) ^ 2 ≤ c ^ 2 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun l _ => hn l) hlt.le 2
        linarith
  have h5 := mul_le_mul_of_nonneg_left hsq hc₁.le
  have h6 : κ ^ 2 / 4 ≤ κ ^ 2 / 16 + κ ^ 2 / 16 + κ ^ 2 / 16 := by
    refine hleft.trans (h.trans ?_)
    rw [mul_add]
    rw [mul_add] at h5
    linarith
  nlinarith [sq_pos_of_pos hκ]

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]

omit [IsAlgClosed k] in
/-- **Lower bound for the normalized images**, the end of the proof of `thm:all-high` (§4,
`04-high.tex`, lines 379–433), from the height inequality. The bound `c` depends on the parents,
the endomorphisms, the box, the constant `c₁` of the height inequality, and the lower and upper
bounds `κ` and `C` for the normalized heights. It does not depend on the rational homomorphism `q`
in the box, the marked points and the scales. -/
theorem exists_le_sum_norm [Algebra k ℂ] {G : AbVar k} {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (h : G.Point k →+ V) (hh : IsHeightNorm h) {s m : ℕ} [Nonempty (Fin s)]
    (Y : Fin s → Set G.sch.left) (F : Fin m → Fin s → Fin s → (G.Point k →+ G.Point k))
    (hF : ∀ a l j, Represented (F a l j)) (lo hi : Fin m → ℚ) {c₁ κ : ℝ} (hc₁ : 0 < c₁)
    (hineq : HeightInequality h Y F hF lo hi c₁) (hκ : 0 < κ) (C : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ q : Fin m → ℝ, (∀ a, ∃ b : ℚ, q a = b) → InBox lo hi q →
      ∀ (y : ℕ → Fin s → G.Point k) (R : ℕ → Fin s → ℝ), (∀ i l, image (y i l) ∈ Y l) →
        (∀ i l, 1 ≤ R i l) → (∀ᶠ i in atTop, ∀ l, ‖(R i l)⁻¹ • h (y i l)‖ ≤ C) →
        (∀ᶠ i in atTop, ∀ l, κ ≤ ‖(R i l)⁻¹ • h (y i l)‖) →
        (∀ j l, j < l → Tendsto (fun i => R i j / R i l) atTop (𝓝 0)) →
        (∀ l, Tendsto (fun i => R i l) atTop atTop) →
        (∀ᶠ i in atTop, ∀ g : Fin m → ℝ, InBox lo hi g → TangentPositive Y F hF (y i) g) →
        ∀ᶠ i in atTop, c ≤ ∑ l, ‖∑ a, ∑ j, q a • ((R i j)⁻¹ • h (F a l j (y i j)))‖ := by
  choose K hK using fun a l j => hh.exists_norm_map_le hh (hF a l j)
  -- A bound for the entries of the matrix on the normalized points, uniform on the box.
  let A : ℝ := ∑ l, ∑ a, ∑ j, (|(lo a : ℝ)| + |(hi a : ℝ)|) * (|K a l j| * |C|)
  obtain ⟨N, hN2, hNA⟩ : ∃ N : ℕ, 2 ≤ N ∧ c₁ * (2 * (s * (A / N) ^ 2)) ≤ κ ^ 2 / 16 := by
    have h1 : Tendsto (fun N : ℕ => c₁ * (2 * (s * (A / N) ^ 2))) atTop (𝓝 0) := by
      have h2 := (((tendsto_const_div_atTop_nhds_zero_nat A).pow 2).const_mul (s : ℝ)).const_mul 2
        |>.const_mul c₁
      simpa using h2
    obtain ⟨N, hN, hN'⟩ := ((h1.eventually (ge_mem_nhds (show 0 < κ ^ 2 / 16 by positivity))).and
      (Filter.eventually_ge_atTop 2)).exists
    exact ⟨N, hN', hN⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNhalf : 1 / (N : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by exact_mod_cast hN2)
  refine ⟨√(κ ^ 2 / (32 * c₁)), Real.sqrt_pos.mpr (by positivity), ?_⟩
  have hc : c₁ * (2 * √(κ ^ 2 / (32 * c₁)) ^ 2) ≤ κ ^ 2 / 16 := by
    rw [Real.sq_sqrt (by positivity)]
    apply le_of_eq
    field_simp
    norm_num
  intro q hq hbox y R hy hR hC hκy hsep hgrow hpos
  obtain ⟨T, hT⟩ := hineq q hq hbox (2 * N)
  -- The height thresholds, the ratios of the weights and the error term.
  have hE1 : ∀ᶠ i in atTop, ∀ l, T / κ ≤ R i l :=
    Filter.eventually_all.mpr fun l => (hgrow l).eventually_ge_atTop _
  have hE2 : ∀ᶠ i in atTop, ∀ j l, j < l → R i j / R i l < 1 / (3 * (|T| + 1)) :=
    Filter.eventually_all.mpr fun j => Filter.eventually_all.mpr fun l => by
      by_cases hjl : j < l
      · exact ((hsep j l hjl).eventually (gt_mem_nhds (by positivity))).mono fun _ hi _ => hi
      · exact Filter.Eventually.of_forall fun _ hi => absurd hi hjl
  have hE3 : ∀ᶠ i in atTop, c₁ * (|T| * ∑ l, (3 / 2 * (R i l)⁻¹) ^ 2) < κ ^ 2 / 16 := by
    have h1 : Tendsto (fun i => c₁ * (|T| * ∑ l, (3 / 2 * (R i l)⁻¹) ^ 2)) atTop
        (𝓝 (c₁ * (|T| * ∑ _l : Fin s, (3 / 2 * 0) ^ 2))) :=
      ((tendsto_finsetSum _ fun l _ => ((hgrow l).inv_tendsto_atTop.const_mul _).pow 2).const_mul
        _).const_mul _
    refine h1.eventually (gt_mem_nhds ?_)
    simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero]
    positivity
  filter_upwards [hC, hκy, hpos, hE1, hE2, hE3] with i hCi hκi hposi h1 h2 h3
  have hR0 (l : Fin s) : 0 < R i l := one_pos.trans_le (hR i l)
  -- The common scale and the multipliers.
  let S : ℝ := N * ∑ l, R i l
  have hSR (l : Fin s) : N * R i l ≤ S := mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun l _ => (hR0 l).le) (Finset.mem_univ l)) hN0.le
  have hS : 0 < S := by
    obtain ⟨l₀⟩ := ‹Nonempty (Fin s)›
    exact (mul_pos hN0 (hR0 l₀)).trans_le (hSR l₀)
  choose u e hu hu' hue using fun l =>
    exists_dyadic (by omega : 1 ≤ N) ((le_div_iff₀ (hR0 l)).mpr (hSR l))
  let ρ (l : Fin s) : ℝ := ((u l * 2 ^ e l : ℕ) : ℝ) * R i l / S
  have hv (l : Fin s) : ((u l * 2 ^ e l : ℕ) : ℝ) = S * (ρ l * (R i l)⁻¹) := by
    have := (hR0 l).ne'
    simp only [ρ]
    field_simp
  have hρ (l : Fin s) : |ρ l - 1| ≤ 1 / N := by
    have h4 : ρ l - 1 = (((u l * 2 ^ e l : ℕ) : ℝ) - S / R i l) * (R i l / S) := by
      have := (hR0 l).ne'
      simp only [ρ]
      field_simp
    rw [h4, abs_mul, abs_of_pos (div_pos (hR0 l) hS)]
    refine (mul_le_mul_of_nonneg_right (hue l) (div_pos (hR0 l) hS).le).trans (le_of_eq ?_)
    have := (hR0 l).ne'
    field_simp
  have hρ1 (l : Fin s) : 1 / 2 ≤ ρ l := by linarith [(abs_le.mp (hρ l)).1]
  have hρ2 (l : Fin s) : ρ l ≤ 3 / 2 := by linarith [(abs_le.mp (hρ l)).2]
  have hbig (l : Fin s) : T ≤ ‖h (y i l)‖ := by
    have h4 := hκi l
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hR0 l).le), le_inv_mul_iff₀ (hR0 l)] at h4
    have h5 := (div_le_iff₀ hκ).mp (h1 l)
    linarith
  have hratio (j l : Fin s) (hjl : j < l) :
      T * (u l * 2 ^ e l : ℕ) ≤ (u j * 2 ^ e j : ℕ) := by
    have h4 := h2 j l hjl
    rw [div_lt_div_iff₀ (hR0 l) (by positivity)] at h4
    rw [hv, hv]
    have h5 : T * (S * (ρ l * (R i l)⁻¹)) ≤ |T| * (S * (3 / 2 * (R i l)⁻¹)) := by
      have h6 : 0 ≤ S * (ρ l * (R i l)⁻¹) := by
        have := hρ1 l
        have := hR0 l
        positivity
      refine (mul_le_mul_of_nonneg_right (le_abs_self T) h6).trans ?_
      gcongr
      · exact inv_nonneg.mpr (hR0 l).le
      · exact hρ2 l
    have h7 : |T| * (S * (3 / 2 * (R i l)⁻¹)) ≤ S * (1 / 2 * (R i j)⁻¹) := by
      have h8 : |T| * (3 / 2 * (R i l)⁻¹) ≤ 1 / 2 * (R i j)⁻¹ := by
        rw [← div_eq_mul_inv, ← div_eq_mul_inv, mul_div_assoc', div_le_div_iff₀ (hR0 l) (hR0 j)]
        nlinarith [abs_nonneg T, hR0 j]
      calc
        _ = S * (|T| * (3 / 2 * (R i l)⁻¹)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h8 hS.le
    refine h5.trans (h7.trans ?_)
    gcongr
    · exact inv_nonneg.mpr (hR0 j).le
    · exact hρ1 j
  have hmain := hT (y i) (hy i) hposi hbig u e (fun l => ⟨hu l, hu' l⟩) hratio
  -- Divide by the square of the common scale.
  refine lt_of_balanced (A := A) (t := T * ∑ l, (ρ l * (R i l)⁻¹) ^ 2) hc₁ hκ hN2 hNA hc ?_
    (fun l => (R i l)⁻¹ • h (y i l)) hκi (fun a l j => (R i j)⁻¹ • h (F a l j (y i j))) q
    (fun l => ?_) ρ hρ ?_
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ hc₁.le) h3.le
    refine (mul_le_mul_of_nonneg_right (le_abs_self T)
      (Finset.sum_nonneg fun l _ => sq_nonneg _)).trans ?_
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => ?_) (abs_nonneg T)
    have h4 := inv_pos.mpr (hR0 l)
    have h5 := hρ1 l
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (hρ2 l) h4.le) 2
  · refine le_trans ?_ (Finset.single_le_sum (f := fun l => ∑ a, ∑ j,
      (|(lo a : ℝ)| + |(hi a : ℝ)|) * (|K a l j| * |C|)) (fun l _ => by positivity)
        (Finset.mem_univ l))
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun j _ => ?_
    refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
    · rw [abs_le]
      have h4 := hbox a
      constructor
      · linarith [neg_abs_le (lo a : ℝ), abs_nonneg (hi a : ℝ)]
      · linarith [le_abs_self (hi a : ℝ), abs_nonneg (lo a : ℝ)]
    · have h4 := hCi j
      rw [norm_smul] at h4 ⊢
      have h5 := (hK a l j (y i j)).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
      calc
        _ ≤ ‖(R i j)⁻¹‖ * (|K a l j| * ‖h (y i j)‖) := mul_le_mul_of_nonneg_left h5 (norm_nonneg _)
        _ = |K a l j| * (‖(R i j)⁻¹‖ * ‖h (y i j)‖) := by ring
        _ ≤ |K a l j| * |C| := mul_le_mul_of_nonneg_left (h4.trans (le_abs_self C)) (abs_nonneg _)
  · have hS2 : 0 < S ^ 2 := by positivity
    refine le_of_mul_le_mul_left ?_ hS2
    have hl : ∑ l, ((u l * 2 ^ e l : ℕ) : ℝ) ^ 2 * ‖h (y i l)‖ ^ 2 =
        S ^ 2 * ∑ l, ρ l ^ 2 * ‖(R i l)⁻¹ • h (y i l)‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hR0 l).le)]
      ring
    have hr : ∑ l, ‖∑ a, ∑ j, (q a * (u j * 2 ^ e j : ℕ)) • h (F a l j (y i j))‖ ^ 2 =
        S ^ 2 * ∑ l, ‖∑ a, ∑ j, (q a * ρ j) • ((R i j)⁻¹ • h (F a l j (y i j)))‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      have h4 (v : V) : S * ‖v‖ = ‖S • v‖ := by rw [norm_smul, Real.norm_of_nonneg hS.le]
      rw [← mul_pow, h4]
      congr 2
      simp only [Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hv]
      congr 1
      ring
    have ht : ∑ l, ((u l * 2 ^ e l : ℕ) : ℝ) ^ 2 = S ^ 2 * ∑ l, (ρ l * (R i l)⁻¹) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [hv, mul_pow]
    rw [hl, hr, ht] at hmain
    refine hmain.trans (le_of_eq ?_)
    ring

end SectionConjecture.Phase2.AllHigh
