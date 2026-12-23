import SectionConjecture.Masser.S4.Uniformization

/-!
# S4b. Box principle for the period lattice (Masser 1984, Lemma 8)

For `B ≥ 1` and `u ∈ ℂ^g` there is an integer `1 ≤ b ≤ B` and a period `ω` with
`|b u - ω| ≤ c B^(-1/(2g))`. Dirichlet's box principle in the real torus
`ℂ^g/Λ ≅ (ℝ/ℤ)^{2g}` (Anderson–Masser, Math. Z. 174 (1980), Lemma 5 p. 28); the idea is
Stewart's (Bull. SMF 106 (1978)). Uses only `Uniformization.cocompact`.

Proof: reduce `k u` for `0 ≤ k ≤ N = M^(2g)`, `M = ⌊B^(1/(2g))⌋`, modulo the lattice
into the ball of radius `c₀` given by cocompactness, and cut the box `[-c₁, c₁)^(2g)`
(`c₁ = c₀ + 1`) into `M^(2g)` cubes of side `2c₁/M`. Two of the `N + 1` points fall into
the same cube, and their difference gives `b` and `ω`.
-/

open scoped SectionConjecture.Masser.PS SectionConjecture.Masser.Hilbert

namespace SectionConjecture.Masser

namespace Box

/-- The index of the interval of length `2c/M` in `[-c, c)` that contains `r`, clamped
to `Fin M`. -/
noncomputable def idx (c : ℝ) (M : ℕ) (hM : 1 ≤ M) (r : ℝ) : Fin M :=
  ⟨min ⌊(r + c) * M / (2 * c)⌋₊ (M - 1), by omega⟩

lemma idx_val {c : ℝ} (hc : 0 < c) {M : ℕ} (hM : 1 ≤ M) {r : ℝ} (hr : |r| < c) :
    ((idx c M hM r : ℕ) : ℝ) ≤ (r + c) * M / (2 * c) ∧
      (r + c) * M / (2 * c) < (idx c M hM r : ℕ) + 1 := by
  have hr' := abs_lt.mp hr
  have h0 : 0 ≤ (r + c) * M / (2 * c) := by
    apply div_nonneg _ (by linarith)
    exact mul_nonneg (by linarith) (Nat.cast_nonneg _)
  have hlt : (r + c) * M / (2 * c) < M := by
    rw [div_lt_iff₀ (by linarith)]
    have : (0 : ℝ) < M := by exact_mod_cast hM
    nlinarith
  have hfl : ⌊(r + c) * M / (2 * c)⌋₊ ≤ M - 1 := by
    have := (Nat.floor_lt h0).mpr hlt
    omega
  simp only [idx, min_eq_left hfl]
  exact ⟨Nat.floor_le h0, Nat.lt_floor_add_one _⟩

lemma abs_sub_lt_of_idx_eq {c : ℝ} (hc : 0 < c) {M : ℕ} (hM : 1 ≤ M) {r s : ℝ}
    (hr : |r| < c) (hs : |s| < c) (h : idx c M hM r = idx c M hM s) :
    |r - s| < 2 * c / M := by
  obtain ⟨hr1, hr2⟩ := idx_val hc hM hr
  obtain ⟨hs1, hs2⟩ := idx_val hc hM hs
  rw [h] at hr1 hr2
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have key : |(r + c) * M / (2 * c) - (s + c) * M / (2 * c)| < 1 := by
    rw [abs_lt]; constructor <;> linarith
  have e : (r + c) * M / (2 * c) - (s + c) * M / (2 * c) = (r - s) * (M / (2 * c)) := by
    field_simp; ring
  rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < M / (2 * c))] at key
  rw [lt_div_iff₀ hMpos]
  calc |r - s| * M = |r - s| * (M / (2 * c)) * (2 * c) := by field_simp
    _ < 1 * (2 * c) := by gcongr
    _ = 2 * c := one_mul _

end Box

open Box

variable {σ : Type} [Fintype σ] {E : ProjGroup σ}

theorem Uniformization.exists_small_multiple (U : Uniformization E) :
    ∃ c : ℝ, 0 < c ∧ ∀ (B : ℝ), 1 ≤ B → ∀ u : Fin U.g → ℂ, ∃ b : ℕ, 1 ≤ b ∧ (b : ℝ) ≤ B ∧
      ∃ ω ∈ U.exp.ker, ‖b • u - ω‖ ≤ c * B ^ (-(1 / (2 * U.g : ℝ))) := by
  obtain ⟨c₀, hc₀⟩ := U.cocompact
  have hc₀nn : 0 ≤ c₀ := by
    obtain ⟨ω, -, hω⟩ := hc₀ 0
    exact (norm_nonneg _).trans hω
  set c₁ := c₀ + 1 with hc₁
  have hc₁pos : 0 < c₁ := by linarith
  refine ⟨8 * c₁, by positivity, fun B hB u => ?_⟩
  set e : ℝ := 1 / (2 * U.g : ℝ) with he
  have he0 : 0 ≤ e := by positivity
  have hBe : 1 ≤ B ^ e := Real.one_le_rpow hB he0
  set M : ℕ := ⌊B ^ e⌋₊ with hMdef
  have hM : 1 ≤ M := Nat.le_floor (by exact_mod_cast hBe)
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hMle : (M : ℝ) ≤ B ^ e := Nat.floor_le (by positivity)
  have hMlt : B ^ e < M + 1 := Nat.lt_floor_add_one _
  set N : ℕ := M ^ (2 * U.g) with hN
  have hNB : (N : ℝ) ≤ B := by
    rcases Nat.eq_zero_or_pos U.g with hg | hg
    · simp [hN, hg, hB]
    · have hgR : (0 : ℝ) < U.g := by exact_mod_cast hg
      calc (N : ℝ) = (M : ℝ) ^ (2 * U.g) := by simp [hN]
        _ ≤ (B ^ e) ^ (2 * U.g) := by gcongr
        _ = B := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), he]
          push_cast
          rw [one_div, inv_mul_cancel₀ (by positivity), Real.rpow_one]
  choose ω hω hω' using fun k : Fin (N + 1) => hc₀ ((k : ℕ) • u)
  let z : Fin (N + 1) → Fin U.g → ℂ := fun k => (k : ℕ) • u - ω k
  have hz (k : Fin (N + 1)) (i : Fin U.g) : ‖z k i‖ ≤ c₀ :=
    (norm_le_pi_norm (z k) i).trans (hω' k)
  have hre (k : Fin (N + 1)) (i : Fin U.g) : |(z k i).re| < c₁ :=
    ((Complex.abs_re_le_norm _).trans (hz k i)).trans_lt (by linarith)
  have him (k : Fin (N + 1)) (i : Fin U.g) : |(z k i).im| < c₁ :=
    ((Complex.abs_im_le_norm _).trans (hz k i)).trans_lt (by linarith)
  let cell : Fin (N + 1) → Fin U.g → Fin M × Fin M := fun k i =>
    (idx c₁ M hM (z k i).re, idx c₁ M hM (z k i).im)
  have hcard : Fintype.card (Fin U.g → Fin M × Fin M) < Fintype.card (Fin (N + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, hN, pow_mul]
    rw [sq]
    omega
  obtain ⟨j, k, hjk, hcell⟩ := Fintype.exists_ne_map_eq_of_card_lt cell hcard
  -- the difference of two points in the same cell is small
  have hsmall (j k : Fin (N + 1)) (h : cell j = cell k) : ‖z k - z j‖ ≤ 4 * c₁ / M := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    have h' := congrFun h i
    simp only [cell, Prod.mk.injEq] at h'
    have h1 := abs_sub_lt_of_idx_eq hc₁pos hM (hre k i) (hre j i) h'.1.symm
    have h2 := abs_sub_lt_of_idx_eq hc₁pos hM (him k i) (him j i) h'.2.symm
    calc ‖(z k - z j) i‖ ≤ |((z k - z j) i).re| + |((z k - z j) i).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ = |(z k i).re - (z j i).re| + |(z k i).im - (z j i).im| := by
          simp [Pi.sub_apply, Complex.sub_re, Complex.sub_im]
      _ ≤ 2 * c₁ / M + 2 * c₁ / M := add_le_add h1.le h2.le
      _ = 4 * c₁ / M := by ring
  have hfinal : 4 * c₁ / M ≤ 8 * c₁ * B ^ (-(1 / (2 * U.g : ℝ))) := by
    rw [← he, Real.rpow_neg (by linarith), div_le_iff₀ hMpos]
    have hBe0 : 0 < B ^ e := by linarith
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have : B ^ e ≤ 2 * M := by linarith
    calc 4 * c₁ = 8 * c₁ * (B ^ e)⁻¹ * (B ^ e / 2) := by field_simp; ring
      _ ≤ 8 * c₁ * (B ^ e)⁻¹ * M := by gcongr; linarith
  -- choose the order so that `j < k`
  have main (j k : Fin (N + 1)) (hlt : (j : ℕ) < k) (h : cell j = cell k) :
      ∃ b : ℕ, 1 ≤ b ∧ (b : ℝ) ≤ B ∧
        ∃ ω ∈ U.exp.ker, ‖b • u - ω‖ ≤ 8 * c₁ * B ^ (-(1 / (2 * U.g : ℝ))) := by
    refine ⟨k - j, by omega, ?_, ω k - ω j, U.exp.ker.sub_mem (hω k) (hω j), ?_⟩
    · have : ((k : ℕ) - j : ℕ) ≤ N := by omega
      exact (Nat.cast_le.mpr this).trans hNB
    · have e : ((k : ℕ) - j) • u - (ω k - ω j) = z k - z j := by
        simp only [z]
        rw [sub_nsmul _ hlt.le]
        abel
      rw [e]
      exact (hsmall j k h).trans hfinal
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hlt
  · exact main j k hlt hcell
  · exact main k j hlt hcell.symm

end SectionConjecture.Masser
