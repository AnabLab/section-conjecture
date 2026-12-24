import SectionConjecture.Phase2.HighScales
import SectionConjecture.AbelianVarieties.Cube.Product
import SectionConjecture.Standard.AmpleDomination

/-!
# Integral homomorphisms on the real height space

The first assertion of `lemma:real-calculus` in §2 of *The Abelian Zilber–Pink Conjecture*
(24 September 2026), for height norms. A height norm extends to real combinations of
points, and an integral homomorphism acts on these combinations with bounded operator norm.
-/

open CategoryTheory SAV Filter
open scoped Topology

namespace SectionConjecture.Phase2

open AV

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
  {G G' : AbVar k} {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V']

omit [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] in
/-- A bound `‖u' x‖ ≤ C ‖u x‖` for additive maps on a group extends to real combinations
(§2, proof of `lemma:real-calculus`, lines 56–57 of `02-sequences.tex`): the combinations
`⌊N c⌋ / N` are rescaled points and tend to `c`. -/
theorem norm_sum_smul_le_of_norm_le {M : Type*} [AddCommGroup M] {u : M →+ V} {u' : M →+ V'}
    {C : ℝ} (hC : ∀ x, ‖u' x‖ ≤ C * ‖u x‖) {ι : Type*} (t : Finset ι) (c : ι → ℝ)
    (p : ι → M) :
    ‖∑ j ∈ t, c j • u' (p j)‖ ≤ C * ‖∑ j ∈ t, c j • u (p j)‖ := by
  let a : ℕ → ι → ℝ := fun N j => (⌊(N : ℝ) * c j⌋ : ℝ) / N
  have ha (j : ι) : Tendsto (fun N => a N j) atTop (𝓝 (c j)) := by
    have hlo : Tendsto (fun N : ℕ => c j - 1 / (N : ℝ)) atTop (𝓝 (c j)) := by
      simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with N hN
      have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have e : c j - 1 / (N : ℝ) = ((N : ℝ) * c j - 1) / N := by field_simp
      rw [e]
      exact div_le_div_of_nonneg_right
        (by linarith [Int.lt_floor_add_one ((N : ℝ) * c j)]) hN'.le
    · filter_upwards [eventually_gt_atTop 0] with N hN
      have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      rw [div_le_iff₀ hN']
      have := Int.floor_le ((N : ℝ) * c j)
      linarith
  have e {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (w : M →+ W) (N : ℕ) :
      ∑ j ∈ t, a N j • w (p j) = (N : ℝ)⁻¹ • w (∑ j ∈ t, ⌊(N : ℝ) * c j⌋ • p j) := by
    simp only [map_sum, map_zsmul, Finset.smul_sum, a, div_eq_inv_mul, mul_smul,
      Int.cast_smul_eq_zsmul]
  have key : ∀ᶠ N : ℕ in atTop,
      ‖∑ j ∈ t, a N j • u' (p j)‖ ≤ C * ‖∑ j ∈ t, a N j • u (p j)‖ := by
    refine Eventually.of_forall fun N => ?_
    rw [e, e, norm_smul, norm_smul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  refine le_of_tendsto_of_tendsto ?_ ?_ key
  · exact (tendsto_finsetSum _ fun j _ => (ha j).smul_const _).norm
  · exact ((tendsto_finsetSum _ fun j _ => (ha j).smul_const _).norm).const_mul C

omit [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] in
/-- If `‖u' x‖² ≤ D (1 + ‖u x‖²)` for additive maps on a group, then `‖u' x‖ ≤ √D ‖u x‖`:
apply the bound at `n x` and let `n → ∞`. -/
theorem norm_le_of_sq_le_one_add {M : Type*} [AddCommGroup M] {u : M →+ V} {u' : M →+ V'}
    {D : ℝ} (hD : 0 ≤ D) (hb : ∀ x, ‖u' x‖ ^ 2 ≤ D * (1 + ‖u x‖ ^ 2)) (x : M) :
    ‖u' x‖ ≤ √D * ‖u x‖ := by
  have hsq : ‖u' x‖ ^ 2 ≤ D * ‖u x‖ ^ 2 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (D / ε)
    have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg hD hε.le) hn
    have hn1 : (1 : ℝ) ≤ n := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at hn0)
    have h := hb (n • x)
    rw [map_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul,
      norm_smul, Real.norm_natCast, mul_pow, mul_pow] at h
    have hDn : D ≤ ε * n := by rw [div_lt_iff₀ hε, mul_comm] at hn; exact hn.le
    have hpos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    have : (n : ℝ) ^ 2 * ‖u' x‖ ^ 2 ≤ (n : ℝ) ^ 2 * (D * ‖u x‖ ^ 2 + ε) := by
      nlinarith [norm_nonneg (u x)]
    exact le_of_mul_le_mul_left this hpos
  calc ‖u' x‖ = √(‖u' x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √(D * ‖u x‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = √D * ‖u x‖ := by rw [Real.sqrt_mul hD, Real.sqrt_sq (norm_nonneg _)]


omit [IsAlgClosed k] in
/-- The integral case of §2, `lemma:real-calculus` (proof, lines 53–55 of `02-sequences.tex`):
ample domination of the pulled-back bundle bounds `‖h' (g x)‖ ^ 2` by an affine function of
`‖h x‖ ^ 2`, and homogeneity removes the additive constant. -/
theorem IsHeightNorm.exists_norm_map_le {h : G.Point k →+ V} (hh : IsHeightNorm h)
    {h' : G'.Point k →+ V'} (hh' : IsHeightNorm h') {g : G.Point k →+ G'.Point k}
    (hg : Represented g) :
    ∃ C : ℝ, ∀ x, ‖h' (g x)‖ ≤ C * ‖h x‖ := by
  obtain ⟨φ, hφ⟩ := hg
  obtain ⟨σ, hσ, L, s, hs, hi, c, hc, hcmp⟩ := hh
  obtain ⟨σ', hσ', L', s', hs', -, c', hc', hcmp'⟩ := hh'
  have := hσ
  have := hσ'
  obtain ⟨a, b, hab⟩ := Standard.exists_weilHeight_le_mul hs hi (hs'.pull φ.left)
  have hgx (x : G.Point k) : weilHeight s' (g x) ≤ |a| * (c * (1 + ‖h x‖ ^ 2)) + |b| := by
    have e : g x = (Additive.ofMul (Additive.toMul x ≫ φ) : G'.Point k) := by
      rw [← hφ x]; rfl
    rw [e, ← weilHeight_pull']
    have h1 := hab x
    have h2 := (hcmp x).2
    have hw := weilHeight_nonneg s x
    nlinarith [le_abs_self a, le_abs_self b, abs_nonneg a]
  refine ⟨√(c' * (1 + |b| + |a| * c)), norm_le_of_sq_le_one_add (u := h) (u' := h'.comp g)
    (by positivity) fun x => ?_⟩
  change ‖h' (g x)‖ ^ 2 ≤ _
  have h1 := (hcmp' (g x)).1
  have h2 := hgx x
  have hX := sq_nonneg ‖h x‖
  have hac : 0 ≤ |a| * c := by positivity
  calc ‖h' (g x)‖ ^ 2 ≤ c' * (1 + (|a| * (c * (1 + ‖h x‖ ^ 2)) + |b|)) :=
        h1.trans (mul_le_mul_of_nonneg_left (by linarith) hc'.le)
    _ ≤ c' * (1 + |b| + |a| * c) * (1 + ‖h x‖ ^ 2) := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hc'.le
        nlinarith [abs_nonneg b]

/-- **Integral homomorphisms act boundedly on the height space**, §2, `lemma:real-calculus`
(`02-sequences.tex`, lines 32–49, and the first paragraph of the proof, lines 51–63), in
*The Abelian Zilber–Pink Conjecture* (24 September 2026). On large multiples the comparison
with an ample Weil height loses its additive error, so the square of a height norm is
comparable to the canonical height. Hence a height norm extends to the real height space
`G(k) ⊗ ℝ`, where it is comparable to the Néron–Tate norm: on each finite-dimensional span
this is the positive definiteness of the Néron–Tate pairing. Ample domination gives
`ĥ (g p) ≤ C ĥ p`, and this bound extends to real combinations of points. -/
theorem IsHeightNorm.exists_norm_sum_smul_map_le {h : G.Point k →+ V} (hh : IsHeightNorm h)
    {h' : G'.Point k →+ V'} (hh' : IsHeightNorm h') {g : G.Point k →+ G'.Point k}
    (hg : Represented g) :
    ∃ C : ℝ, ∀ {ι : Type} (t : Finset ι) (c : ι → ℝ) (p : ι → G.Point k),
      ‖∑ j ∈ t, c j • h' (g (p j))‖ ≤ C * ‖∑ j ∈ t, c j • h (p j)‖ := by
  obtain ⟨C, hC⟩ := hh.exists_norm_map_le hh' hg
  exact ⟨C, fun t c p => norm_sum_smul_le_of_norm_le (u := h) (u' := h'.comp g) hC t c p⟩

end SectionConjecture.Phase2
