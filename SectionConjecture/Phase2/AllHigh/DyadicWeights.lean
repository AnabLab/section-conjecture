import SectionConjecture.Phase2.RationalProjections
import SectionConjecture.Phase2.HighScales

/-!
# Dyadic weights in the height inequality

In §4 of *The Abelian Zilber–Pink Conjecture* (24 September 2026), write each multiplier
`u * 2 ^ e` as a power of two times a rational number in `[1, 2]`. Absorb the rational
factor into a column of the homomorphism, then clear a common denominator. The numerical
bounds below keep the multiplicative constant independent of all these choices.
-/

namespace SectionConjecture.Phase2.AllHigh

noncomputable section

/-- The factor left after dividing a natural number by the largest power of two below it.
This separates the column scale from the dyadic multipliers of §4, `eq:dyadic-multipliers`,
of *The Abelian Zilber–Pink Conjecture*. -/
def binaryHead (u : ℕ) : ℝ := (u : ℝ) / (2 ^ (Nat.log 2 u) : ℝ)

/-- A positive binary head lies in the fixed interval used for column scaling. -/
theorem binaryHead_bounds {u : ℕ} (h : 0 < u) : 1 ≤ binaryHead u ∧ binaryHead u ≤ 2 := by
  have hp : (0 : ℝ) < 2 ^ Nat.log 2 u := by positivity
  have hlo : (2 : ℝ) ^ Nat.log 2 u ≤ u := by
    exact_mod_cast Nat.pow_log_le_self 2 h.ne'
  have hhi : (u : ℝ) ≤ 2 ^ (Nat.log 2 u + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) u).le
  rw [pow_succ'] at hhi
  exact ⟨(le_div_iff₀ hp).2 (by simpa only [one_mul] using hlo), (div_le_iff₀ hp).2 hhi⟩

/-- Moving the leading power of two into the dyadic multiplier preserves the column weight. -/
theorem binaryHead_mul (u e : ℕ) :
    binaryHead u * ((2 ^ (Nat.log 2 u + e) : ℕ) : ℝ) = ((u * 2 ^ e : ℕ) : ℝ) := by
  simp only [binaryHead, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
  rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)]

/-- The column-scaled rational coordinates admit one positive denominator. Double
both numerator and denominator for the fourth power construction of §4 (lines 266–280). -/
theorem exists_column_numerators {m s : ℕ} (q : Fin m → ℝ) (hq : ∀ a, ∃ b : ℚ, q a = b)
    (u : Fin s → ℕ) : ∃ (D : ℕ) (f : Fin m → Fin s → ℤ),
      0 < D ∧ Even D ∧ (∀ a j, Even (f a j)) ∧ ∀ a j, (f a j : ℝ) = D * q a * binaryHead (u j) := by
  choose r hr using hq
  let c (i : Fin (m * s)) : ℚ :=
    let (a, j) := finProdFinEquiv.symm i
    r a * ((u j : ℚ) / 2 ^ Nat.log 2 (u j))
  obtain ⟨D, g, hD, hg⟩ := Phase2.exists_common_denominator c
  let f (a : Fin m) (j : Fin s) := g (finProdFinEquiv (a, j))
  refine ⟨D + D, fun a j => f a j + f a j, by omega, ⟨D, rfl⟩, fun a j => ⟨f a j, rfl⟩,
    fun a j => ?_⟩
  let i : Fin (m * s) := finProdFinEquiv (a, j)
  have hci : c i = r a * ((u j : ℚ) / 2 ^ Nat.log 2 (u j)) := by
    simp only [c, i, Equiv.symm_apply_apply]
  have hc : (c i : ℝ) = q a * binaryHead (u j) := by simp [hci, hr, binaryHead]
  have he : (c i : ℝ) = (g i : ℝ) / D := by exact_mod_cast hg i
  have hd0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hf : (f a j : ℝ) = (q a * binaryHead (u j)) * D :=
    ((eq_div_iff hd0).mp (hc.symm.trans he)).symm
  rw [Int.cast_add, Nat.cast_add, hf]
  ring

/-- After clearing the common denominator, an additive height map sends the dyadic
column formula to the original real-weighted image scaled by that denominator
(§4, `eq:high-height-comparison`, of *The Abelian Zilber–Pink Conjecture*). -/
theorem norm_column_image {M V : Type} [AddCommGroup M] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : M →+ V) {m s : ℕ} (q : Fin m → ℝ) (u e : Fin s → ℕ) (D : ℕ)
    (f : Fin m → Fin s → ℤ) (hf : ∀ a j, (f a j : ℝ) = D * q a * binaryHead (u j))
    (x : Fin m → Fin s → M) :
    ‖h (∑ a, ∑ j, f a j • ((2 ^ (Nat.log 2 (u j) + e j) : ℕ) • x a j))‖ ^ 2 =
      (D : ℝ) ^ 2 * ‖∑ a, ∑ j, (q a * ((u j * 2 ^ e j : ℕ) : ℝ)) • h (x a j)‖ ^ 2 := by
  have he : h (∑ a, ∑ j, f a j • ((2 ^ (Nat.log 2 (u j) + e j) : ℕ) • x a j)) =
      (D : ℝ) • ∑ a, ∑ j, (q a * ((u j * 2 ^ e j : ℕ) : ℝ)) • h (x a j) := by
    simp only [map_sum, map_zsmul, map_nsmul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← Int.cast_smul_eq_zsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul, hf,
      mul_assoc ((D : ℝ) * q a), binaryHead_mul, mul_assoc]
  rw [he, norm_smul, Real.norm_natCast, mul_pow]

end

/-- Apply the dyadic height comparison in Dill's bound and absorb the
constant error into the sum of weights. This is the numerical step combining
`eq:dill-height` with `eq:high-height-comparison` in §4 of *The Abelian Zilber–Pink
Conjecture* (24 September 2026). -/
theorem projective_bound_of_dill {s : ℕ} (w A X P : Fin s → ℝ) {D C B t U z : ℝ}
    (hD : 1 ≤ D) (hC : 0 < C) (ht : 0 ≤ t) (hU : 0 ≤ U) (hs : 2 ≤ s)
    (hw : ∀ l, 1 ≤ w l) (hX : ∀ l, w l ^ 2 * A l ≤ X l + B * w l ^ 2)
    (hz : t * D ^ 2 * (∑ l, X l) ≤ z + (∑ l, P l) + U)
    (hd : (∑ l, D ^ 2 * w l ^ 2 * A l) ≤
      C * (t * (∑ l, D ^ 2 * w l ^ 2 * A l) - z)) :
    (∑ l, D ^ 2 * w l ^ 2 * A l) ≤ C * (∑ l, P l) +
      (C * (t * B + U)) * ∑ l, D ^ 2 * w l ^ 2 := by
  let weight := ∑ l, D ^ 2 * w l ^ 2
  let source := ∑ l, D ^ 2 * w l ^ 2 * A l
  have hweight : 1 ≤ weight := calc
    (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
    _ = ∑ _l : Fin s, (1 : ℝ) := by simp
    _ ≤ weight := Finset.sum_le_sum fun l _ ↦
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hD) (one_le_pow₀ (hw l))
  have hsource : source ≤ D ^ 2 * (∑ l, X l) + B * weight := calc
    source ≤ ∑ l, D ^ 2 * (X l + B * w l ^ 2) := by
      refine Finset.sum_le_sum fun l _ ↦ ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hX l) (sq_nonneg D)
    _ = _ := by
      simp only [weight, mul_add, Finset.mul_sum, Finset.sum_add_distrib, mul_left_comm (D ^ 2) B]
  have herror : U ≤ U * weight := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hweight hU
  have hcompare : t * source - z ≤ (∑ l, P l) + (t * B + U) * weight := by
    have hscaled := mul_le_mul_of_nonneg_left hsource ht
    linarith only [hscaled, hz, herror]
  change source ≤ C * (∑ l, P l) + (C * (t * B + U)) * weight
  calc
    source ≤ C * (t * source - z) := hd
    _ ≤ C * ((∑ l, P l) + (t * B + U) * weight) :=
      mul_le_mul_of_nonneg_left hcompare hC.le
    _ = _ := by rw [mul_add, mul_assoc C]

/-- Transfer a weighted height estimate to squared costs after rounding the weights by at
most a factor of two. This is the numerical comparison for `eq:high-height-comparison`
in §4 of *The Abelian Zilber–Pink Conjecture* (24 September 2026). -/
theorem transfer_height_cost {s : ℕ} (w v A H B P : Fin s → ℝ) {c C D U T : ℝ}
    (hc : 0 < c) (hC : 0 < C) (hD : 1 ≤ D) (hU : 0 ≤ U) (hT : 1 + U + C * c ≤ T)
    (hw : ∀ l, 1 ≤ w l) (hv : ∀ l, w l ≤ v l ∧ v l ≤ 2 * w l)
    (hA : ∀ l, 0 ≤ A l) (hB : ∀ l, 0 ≤ B l)
    (hleft : ∀ l, A l ≤ c * (1 + H l))
    (hright : ∀ l, P l ≤ c * (1 + D ^ 2 * B l))
    (hd : (∑ l, D ^ 2 * w l ^ 2 * H l) ≤ C * (∑ l, P l) + U * ∑ l, D ^ 2 * w l ^ 2) :
    (∑ l, v l ^ 2 * A l) ≤ (4 * c * (1 + C * c)) * ((∑ l, B l) + T * ∑ l, v l ^ 2) := by
  let wSq := ∑ l, w l ^ 2
  let vSq := ∑ l, v l ^ 2
  let hSum := ∑ l, w l ^ 2 * H l
  let bSum := ∑ l, B l
  have hw₀ (l : Fin s) : 0 ≤ w l := zero_le_one.trans (hw l)
  have hv₀ (l : Fin s) : 0 ≤ v l := (hw₀ l).trans (hv l).1
  have hwSq₀ : 0 ≤ wSq := Finset.sum_nonneg fun l _ ↦ sq_nonneg (w l)
  have hvSq₀ : 0 ≤ vSq := Finset.sum_nonneg fun l _ ↦ sq_nonneg (v l)
  have hwv : wSq ≤ vSq :=
    Finset.sum_le_sum fun l _ ↦ pow_le_pow_left₀ (hw₀ l) (hv l).1 2
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  have hCc : 0 ≤ C * c := mul_nonneg hC.le hc.le
  have hP : (∑ l, P l) ≤ c * (D ^ 2 * (wSq + bSum)) := calc
    (∑ l, P l) ≤ ∑ l, c * (D ^ 2 * w l ^ 2 + D ^ 2 * B l) := by
      refine Finset.sum_le_sum fun l _ ↦ (hright l).trans ?_
      apply mul_le_mul_of_nonneg_left _ hc.le
      exact add_le_add (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hD)
        (one_le_pow₀ (hw l))) le_rfl
    _ = _ := by
      simp only [wSq, bSum, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  have hHeight : hSum ≤ C * c * bSum + (C * c + U) * wSq := by
    apply (mul_le_mul_iff_right₀ (pow_pos hD₀ 2)).mp
    calc
      D ^ 2 * hSum ≤ C * (∑ l, P l) + U * (D ^ 2 * wSq) := by
        simpa only [hSum, wSq, Finset.mul_sum, mul_assoc] using hd
      _ ≤ C * (c * (D ^ 2 * (wSq + bSum))) + U * (D ^ 2 * wSq) :=
        add_le_add (mul_le_mul_of_nonneg_left hP hC.le) le_rfl
      _ = _ := by ring
  have hSource : (∑ l, v l ^ 2 * A l) ≤ 4 * c * (wSq + hSum) := calc
    (∑ l, v l ^ 2 * A l) ≤ ∑ l, (4 * w l ^ 2) * (c * (1 + H l)) := by
      refine Finset.sum_le_sum fun l _ ↦ ?_
      have hround : v l ^ 2 ≤ 4 * w l ^ 2 := calc
        v l ^ 2 ≤ (2 * w l) ^ 2 := pow_le_pow_left₀ (hv₀ l) (hv l).2 2
        _ = 4 * w l ^ 2 := by ring
      exact (mul_le_mul_of_nonneg_right hround (hA l)).trans
        (mul_le_mul_of_nonneg_left (hleft l) (by positivity))
    _ = _ := by
      have hterm (l : Fin s) : (4 * w l ^ 2) * (c * (1 + H l)) =
          (4 * c) * (w l ^ 2 + w l ^ 2 * H l) := by ring
      simp only [hterm]
      simp only [wSq, hSum, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  have hT₀ : 0 ≤ T := by linarith only [hT, hU, hCc]
  have hThreshold : (1 + U + C * c) * wSq ≤ T * vSq :=
    (mul_le_mul_of_nonneg_right hT hwSq₀).trans (mul_le_mul_of_nonneg_left hwv hT₀)
  have hb₀ : 0 ≤ bSum := Finset.sum_nonneg fun l _ ↦ hB l
  change _ ≤ (4 * c * (1 + C * c)) * (bSum + T * vSq)
  rw [mul_assoc]
  refine hSource.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  calc
    wSq + hSum ≤ C * c * bSum + (1 + U + C * c) * wSq := by linarith only [hHeight]
    _ ≤ C * c * bSum + T * vSq := add_le_add le_rfl hThreshold
    _ ≤ (1 + C * c) * (bSum + T * vSq) := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) hb₀)
        (le_mul_of_one_le_left (mul_nonneg hT₀ hvSq₀) (by linarith))

end SectionConjecture.Phase2.AllHigh
