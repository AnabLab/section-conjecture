import SectionConjecture.Phase2.NodeAnnulusDivisor
import SectionConjecture.Phase2.NodeAnnulusPoints

/-!
# An explicit function for the prime two

In the curve of §5, `prop:arbitrary-roots`, of *The p-adic section conjecture*
(6 October 2026), take a ramification point `(β,b)` of the quadratic projection
whose reduction avoids the chosen branch. The identity
`(t - β)² = (t - α)(z^ℓ - b^ℓ)` gives a function `(t - α)(z - b)` with even
horizontal divisor. Its value is `|t|` throughout the chosen annulus.
-/

namespace SectionConjecture.Phase2.NodeAnnulus

open scoped IntermediateField

variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {W V : ValuationSubring L} {t z : L} {α η : K} {ℓ : ℕ}

private theorem unit_of_quadratic {x d y : L}
    (he : (x - d) ^ 2 = x * y) (hd : V.valuation d = 1) (hy : V.valuation y ≤ 1) :
    V.valuation x = 1 := by
  have h : V.valuation (x - d) ^ 2 ≤ V.valuation x := by
    rw [← map_pow, he, map_mul]
    exact mul_le_of_le_one_right zero_le hy
  rcases lt_trichotomy (V.valuation x) 1 with hx | hx | hx
  · rw [V.valuation.map_sub_eq_of_lt_right (hx.trans_eq hd.symm), hd, one_pow] at h
    exact (hx.not_ge h).elim
  · exact hx
  · rw [V.valuation.map_sub_eq_of_lt_left (hd.trans_lt hx), sq] at h
    exact (h.not_gt (lt_mul_of_one_lt_right (zero_lt_one.trans hx) hx)).elim

private theorem power_difference {b : L} (hb : V.valuation b = 1)
    (hℓ : V.valuation (ℓ : L) = 1) (h : V.valuation (z - b) < 1) :
    V.valuation (z - b) = V.valuation (z ^ ℓ - b ^ ℓ) := by
  have hb0 : b ≠ 0 := V.valuation.ne_zero_iff.mp (by rw [hb]; exact one_ne_zero)
  have hd : V.valuation (z / b - 1) = V.valuation (z - b) := by
    rw [div_sub_one hb0, map_div₀, hb, div_one]
  rw [← hd, sub_one_le_of_pow hℓ (hd.trans_lt h), div_pow, div_sub_one (pow_ne_zero _ hb0),
    map_div₀, map_pow, hb, one_pow, div_one]

private theorem square_at_horizontal (D : IsCyclicCover W t z α η ℓ)
    [CharZero K] {b β : K} (hb : b ≠ 0) (hd : β - α ≠ 0)
    (he : (t - algebraMap K L β) ^ 2 =
      (t - algebraMap K L α) * (z ^ ℓ - algebraMap K L b ^ ℓ))
    (hc : ∀ c : K, algebraMap K L c ∈ V) :
    ∃ u ∈ K⟮t⟯⟮z⟯,
      V.valuation ((t - algebraMap K L α) * (z - algebraMap K L b)) = V.valuation u ^ 2 := by
  have : V.valuation.IsTrivialOn K := .of_le_one _ fun c ↦ (V.valuation_le_one_iff _).mpr (hc c)
  have hb1 : V.valuation (algebraMap K L b) = 1 := Valuation.IsTrivialOn.eq_one b hb
  have hd1 : V.valuation (algebraMap K L (β - α)) = 1 := Valuation.IsTrivialOn.eq_one _ hd
  have hℓ : V.valuation (ℓ : L) = 1 := by
    rw [← map_natCast (algebraMap K L)]
    exact Valuation.IsTrivialOn.eq_one _ (Nat.cast_ne_zero.mpr D.prime.ne_zero)
  have ht : t - algebraMap K L β ∈ K⟮t⟯⟮z⟯ :=
    IntermediateField.algebraMap_mem K⟮t⟯⟮z⟯
      (⟨_, sub_mem (IntermediateField.mem_adjoin_simple_self _ _)
        (IntermediateField.algebraMap_mem _ β)⟩ : K⟮t⟯)
  have hv := congrArg V.valuation he
  rw [map_pow, map_mul] at hv
  rw [map_mul]
  by_cases hn : V.valuation (z - algebraMap K L b) < 1
  · refine ⟨_, ht, ?_⟩
    rw [power_difference hb1 hℓ hn, hv]
  rcases le_or_gt (V.valuation z) 1 with hz | hz
  · have hu : V.valuation (z - algebraMap K L b) = 1 :=
      le_antisymm (V.valuation.map_sub_le hz hb1.le) (not_lt.mp hn)
    have hy : V.valuation (z ^ ℓ - algebraMap K L b ^ ℓ) ≤ 1 :=
      V.valuation.map_sub_le (by rw [map_pow]; exact pow_le_one₀ zero_le hz)
        (by rw [map_pow, hb1, one_pow])
    have hx : V.valuation (t - algebraMap K L α) = 1 := by
      refine unit_of_quadratic ?_ hd1 hy
      rw [map_sub (algebraMap K L), sub_sub_sub_cancel_right]
      exact he
    exact ⟨1, one_mem _, by rw [hu, hx, map_one, one_pow, one_mul]⟩
  obtain ⟨n, hn⟩ := D.odd
  have hz0 : V.valuation z ≠ 0 := (zero_lt_one.trans hz).ne'
  have hgt : V.valuation (algebraMap K L b ^ ℓ) < V.valuation (z ^ ℓ) := by
    rw [map_pow, hb1, one_pow, map_pow]
    exact one_lt_pow₀ hz D.prime.ne_zero
  rw [V.valuation.map_sub_eq_of_lt_left hgt, map_pow, hn] at hv
  refine ⟨_, div_mem ht (pow_mem (IntermediateField.mem_adjoin_simple_self _ z) n), ?_⟩
  rw [V.valuation.map_sub_eq_of_lt_left (hb1.trans_lt hz), map_div₀, div_pow, hv,
    map_pow, ← pow_mul, Nat.mul_comm n 2, pow_succ, mul_comm (_ ^ (2 * n)) _, ← mul_assoc,
    mul_div_cancel_right₀ _ (pow_ne_zero _ hz0)]

private theorem exists_ramification_point [IsAlgClosed K] [CharZero K] [CharZero L]
    (D : IsCyclicCover W t z α η ℓ) :
    ∃ β b : K, β - α ≠ 0 ∧ b ≠ 0 ∧ W.valuation (algebraMap K L b - algebraMap K L η) = 1 ∧
      (t - algebraMap K L β) ^ 2 =
        (t - algebraMap K L α) * (z ^ ℓ - algebraMap K L b ^ ℓ) := by
  let i := algebraMap K L
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (α * (α - 1)) two_pos
  have ha : α ≠ 1 := by
    rintro rfl
    simpa using D.lt_one
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, zero_pow two_ne_zero] at hs
    exact mul_ne_zero D.ne_zero (sub_ne_zero.mpr ha) hs.symm
  let β := α + s
  have hβ : W.valuation (i β) < 1 := by
    rw [show β = α + s from rfl, map_add]
    refine W.valuation.map_add_lt D.lt_one (lt_of_pow_lt_pow_left₀ 2 zero_le ?_)
    rw [← map_pow, ← map_pow, hs, map_mul, map_mul, map_sub i, map_one, one_pow]
    exact (mul_le_of_le_one_right zero_le
      (W.valuation.map_sub_le D.lt_one.le (by simp))).trans_lt D.lt_one
  have hβ' : β ^ 2 = α * (2 * β - 1) := by
    dsimp [β]
    linear_combination hs
  have hv : W.valuation (i (2 * β - 1)) = 1 := by
    rw [map_sub, map_one, W.valuation.map_sub_eq_of_lt_right, map_one]
    rw [map_mul, map_mul, map_ofNat, map_one]
    exact (mul_le_of_le_one_left zero_le
      ((W.valuation_le_one_iff (2 : L)).mpr (by simp))).trans_lt hβ
  have hne : 2 * β - 1 ≠ 0 := by
    intro h
    rw [h, map_zero, map_zero] at hv
    exact zero_ne_one hv
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (2 * β - 1) D.prime.pos
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hne (hb.symm.trans (zero_pow D.prime.ne_zero))
  have : NeZero (ℓ : K) := ⟨Nat.cast_ne_zero.mpr D.prime.ne_zero⟩
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K ℓ
  have hfar : ∃ c : K, c ^ ℓ = 2 * β - 1 ∧ ¬ W.valuation (i c - i η) < 1 := by
    by_contra! h
    have hξb : (ξ * b) ^ ℓ = 2 * β - 1 := by rw [mul_pow, hξ.pow_eq_one, one_mul, hb]
    have he := branch_root_unique D.prime.pos D.valuation_prime D.root
      (h _ hξb) (h _ hb) (hξb.trans hb.symm)
    exact hξ.ne_one D.prime.one_lt (mul_right_cancel₀ hb0 (he.trans (one_mul b).symm))
  obtain ⟨c, hc, hc'⟩ := hfar
  have hv' : W.valuation (i c) = 1 := by
    apply (pow_eq_one_iff_of_nonneg zero_le D.prime.ne_zero).mp
    rw [← map_pow, ← map_pow, hc, hv]
  refine ⟨β, c, by simpa [β] using hs0, ?_,
    le_antisymm (W.valuation.map_sub_le hv'.le (D.valuation_root W D.root).le)
      (not_lt.mp hc'), ?_⟩
  · intro h
    rw [h, map_zero, map_zero] at hv'
    exact zero_ne_one hv'
  · have hβL : i β ^ 2 = i α * (2 * i β - 1) := by
      rw [← map_pow, hβ', map_mul, map_sub, map_mul, map_ofNat, map_one]
    rw [← map_pow (algebraMap K L), hc, map_sub, map_mul, map_ofNat, map_one]
    have he := (eq_div_iff (D.t_ne α)).mp D.pow_eq
    dsimp [i] at hβL
    linear_combination hβL - he

/-- The two-torsion case of §5, `prop:arbitrary-roots`, via a ramification
point of the quadratic projection. No restriction on the residue prime
beyond the one in `IsCyclicCover` is needed. -/
theorem exists_square_function [IsAlgClosed K] [CharZero K] [CharZero L]
    (D : IsCyclicCover W t z α η ℓ) :
    ∃ g ∈ K⟮t⟯⟮z⟯,
      (∀ V : ValuationSubring L, (∀ c : K, algebraMap K L c ∈ V) →
        ∃ u ∈ K⟮t⟯⟮z⟯, V.valuation g = V.valuation u ^ 2) ∧
      ∀ V ∈ annulus W t z α η, V.valuation g = V.valuation t := by
  obtain ⟨β, b, hd, hb, hfar, he⟩ := exists_ramification_point D
  have hc (c : K) : algebraMap K L c ∈ K⟮t⟯⟮z⟯ := IntermediateField.algebraMap_mem K⟮t⟯⟮z⟯
    (algebraMap K K⟮t⟯ c)
  have ht : t ∈ K⟮t⟯⟮z⟯ := IntermediateField.algebraMap_mem K⟮t⟯⟮z⟯
    (⟨t, IntermediateField.mem_adjoin_simple_self _ _⟩ : K⟮t⟯)
  refine ⟨_, mul_mem (sub_mem ht (hc α))
    (sub_mem (IntermediateField.mem_adjoin_simple_self _ z) (hc b)),
    fun _ hV ↦ square_at_horizontal D hb hd he hV, fun V hV ↦ ?_⟩
  have hfar' : V.valuation (algebraMap K L b - algebraMap K L η) = 1 := by
    rw [← map_sub]
    exact (hV.2.1.isEquiv.eq_one_iff_eq_one (x := b - η)).mpr (by simpa using hfar)
  rw [map_mul, V.valuation.map_sub_eq_of_lt_left hV.2.2.1, show z - algebraMap K L b =
    (z - algebraMap K L η) - (algebraMap K L b - algebraMap K L η) by ring,
    V.valuation.map_sub_eq_of_lt_right (hV.2.2.2.2.trans_eq hfar'.symm), hfar', mul_one]

end SectionConjecture.Phase2.NodeAnnulus
