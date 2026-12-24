import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Data.Nat.Choose.Factorization

/-!
# The levels `q_j` and the Kummer equation (§3, step D3.2)

Step D3.2 of the split of #869 (`metrodisks.tex` l.130–175). Let `ε_j = ζ_{p^j} − 1` and
`q_j = ‖(1 + ε_j V)^{p^N} − 1‖` (Gauss norm on the unit disk) for `1 ≤ j ≤ N`.

* (a) `level_eq`: `q_j = ‖p^{N−j+1} (ζ_p − 1)‖`. So `0 < q_1 < ⋯ < q_N < 1` (`level_pos`,
  `strictMonoOn_level`, `level_lt_one`), and `q_j` lies in the value group.
* (b) `exists_reduction`: divided by any scalar of norm `q_j`, `(1 + ε_j V)^{p^N} − 1` has integral
  coefficients and reduces to `w · (V^p − V)^{p^{j−1}}` in `κ[V]`, with `w ≠ 0`.
* (c) `rootDist_eq_iff`: the distance from `u ∈ ℂ_p` to `μ_{p^N}` (`rootDist`) is `‖ε_j‖` exactly
  when `‖u^{p^N} − 1‖ = q_j`. No hypothesis `‖u‖ = 1` is needed.

The Gauss norm is Mathlib's `Polynomial.gaussNorm` for the absolute value
`NormedField.toAbsoluteValue ℂ_[p]` at `c = 1`, i.e. the maximum of the norms of the coefficients.

All statements hold for every primitive `p^j`-th root of unity `ζ`, not only for the chosen one
`zeta p j` (`gaussNorm_kummerPoly`, `norm_sub_one_eq`).

The proof of (a) and (b) is a computation with the coefficients `C(p^N, k) ε^k`: if
`θ = ‖ε_j‖`, then `θ^{p^{j−1}(p−1)} = ‖p‖` (`norm_eps_pow`, from `Φ_{p^j}(1) = p`), and
`‖C(p^N, k)‖ = ‖p‖^{N − v_p(k)}`. The exponent of `θ` in `‖C(p^N, k) ε^k‖` is minimal exactly at
`k = p^{j−1}` and `k = p^j` (`exponent_le`), and the two residues cancel at `V = 1`. For (c),
`‖u^{p^N} − 1‖ = ∏_ξ max(s, ‖ξ − 1‖)` with `s = rootDist p N u` (`norm_pow_sub_one`), while the
Gauss norm is multiplicative, so `q_j` is the same product at `s = ‖ε_j‖`. The product is strictly
increasing in `s`.
-/

noncomputable section

open IsLocalRing Polynomial Finset

namespace SectionConjecture.MetroLevels

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝒪" => PadicComplexInt p

/-! ### Integers of `ℂ_p` and norms of natural numbers -/

theorem mem_iff_norm_le_one (x : ℂ_[p]) : x ∈ 𝒪 ↔ ‖x‖ ≤ 1 := by
  rw [PadicComplex.norm_eq_norm]
  exact (Valued.toNormedField.norm_le_one_iff (L := ℂ_[p]) (Γ₀ := NNReal)).symm

theorem norm_coe_le_one (x : 𝒪) : ‖(x : ℂ_[p])‖ ≤ 1 := (mem_iff_norm_le_one _).1 x.2

theorem mem_maximalIdeal_iff (x : 𝒪) : x ∈ maximalIdeal 𝒪 ↔ ‖(x : ℂ_[p])‖ < 1 := by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro h
    by_contra h1
    have h1' : ‖(x : ℂ_[p])‖ = 1 := le_antisymm (norm_coe_le_one x) (not_lt.mp h1)
    apply h
    have hx0 : (x : ℂ_[p]) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at h1'
      exact zero_ne_one h1'
    have hinv : (x : ℂ_[p])⁻¹ ∈ 𝒪 :=
      (mem_iff_norm_le_one _).2 (by rw [norm_inv, h1', inv_one])
    exact isUnit_iff_exists_inv.mpr ⟨⟨_, hinv⟩, Subtype.ext (by simp [hx0])⟩
  · intro h hu
    obtain ⟨y, hy⟩ := hu.exists_right_inv
    have h2 : ‖(x : ℂ_[p])‖ * ‖(y : ℂ_[p])‖ = 1 := by
      rw [← norm_mul]
      have : (x : ℂ_[p]) * y = 1 := by exact_mod_cast congrArg Subtype.val hy
      rw [this, norm_one]
    nlinarith [norm_coe_le_one y, norm_nonneg (y : ℂ_[p]), norm_nonneg (x : ℂ_[p])]

theorem residue_eq_zero_iff (x : 𝒪) : residue 𝒪 x = 0 ↔ ‖(x : ℂ_[p])‖ < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_iff]

theorem norm_natCast_eq_padic (n : ℕ) : ‖(n : ℂ_[p])‖ = ‖(n : ℚ_[p])‖ := by
  rw [← PadicComplex.norm_extends']
  congr 1
  exact (map_natCast (algebraMap ℚ_[p] ℂ_[p]) n).symm

theorem norm_natCast_eq_one {n : ℕ} (h : ¬ p ∣ n) : ‖(n : ℂ_[p])‖ = 1 := by
  rw [norm_natCast_eq_padic]
  simpa [(Fact.out : p.Prime).coprime_iff_not_dvd] using h

theorem norm_prime_pos : 0 < ‖(p : ℂ_[p])‖ :=
  norm_pos_iff.2 (Nat.cast_ne_zero.2 hp.out.ne_zero)

theorem norm_prime_lt_one : ‖(p : ℂ_[p])‖ < 1 := by
  rw [norm_natCast_eq_padic, Padic.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)

/-- `‖n‖ = ‖p‖^{v_p(n)}` for `n ≠ 0`. -/
theorem norm_natCast_eq_pow {n : ℕ} (hn : n ≠ 0) :
    ‖(n : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ ^ n.factorization p := by
  conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n p]
  push_cast
  rw [norm_mul, norm_pow, norm_natCast_eq_one (Nat.not_dvd_ordCompl hp.out hn), mul_one]

/-! ### Roots of unity -/

theorem norm_eq_one_of_pow_eq_one {ξ : ℂ_[p]} {n : ℕ} (h : ξ ^ n = 1) (hn : n ≠ 0) :
    ‖ξ‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn).1 (by rw [← norm_pow, h, norm_one])

theorem norm_pow_sub_one_le {ξ : ℂ_[p]} (hξ : ‖ξ‖ = 1) (k : ℕ) : ‖ξ ^ k - 1‖ ≤ ‖ξ - 1‖ := by
  rw [← geom_sum_mul, norm_mul]
  have : ‖∑ i ∈ range k, ξ ^ i‖ ≤ 1 :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
      fun i _ ↦ by rw [norm_pow, hξ, one_pow]
  nlinarith [norm_nonneg (ξ - 1), norm_nonneg (∑ i ∈ range k, ξ ^ i)]

/-- Primitive roots of the same order are at the same distance from `1`. -/
theorem norm_sub_one_eq_of_isPrimitiveRoot {ζ ξ : ℂ_[p]} {n : ℕ} [NeZero n]
    (hζ : IsPrimitiveRoot ζ n) (hξ : IsPrimitiveRoot ξ n) : ‖ξ - 1‖ = ‖ζ - 1‖ := by
  have key : ∀ {a b : ℂ_[p]}, IsPrimitiveRoot a n → IsPrimitiveRoot b n → ‖b - 1‖ ≤ ‖a - 1‖ := by
    intro a b ha hb
    obtain ⟨i, -, rfl⟩ := ha.eq_pow_of_pow_eq_one hb.pow_eq_one
    exact norm_pow_sub_one_le (norm_eq_one_of_pow_eq_one ha.pow_eq_one (NeZero.ne n)) i
  exact le_antisymm (key hζ hξ) (key hξ hζ)

/-- `‖ζ − 1‖^{p^i (p − 1)} = ‖p‖` for a primitive `p^{i+1}`-th root of unity, from
`Φ_{p^{i+1}}(1) = p`. -/
theorem norm_sub_one_pow_totient {ζ : ℂ_[p]} {i : ℕ} (hζ : IsPrimitiveRoot ζ (p ^ (i + 1))) :
    ‖ζ - 1‖ ^ (p ^ i * (p - 1)) = ‖(p : ℂ_[p])‖ := by
  have hpos : 0 < p ^ (i + 1) := pow_pos hp.out.pos _
  have : NeZero (p ^ (i + 1)) := ⟨hpos.ne'⟩
  have h1 := eval_one_cyclotomic_prime_pow (R := ℂ_[p]) (p := p) i
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots hζ, eval_prod] at h1
  simp only [eval_sub, eval_X, eval_C] at h1
  rw [← h1, norm_prod, ← Nat.totient_prime_pow_succ hp.out, ← hζ.card_primitiveRoots,
    ← prod_const]
  refine prod_congr rfl fun μ hμ ↦ ?_
  have h := norm_sub_one_eq_of_isPrimitiveRoot hζ ((mem_primitiveRoots hpos).1 hμ)
  simp only [norm_sub_rev (1 : ℂ_[p])]
  first | exact h | exact h.symm

/-! ### The chosen roots of unity and `ε_j` -/

theorem exists_isPrimitiveRoot (j : ℕ) : ∃ ζ : ℂ_[p], IsPrimitiveRoot ζ (p ^ j) := by
  have : NeZero (p : ℂ_[p]) := ⟨Nat.cast_ne_zero.2 hp.out.ne_zero⟩
  exact HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (p ^ j)

/-- A chosen primitive `p^j`-th root of unity `ζ_{p^j}` in `ℂ_p`. -/
def zeta (p : ℕ) [Fact p.Prime] (j : ℕ) : ℂ_[p] := (exists_isPrimitiveRoot j).choose

theorem isPrimitiveRoot_zeta (j : ℕ) : IsPrimitiveRoot (zeta p j) (p ^ j) :=
  (exists_isPrimitiveRoot j).choose_spec

/-- `ε_j = ζ_{p^j} − 1`. -/
def eps (p : ℕ) [Fact p.Prime] (j : ℕ) : ℂ_[p] := zeta p j - 1

/-- `‖ζ − 1‖ = ‖ε_j‖` for every primitive `p^j`-th root of unity `ζ`. -/
theorem norm_sub_one_eq {ζ : ℂ_[p]} {j : ℕ} (hζ : IsPrimitiveRoot ζ (p ^ j)) :
    ‖ζ - 1‖ = ‖eps p j‖ := by
  have : NeZero (p ^ j) := ⟨(pow_pos hp.out.pos _).ne'⟩
  exact norm_sub_one_eq_of_isPrimitiveRoot (isPrimitiveRoot_zeta j) hζ

/-- `‖ε_j‖^{p^{j−1}(p−1)} = ‖p‖`. -/
theorem norm_eps_pow {j : ℕ} (hj : 1 ≤ j) :
    ‖eps p j‖ ^ (p ^ (j - 1) * (p - 1)) = ‖(p : ℂ_[p])‖ := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
  exact norm_sub_one_pow_totient (isPrimitiveRoot_zeta (i + 1))

theorem norm_eps_pos {j : ℕ} (hj : 1 ≤ j) : 0 < ‖eps p j‖ := by
  refine norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ ?_)
  have := (isPrimitiveRoot_zeta (p := p) j).eq_orderOf
  rw [h, orderOf_one] at this
  exact (Nat.one_lt_pow (by omega : j ≠ 0) hp.out.one_lt).ne this.symm

theorem norm_eps_lt_one {j : ℕ} (hj : 1 ≤ j) : ‖eps p j‖ < 1 := by
  have h := norm_eps_pow (p := p) hj
  have hn : p ^ (j - 1) * (p - 1) ≠ 0 :=
    Nat.mul_ne_zero (pow_pos hp.out.pos _).ne' (by have := hp.out.two_le; omega)
  by_contra h1
  have : 1 ≤ ‖eps p j‖ ^ (p ^ (j - 1) * (p - 1)) := one_le_pow₀ (not_lt.1 h1)
  linarith [norm_prime_lt_one (p := p)]

/-- `‖ε_j‖^{p^{j−1}} = ‖ε_1‖`. -/
theorem norm_eps_pow_eq {j : ℕ} (hj : 1 ≤ j) : ‖eps p j‖ ^ p ^ (j - 1) = ‖eps p 1‖ := by
  have h1 := norm_eps_pow (p := p) hj
  have h2 := norm_eps_pow (p := p) le_rfl
  rw [Nat.sub_self, pow_zero, one_mul] at h2
  rw [pow_mul, ← h2] at h1
  exact (pow_left_inj₀ (by positivity) (norm_nonneg _)
    (by have := hp.out.two_le; omega)).1 h1

/-! ### An inequality of exponents -/

theorem pred_mul_succ_add_one_le (P d : ℕ) : P * (d + 1) + 1 ≤ (P + 1) ^ (d + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_right (P + 1) ih, Nat.zero_le (P * P * (d + 1))]

theorem pred_mul_succ_add_one_lt (P d : ℕ) (hP : 1 ≤ P) (hd : 1 ≤ d) :
    P * (d + 1) + 1 < (P + 1) ^ (d + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have := pred_mul_succ_add_one_le P d
  rw [pow_succ]
  nlinarith [Nat.mul_le_mul_right (P + 1) this, Nat.mul_le_mul hP hP]

theorem exponent_aux_le {A B P c d m : ℕ} (hA : 1 ≤ A) (hm : 1 ≤ m) (hB : d = 0 → B = 1)
    (hP : 1 ≤ P) :
    A * B * P * c + A * B ≤ A * B * P * (c + d) + A * m ∧
      (A * B * P * c + A * B = A * B * P * (c + d) + A * m → d = 0 ∧ m = 1) := by
  have e : A * B * P * (c + d) = A * B * P * c + A * B * (P * d) := by ring
  rw [e]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [hB rfl, mul_one, mul_zero, add_zero]
    have : A ≤ A * m := Nat.le_mul_of_pos_right A hm
    refine ⟨by omega, fun h ↦ ⟨by simp, ?_⟩⟩
    exact Nat.eq_of_mul_eq_mul_left hA (by omega : A * m = A * 1)
  · have h1 : A * B ≤ A * B * (P * d) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hP hd)
    have h2 : 0 < A * m := Nat.mul_pos hA hm
    exact ⟨by omega, fun h ↦ by omega⟩

theorem exponent_aux_lt {A Q P c d m : ℕ} (hA : 1 ≤ A) (hm : 1 ≤ m) (hQ : P * (d + 1) + 1 ≤ Q)
    (hQ' : 1 ≤ d → P * (d + 1) + 1 < Q) (hQ0 : d = 0 → Q = P + 1) :
    A * P * (c + (d + 1)) + A ≤ A * P * c + A * Q * m ∧
      (A * P * (c + (d + 1)) + A = A * P * c + A * Q * m → d = 0 ∧ m = 1) := by
  have e : A * P * (c + (d + 1)) + A = A * P * c + A * (P * (d + 1) + 1) := by ring
  rw [e]
  have h1 : A * (P * (d + 1) + 1) ≤ A * Q := Nat.mul_le_mul_left A hQ
  have h2 : A * Q ≤ A * Q * m := Nat.le_mul_of_pos_right _ hm
  refine ⟨by omega, fun h ↦ ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨rfl, ?_⟩
    rw [hQ0 rfl] at h
    simp only [zero_add, mul_one] at h
    have h3 : A * (P + 1) * m = A * (P + 1) * 1 := by rw [mul_one]; omega
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hA (Nat.succ_pos P)) h3
  · have := Nat.mul_lt_mul_of_pos_left (hQ' hd) (show 0 < A by omega)
    omega

/-- **The exponent of `‖ε_j‖` in the coefficients.** Write `j = i + 1` and
`φ = p^i (p − 1)`. For `1 ≤ k ≤ p^N`, the coefficient `C(p^N, k) ε_j^k` has norm
`‖ε_j‖^{φ (N − v_p(k)) + k}`. This exponent is at least `φ (N − i) + p^i`, with equality only at
`k = p^i` and `k = p^{i+1}`. -/
theorem exponent_le {i N k : ℕ} (hiN : i + 1 ≤ N) (hk0 : k ≠ 0) (hkN : k ≤ p ^ N) :
    p ^ i * (p - 1) * (N - i) + p ^ i ≤ p ^ i * (p - 1) * (N - k.factorization p) + k ∧
      (p ^ i * (p - 1) * (N - i) + p ^ i =
          p ^ i * (p - 1) * (N - k.factorization p) + k → k = p ^ i ∨ k = p ^ (i + 1)) := by
  have hp1 := hp.out.one_lt
  obtain ⟨P, hP⟩ : ∃ P, p = P + 1 := ⟨p - 1, by omega⟩
  have hP1 : 1 ≤ P := by omega
  have hpP : p - 1 = P := by omega
  set v := k.factorization p
  set m := k / p ^ v
  have hk : k = p ^ v * m := (Nat.ordProj_mul_ordCompl_eq_self k p).symm
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, mul_zero] at hk; exact absurd hk hk0
    · exact h
  have hvN : v ≤ N := by
    have : p ^ v ≤ p ^ N := (Nat.ordProj_le p hk0).trans hkN
    exact (Nat.pow_le_pow_iff_right hp1).1 this
  rw [hpP]
  rcases le_or_gt v i with hvi | hiv
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hvi
    have hNv : N - v = N - i + d := by omega
    have key := exponent_aux_le (A := p ^ v) (B := p ^ d) (P := P) (c := N - i) (d := d)
      (Nat.one_le_pow _ _ hp.out.pos) hm1 (fun h ↦ by rw [h, pow_zero]) hP1
    rw [← pow_add, ← hd, ← hNv, ← hk] at key
    refine ⟨key.1, fun h ↦ Or.inl ?_⟩
    obtain ⟨hd0, hm⟩ := key.2 h
    rw [hk, hm, mul_one, hd, hd0, add_zero]
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hiv
    have hNi : N - i = N - v + (d + 1) := by omega
    have hQ := pred_mul_succ_add_one_le P d
    have hQ' := pred_mul_succ_add_one_lt P d hP1
    rw [← hP] at hQ hQ'
    have key := exponent_aux_lt (A := p ^ i) (Q := p ^ (d + 1)) (P := P) (c := N - v) (m := m)
      (Nat.one_le_pow _ _ hp.out.pos) hm1 hQ hQ' (fun h ↦ by rw [h, zero_add, pow_one, hP])
    rw [← hNi, ← pow_add, (by omega : i + (d + 1) = v), ← hk] at key
    refine ⟨key.1, fun h ↦ Or.inr ?_⟩
    obtain ⟨hd0, hm⟩ := key.2 h
    rw [hk, hm, mul_one, hd, hd0, add_zero]

/-! ### The Kummer polynomial and its Gauss norm -/

local notation "absv" => NormedField.toAbsoluteValue ℂ_[p]

/-- The **Kummer polynomial** `(1 + ε V)^{p^N} − 1`. -/
def kummerPoly (p : ℕ) [Fact p.Prime] (N : ℕ) (ε : ℂ_[p]) : ℂ_[p][X] :=
  (1 + C ε * X) ^ (p ^ N) - 1

theorem coeff_kummerPoly (N : ℕ) (ε : ℂ_[p]) (k : ℕ) :
    (kummerPoly p N ε).coeff k = if k = 0 then 0 else ε ^ k * ((p ^ N).choose k : ℂ_[p]) := by
  have ht : ∀ x : ℕ, (C ε * X) ^ x * 1 ^ (p ^ N - x) * ((p ^ N).choose x : ℂ_[p][X]) =
      C (ε ^ x * ((p ^ N).choose x : ℂ_[p])) * X ^ x := by
    intro x
    rw [one_pow, mul_one, mul_pow, ← C_pow, ← map_natCast C, C_mul]
    ring
  rw [kummerPoly, add_comm, add_pow, coeff_sub, finsetSum_coeff]
  simp only [ht, coeff_C_mul_X_pow, coeff_one]
  rw [sum_ite_eq]
  simp only [mem_range]
  split_ifs with h1 h2 h2 <;> simp_all [Nat.choose_eq_zero_of_lt]

theorem coeff_kummerPoly_eq_zero {N k : ℕ} (ε : ℂ_[p]) (hk : k = 0 ∨ p ^ N < k) :
    (kummerPoly p N ε).coeff k = 0 := by
  rw [coeff_kummerPoly]
  rcases hk with hk | hk
  · simp [hk]
  · simp [Nat.choose_eq_zero_of_lt hk]

theorem norm_coeff_kummerPoly {N k : ℕ} (ε : ℂ_[p]) (hk0 : k ≠ 0) (hkN : k ≤ p ^ N) :
    ‖(kummerPoly p N ε).coeff k‖ = ‖ε‖ ^ k * ‖(p : ℂ_[p])‖ ^ (N - k.factorization p) := by
  rw [coeff_kummerPoly]
  simp only [hk0, ↓reduceIte]
  rw [norm_mul, norm_pow,
    norm_natCast_eq_pow (Nat.choose_pos hkN).ne', Nat.factorization_choose_prime_pow hp.out hkN hk0]

theorem factorization_prime_pow (i : ℕ) : (p ^ i).factorization p = i := by
  simp [hp.out.factorization_self]

theorem prime_pow_mul_pred_add (i : ℕ) : p ^ i * (p - 1) + p ^ i = p ^ (i + 1) := by
  rw [pow_succ, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.out.one_le]

/-- The coefficients of `(1 + (ζ − 1) V)^{p^N} − 1` for a primitive `p^{i+1}`-th root of unity
`ζ`: all have norm at most `θ^E`, where `θ = ‖ζ − 1‖` and `E = p^i (p − 1)(N − i) + p^i`, with
equality only in degrees `p^i` and `p^{i+1}`. -/
theorem norm_coeff_kummerPoly_le {ζ : ℂ_[p]} {i N : ℕ} (hζ : IsPrimitiveRoot ζ (p ^ (i + 1)))
    (hiN : i + 1 ≤ N) (k : ℕ) :
    ‖(kummerPoly p N (ζ - 1)).coeff k‖ ≤ ‖ζ - 1‖ ^ (p ^ i * (p - 1) * (N - i) + p ^ i) ∧
      (k ≠ p ^ i → k ≠ p ^ (i + 1) →
        ‖(kummerPoly p N (ζ - 1)).coeff k‖ < ‖ζ - 1‖ ^ (p ^ i * (p - 1) * (N - i) + p ^ i)) := by
  have hθ0 : 0 < ‖ζ - 1‖ := by rw [norm_sub_one_eq hζ]; exact norm_eps_pos (by omega)
  have hθ1 : ‖ζ - 1‖ < 1 := by rw [norm_sub_one_eq hζ]; exact norm_eps_lt_one (by omega)
  by_cases hk : k = 0 ∨ p ^ N < k
  · rw [coeff_kummerPoly_eq_zero _ hk, norm_zero]
    exact ⟨by positivity, fun _ _ ↦ by positivity⟩
  simp only [not_or, not_lt] at hk
  rw [norm_coeff_kummerPoly _ hk.1 hk.2, ← norm_sub_one_pow_totient hζ, ← pow_mul, ← pow_add,
    add_comm k]
  obtain ⟨h1, h2⟩ := exponent_le hiN hk.1 hk.2
  refine ⟨pow_le_pow_of_le_one hθ0.le hθ1.le h1, fun hk1 hk2 ↦ ?_⟩
  refine pow_lt_pow_right_of_lt_one₀ hθ0 hθ1 (lt_of_le_of_ne h1 fun h ↦ ?_)
  rcases h2 h with h | h
  · exact hk1 h
  · exact hk2 h

theorem norm_coeff_kummerPoly_pow {ζ : ℂ_[p]} {i N : ℕ} (hζ : IsPrimitiveRoot ζ (p ^ (i + 1)))
    (hiN : i + 1 ≤ N) :
    ‖(kummerPoly p N (ζ - 1)).coeff (p ^ i)‖ = ‖ζ - 1‖ ^ (p ^ i * (p - 1) * (N - i) + p ^ i) ∧
      ‖(kummerPoly p N (ζ - 1)).coeff (p ^ (i + 1))‖ =
        ‖ζ - 1‖ ^ (p ^ i * (p - 1) * (N - i) + p ^ i) := by
  have h0 : ∀ l, p ^ l ≠ 0 := fun l ↦ (pow_pos hp.out.pos l).ne'
  have hle : ∀ l, l ≤ N → p ^ l ≤ p ^ N := fun l hl ↦ Nat.pow_le_pow_right hp.out.pos hl
  rw [norm_coeff_kummerPoly _ (h0 _) (hle _ (by omega)),
    norm_coeff_kummerPoly _ (h0 _) (hle _ hiN), factorization_prime_pow,
    factorization_prime_pow, ← norm_sub_one_pow_totient hζ, ← pow_mul, ← pow_mul, ← pow_add,
    ← pow_add]
  refine ⟨by ring_nf, congrArg _ ?_⟩
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hiN
  rw [show i + 1 + c - i = c + 1 by omega, show i + 1 + c - (i + 1) = c by omega,
    ← prime_pow_mul_pred_add i]
  ring

/-- The Gauss norm of `(1 + (ζ − 1) V)^{p^N} − 1` for a primitive `p^{i+1}`-th root `ζ`. -/
theorem gaussNorm_kummerPoly_eq_pow {ζ : ℂ_[p]} {i N : ℕ} (hζ : IsPrimitiveRoot ζ (p ^ (i + 1)))
    (hiN : i + 1 ≤ N) :
    (kummerPoly p N (ζ - 1)).gaussNorm absv 1 =
      ‖eps p (i + 1)‖ ^ (p ^ i * (p - 1) * (N - i) + p ^ i) := by
  rw [← norm_sub_one_eq hζ]
  obtain ⟨j, hj⟩ := (kummerPoly p N (ζ - 1)).exists_eq_gaussNorm absv 1
  have h1 := (kummerPoly p N (ζ - 1)).le_gaussNorm absv zero_le_one (p ^ i)
  simp only [one_pow, mul_one] at hj h1
  refine le_antisymm ?_ ?_
  · rw [hj]
    exact (norm_coeff_kummerPoly_le hζ hiN j).1
  · rw [← (norm_coeff_kummerPoly_pow hζ hiN).1]
    exact h1

/-! ### The levels `q_j` -/

/-- **The level** `q_j = ‖(1 + ε_j V)^{p^N} − 1‖`, the Gauss norm on the unit disk. -/
def level (p : ℕ) [Fact p.Prime] (N j : ℕ) : ℝ :=
  (kummerPoly p N (eps p j)).gaussNorm (NormedField.toAbsoluteValue ℂ_[p]) 1

/-- `q_j` does not depend on the choice of the primitive root `ζ_{p^j}`. -/
theorem gaussNorm_kummerPoly {ζ : ℂ_[p]} {N j : ℕ} (hζ : IsPrimitiveRoot ζ (p ^ j))
    (hj : 1 ≤ j) (hjN : j ≤ N) :
    (kummerPoly p N (ζ - 1)).gaussNorm absv 1 = level p N j := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [level, eps, gaussNorm_kummerPoly_eq_pow hζ hjN,
    gaussNorm_kummerPoly_eq_pow (isPrimitiveRoot_zeta _) hjN]

/-- **D3.2 (a), closed form:** `q_j = ‖p^{N−j+1} (ζ_p − 1)‖`. -/
theorem level_eq {N j : ℕ} (hj : 1 ≤ j) (hjN : j ≤ N) :
    level p N j = ‖(p : ℂ_[p]) ^ (N - j + 1) * eps p 1‖ := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have h1 := norm_eps_pow (p := p) hj
  have h2 := norm_eps_pow_eq (p := p) hj
  simp only [Nat.add_sub_cancel] at h1 h2
  rw [level, eps, gaussNorm_kummerPoly_eq_pow (isPrimitiveRoot_zeta _) hjN, pow_add,
    pow_mul, h1, h2, norm_mul, norm_pow, show N - (i + 1) + 1 = N - i by omega]

theorem level_eq_mul {N j : ℕ} (hj : 1 ≤ j) (hjN : j ≤ N) :
    level p N j = ‖(p : ℂ_[p])‖ ^ (N - j + 1) * ‖eps p 1‖ := by
  rw [level_eq hj hjN, norm_mul, norm_pow]

/-- **D3.2 (a):** `0 < q_j`. -/
theorem level_pos {N j : ℕ} (hj : 1 ≤ j) (hjN : j ≤ N) : 0 < level p N j := by
  rw [level_eq_mul hj hjN]
  exact mul_pos (pow_pos norm_prime_pos _) (norm_eps_pos le_rfl)

/-- **D3.2 (a):** `q_j < 1`. -/
theorem level_lt_one {N j : ℕ} (hj : 1 ≤ j) (hjN : j ≤ N) : level p N j < 1 := by
  rw [level_eq_mul hj hjN]
  have h1 : ‖(p : ℂ_[p])‖ ^ (N - j + 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) norm_prime_lt_one.le
  have h2 := norm_eps_lt_one (p := p) le_rfl
  nlinarith [norm_nonneg (eps p 1), pow_nonneg (norm_nonneg (p : ℂ_[p])) (N - j + 1)]

/-- **D3.2 (a):** `q_1 < q_2 < ⋯ < q_N`. -/
theorem strictMonoOn_level (N : ℕ) : StrictMonoOn (level p N) (Set.Icc 1 N) := by
  intro a ha b hb hab
  have := hb.2
  rw [level_eq_mul ha.1 ha.2, level_eq_mul hb.1 hb.2]
  refine mul_lt_mul_of_pos_right ?_ (norm_eps_pos le_rfl)
  exact pow_lt_pow_right_of_lt_one₀ norm_prime_pos norm_prime_lt_one (by omega)

/-- `q_j = ‖x‖` for some `x ∈ ℂ_p`, so radii at the level `q_j` lie in the value group. -/
theorem exists_norm_eq_level {N j : ℕ} (hj : 1 ≤ j) (hjN : j ≤ N) :
    ∃ x : ℂ_[p], ‖x‖ = level p N j :=
  ⟨_, (level_eq hj hjN).symm⟩

/-! ### The reduction of the Kummer polynomial -/

/-- The residue field `κ = 𝔽̄_p` of `𝒪_{ℂ_p}` has characteristic `p`. -/
theorem charP_residueField : CharP (ResidueField 𝒪) p := by
  rw [CharP.charP_iff_prime_eq_zero hp.out, ← map_natCast (residue 𝒪), residue_eq_zero_iff]
  simpa using norm_prime_lt_one (p := p)

/-- **D3.2 (b):** divided by a scalar `λ` of norm `q_j`, the polynomial `(1 + ε V)^{p^N} − 1`,
`ε = ζ − 1` for a primitive `p^j`-th root of unity `ζ`, has coefficients in `𝒪_{ℂ_p}`, and its
reduction is `w · (V^p − V)^{p^{j−1}}` with `w ∈ κ` nonzero. -/
theorem exists_reduction {ζ : ℂ_[p]} {N j : ℕ} (hζ : IsPrimitiveRoot ζ (p ^ j)) (hj : 1 ≤ j)
    (hjN : j ≤ N) (lam : ℂ_[p]) (hlam : ‖lam‖ = level p N j) :
    ∃ Q : 𝒪[X], Q.map (algebraMap 𝒪 ℂ_[p]) = C lam⁻¹ * kummerPoly p N (ζ - 1) ∧
      ∃ w : ResidueField 𝒪, w ≠ 0 ∧
        Q.map (residue 𝒪) = C w * (X ^ p - X) ^ (p ^ (j - 1)) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [Nat.add_sub_cancel]
  set K := kummerPoly p N (ζ - 1)
  set E := p ^ i * (p - 1) * (N - i) + p ^ i
  have hq : ‖lam‖ = ‖ζ - 1‖ ^ E := by
    rw [hlam, ← gaussNorm_kummerPoly hζ hj hjN, gaussNorm_kummerPoly_eq_pow hζ hjN,
      norm_sub_one_eq hζ]
  have hq0 : 0 < ‖lam‖ := hlam ▸ level_pos hj hjN
  have hlam0 : lam ≠ 0 := norm_pos_iff.1 hq0
  have hnorm : ∀ k, ‖(C lam⁻¹ * K).coeff k‖ = ‖K.coeff k‖ / ‖lam‖ := fun k ↦ by
    rw [coeff_C_mul, norm_mul, norm_inv, inv_mul_eq_div]
  have hle : ∀ k, ‖(C lam⁻¹ * K).coeff k‖ ≤ 1 := fun k ↦ by
    rw [hnorm, div_le_one hq0, hq]
    exact (norm_coeff_kummerPoly_le hζ hjN k).1
  obtain ⟨Q, hQ⟩ := (mem_lifts _).1 ((lifts_iff_coeff_lifts (f := algebraMap 𝒪 ℂ_[p]) _).2
    fun n ↦ ⟨⟨_, (mem_iff_norm_le_one _).2 (hle n)⟩, rfl⟩)
  refine ⟨Q, hQ, ?_⟩
  have hcoeff : ∀ k, ((Q.coeff k : 𝒪) : ℂ_[p]) = (C lam⁻¹ * K).coeff k := fun k ↦ by
    rw [← hQ, coeff_map]
    rfl
  have hres : ∀ k, residue 𝒪 (Q.coeff k) = 0 ↔ ‖K.coeff k‖ < ‖lam‖ := fun k ↦ by
    rw [residue_eq_zero_iff, hcoeff, hnorm, div_lt_one hq0]
  have hpi : p ^ i ≠ p ^ (i + 1) := (Nat.pow_lt_pow_right hp.out.one_lt (Nat.lt_succ_self i)).ne
  set w := residue 𝒪 (Q.coeff (p ^ (i + 1)))
  set w' := residue 𝒪 (Q.coeff (p ^ i))
  have hw : w ≠ 0 := by
    rw [Ne, hres, hq, (norm_coeff_kummerPoly_pow hζ hjN).2]
    exact lt_irrefl _
  have hw' : w' ≠ 0 := by
    rw [Ne, hres, hq, (norm_coeff_kummerPoly_pow hζ hjN).1]
    exact lt_irrefl _
  have hmap : Q.map (residue 𝒪) = C w * X ^ (p ^ (i + 1)) + C w' * X ^ (p ^ i) := by
    ext k
    rw [coeff_map, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split_ifs with h1 h2 h2
    · exact absurd (h1.symm.trans h2) hpi.symm
    · rw [add_zero, h1]
    · rw [zero_add, h2]
    rw [add_zero, hres, hq]
    exact (norm_coeff_kummerPoly_le hζ hjN k).2 h2 h1
  have heval : Q.eval 1 = 0 := by
    have hK : K.eval 1 = 0 := by
      simp only [K, kummerPoly, eval_sub, eval_pow, eval_add, eval_one, eval_mul, eval_C,
        eval_X, mul_one, add_sub_cancel, sub_eq_zero]
      exact (hζ.pow_eq_one_iff_dvd _).2 (pow_dvd_pow p hjN)
    have := congrArg (eval 1) hQ
    rw [eval_map, eval₂_at_one, eval_mul, hK, mul_zero] at this
    exact Subtype.ext this
  have hww : w' = -w := by
    have := congrArg (eval 1) hmap
    rw [eval_map, eval₂_at_one, heval, map_zero] at this
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one] at this
    linear_combination -this
  have := charP_residueField (p := p)
  refine ⟨w, hw, ?_⟩
  rw [hmap, hww, sub_pow_char_pow, ← pow_mul, ← pow_succ', C_neg]
  ring

/-! ### The Gauss norm as a product over the roots of unity -/

theorem gaussNorm_eq_of {P : ℂ_[p][X]} {q : ℝ} (hle : ∀ k, ‖P.coeff k‖ ≤ q)
    (hex : ∃ k, ‖P.coeff k‖ = q) : P.gaussNorm absv 1 = q := by
  obtain ⟨i, hi⟩ := P.exists_eq_gaussNorm absv 1
  obtain ⟨k, hk⟩ := hex
  have h1 := P.le_gaussNorm absv zero_le_one k
  simp only [one_pow, mul_one] at hi h1
  refine le_antisymm ?_ ?_
  · rw [hi]
    exact hle i
  · rw [← hk]
    exact h1

theorem gaussNorm_linear (x a : ℂ_[p]) : (C x * X + C a).gaussNorm absv 1 = max ‖x‖ ‖a‖ := by
  have hc : ∀ k, (C x * X + C a).coeff k = (if k = 1 then x else 0) + (if k = 0 then a else 0) :=
    fun k ↦ by rw [coeff_add, coeff_C_mul_X, coeff_C]
  refine gaussNorm_eq_of (fun k ↦ ?_) ?_
  · rw [hc]
    rcases k with _ | _ | k <;> simp
  · rcases le_total ‖x‖ ‖a‖ with h | h
    · exact ⟨0, by rw [hc, max_eq_right h]; simp⟩
    · exact ⟨1, by rw [hc, max_eq_left h]; simp⟩

theorem isNonarchimedean_absv : IsNonarchimedean (absv) :=
  fun a b ↦ IsUltrametricDist.norm_add_le_max a b

theorem gaussNorm_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ_[p][X]) :
    (∏ i ∈ s, f i).gaussNorm absv 1 = ∏ i ∈ s, (f i).gaussNorm absv 1 := by
  induction s using Finset.cons_induction with
  | empty =>
    rw [prod_empty, prod_empty, ← C_1, gaussNorm_C]
    exact (NormedField.toAbsoluteValue ℂ_[p]).map_one
  | cons a s ha ih =>
    rw [prod_cons, prod_cons, gaussNorm_mul isNonarchimedean_absv one_pos, ih]

theorem one_mem_nthRootsFinset (N : ℕ) : (1 : ℂ_[p]) ∈ nthRootsFinset (p ^ N) (1 : ℂ_[p]) :=
  (mem_nthRootsFinset (pow_pos hp.out.pos N) 1).2 (one_pow _)

/-- `‖(1 + x V)^{p^N} − 1‖ = ∏_{ξ ∈ μ_{p^N}} max(‖x‖, ‖ξ − 1‖)`: factor into linear factors, and
use that the Gauss norm is multiplicative. -/
theorem gaussNorm_kummerPoly_eq_prod (N : ℕ) (x : ℂ_[p]) :
    (kummerPoly p N x).gaussNorm absv 1 =
      ∏ ξ ∈ nthRootsFinset (p ^ N) (1 : ℂ_[p]), max ‖x‖ ‖ξ - 1‖ := by
  have hpos := pow_pos hp.out.pos N
  have h := congrArg (fun P ↦ P.comp (1 + C x * X))
    (X_pow_sub_one_eq_prod hpos (isPrimitiveRoot_zeta (p := p) N))
  simp only [sub_comp, pow_comp, X_comp, one_comp, Polynomial.prod_comp, C_comp] at h
  rw [kummerPoly, h, gaussNorm_prod]
  refine prod_congr rfl fun ξ _ ↦ ?_
  rw [show 1 + C x * X - C ξ = C x * X + C (1 - ξ) by rw [C_sub, C_1]; ring, gaussNorm_linear,
    norm_sub_rev]

/-! ### The closest-root lemma -/

/-- **The distance from `u` to `μ_{p^N}`**: `min_{ξ ∈ μ_{p^N}} ‖u − ξ‖`. -/
def rootDist (p : ℕ) [Fact p.Prime] (N : ℕ) (u : ℂ_[p]) : ℝ :=
  (nthRootsFinset (p ^ N) (1 : ℂ_[p])).inf' ⟨1, one_mem_nthRootsFinset N⟩ fun ξ ↦ ‖u - ξ‖

theorem rootDist_nonneg (N : ℕ) (u : ℂ_[p]) : 0 ≤ rootDist p N u :=
  (le_inf'_iff _ _).2 fun _ _ ↦ norm_nonneg _

/-- `‖u^{p^N} − 1‖ = ∏_{ξ ∈ μ_{p^N}} max(s, ‖ξ − 1‖)`, where `s` is the distance from `u` to
`μ_{p^N}`. Indeed, if `ξ_0` is a closest root, then `‖u − ξ‖ = max(s, ‖ξ − ξ_0‖)`. -/
theorem norm_pow_sub_one (N : ℕ) (u : ℂ_[p]) :
    ‖u ^ (p ^ N) - 1‖ =
      ∏ ξ ∈ nthRootsFinset (p ^ N) (1 : ℂ_[p]), max (rootDist p N u) ‖ξ - 1‖ := by
  have hpos := pow_pos hp.out.pos N
  set μ := nthRootsFinset (p ^ N) (1 : ℂ_[p])
  obtain ⟨ξ0, hξ0, hmin⟩ :=
    Finset.exists_mem_eq_inf' ⟨1, one_mem_nthRootsFinset (p := p) N⟩ fun ξ ↦ ‖u - ξ‖
  have hs : rootDist p N u = ‖u - ξ0‖ := hmin
  have hle : ∀ ξ ∈ μ, ‖u - ξ0‖ ≤ ‖u - ξ‖ := fun ξ hξ ↦ hs ▸ Finset.inf'_le _ hξ
  have hξ0n : ‖ξ0‖ = 1 := norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hpos 1).1 hξ0) hpos.ne'
  have hξ00 : ξ0 ≠ 0 := norm_ne_zero_iff.1 (by rw [hξ0n]; exact one_ne_zero)
  have h1 : u ^ (p ^ N) - 1 = ∏ ξ ∈ μ, (u - ξ) := by
    have := congrArg (eval u) (X_pow_sub_one_eq_prod hpos (isPrimitiveRoot_zeta (p := p) N))
    simpa [eval_prod] using this
  have h2 : ∀ ξ ∈ μ, ‖u - ξ‖ = max (rootDist p N u) ‖ξ * ξ0⁻¹ - 1‖ := by
    intro ξ hξ
    have e : ‖ξ * ξ0⁻¹ - 1‖ = ‖ξ - ξ0‖ := by
      rw [← mul_one ‖ξ * ξ0⁻¹ - 1‖, ← hξ0n, ← norm_mul, sub_mul, mul_assoc,
        inv_mul_cancel₀ hξ00, mul_one, one_mul]
    rw [e, hs]
    apply le_antisymm
    · calc ‖u - ξ‖ = ‖(u - ξ0) + (ξ0 - ξ)‖ := by ring_nf
        _ ≤ max ‖u - ξ0‖ ‖ξ0 - ξ‖ := IsUltrametricDist.norm_add_le_max _ _
        _ = max ‖u - ξ0‖ ‖ξ - ξ0‖ := by rw [norm_sub_rev ξ0]
    · refine max_le (hle ξ hξ) ?_
      calc ‖ξ - ξ0‖ = ‖(u - ξ0) + -(u - ξ)‖ := by ring_nf
        _ ≤ max ‖u - ξ0‖ ‖-(u - ξ)‖ := IsUltrametricDist.norm_add_le_max _ _
        _ ≤ ‖u - ξ‖ := by rw [norm_neg]; exact max_le (hle ξ hξ) le_rfl
  rw [h1, norm_prod, prod_congr rfl h2]
  have hmem : ∀ a b : ℂ_[p], a ∈ μ → b ^ (p ^ N) = 1 → a * b ∈ μ := fun a b ha hb ↦ by
    rw [mem_nthRootsFinset hpos] at ha ⊢
    rw [mul_pow, ha, hb, one_mul]
  have hξ0p : ξ0 ^ (p ^ N) = 1 := (mem_nthRootsFinset hpos 1).1 hξ0
  refine prod_nbij' (fun ξ ↦ ξ * ξ0⁻¹) (fun η ↦ η * ξ0) (fun ξ hξ ↦ hmem _ _ hξ ?_)
    (fun η hη ↦ hmem _ _ hη hξ0p) (fun ξ _ ↦ ?_) (fun η _ ↦ ?_) (fun ξ _ ↦ rfl)
  · rw [inv_pow, hξ0p, inv_one]
  · simp [hξ00]
  · simp [hξ00]

/-- The product `G(s) = ∏_{ξ ∈ μ_{p^N}} max(s, ‖ξ − 1‖)` is strictly increasing in `s ≥ 0`. -/
theorem prod_max_lt (N : ℕ) {s s' : ℝ} (hs : 0 ≤ s) (hss : s < s') :
    ∏ ξ ∈ nthRootsFinset (p ^ N) (1 : ℂ_[p]), max s ‖ξ - 1‖ <
      ∏ ξ ∈ nthRootsFinset (p ^ N) (1 : ℂ_[p]), max s' ‖ξ - 1‖ := by
  classical
  have h1 := one_mem_nthRootsFinset (p := p) N
  rw [← mul_prod_erase _ _ h1, ← mul_prod_erase _ _ h1, sub_self, norm_zero, max_eq_left hs,
    max_eq_left (hs.trans hss.le)]
  have hpos : 0 < ∏ ξ ∈ (nthRootsFinset (p ^ N) (1 : ℂ_[p])).erase 1, max s ‖ξ - 1‖ :=
    prod_pos fun ξ hξ ↦ lt_max_of_lt_right
      (norm_pos_iff.2 (sub_ne_zero.2 (ne_of_mem_erase hξ)))
  have hmono : ∏ ξ ∈ (nthRootsFinset (p ^ N) (1 : ℂ_[p])).erase 1, max s ‖ξ - 1‖ ≤
      ∏ ξ ∈ (nthRootsFinset (p ^ N) (1 : ℂ_[p])).erase 1, max s' ‖ξ - 1‖ :=
    Finset.prod_le_prod₀ (fun ξ _ ↦ le_max_of_le_left hs) fun ξ _ ↦ max_le_max hss.le le_rfl
  calc s * _ < s' * ∏ ξ ∈ (nthRootsFinset (p ^ N) (1 : ℂ_[p])).erase 1, max s ‖ξ - 1‖ :=
        mul_lt_mul_of_pos_right hss hpos
    _ ≤ _ := mul_le_mul_of_nonneg_left hmono (hs.trans hss.le)

theorem prod_max_injOn (N : ℕ) {s s' : ℝ} (hs : 0 ≤ s) (hs' : 0 ≤ s')
    (h : ∏ ξ ∈ nthRootsFinset (p ^ N) (1 : ℂ_[p]), max s ‖ξ - 1‖ =
      ∏ ξ ∈ nthRootsFinset (p ^ N) (1 : ℂ_[p]), max s' ‖ξ - 1‖) : s = s' := by
  rcases lt_trichotomy s s' with hlt | heq | hgt
  · exact absurd h (prod_max_lt N hs hlt).ne
  · exact heq
  · exact absurd h (prod_max_lt N hs' hgt).ne'

/-- **D3.2 (c), the closest-root lemma:** the distance from `u` to `μ_{p^N}` is `‖ε_j‖` exactly
when `‖u^{p^N} − 1‖ = q_j`. -/
theorem rootDist_eq_iff (N j : ℕ) (u : ℂ_[p]) :
    rootDist p N u = ‖eps p j‖ ↔ ‖u ^ (p ^ N) - 1‖ = level p N j := by
  rw [norm_pow_sub_one, level, gaussNorm_kummerPoly_eq_prod]
  exact ⟨fun h ↦ by rw [h], prod_max_injOn N (rootDist_nonneg N u) (norm_nonneg _)⟩

end SectionConjecture.MetroLevels
