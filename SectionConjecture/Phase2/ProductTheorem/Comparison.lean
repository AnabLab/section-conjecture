import Mathlib.Data.Finset.Finsupp
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import SectionConjecture.Phase2.ProductTheorem.TaylorIdeal

/-!
# Comparison of the weights of two transcendence bases

Step 4 of the proof of the product theorem used in §8 of *The Abelian Zilber–Pink Conjecture*
(24 September 2026, `08-cut.tex`, `eq:cut-product-threshold`).

Let `p` be a prime minimal over the ideal of a linear space `V` of polynomials of degrees at most
`w`, and suppose that all elements of `V` have weighted order at least `ε` along the zero locus of
`p`. Then for two sets `B` and `B'` of variables that are transcendence bases modulo `p`, the
products of the weights over `B` and over `B'` differ at most by a factor that depends only on
`ε` and the number of variables (`prod_weights_le`). For the proof one compares, for large `T`,
the upper bound of `exists_ideal_hilb_le` with the number of products of a monomial in the
variables of `B` and a monomial of weight less than `ε` in the local parameters for the variables
outside `B'`.
-/

open MvPolynomial

namespace SectionConjecture.Phase2.ProductTheorem

variable {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι]

/-- The constant of the comparison of two transcendence bases. -/
noncomputable def compareConst (N : ℕ) (ε : ℝ) : ℝ := 2 ^ (N * (N + 2)) * ((N : ℝ) / ε) ^ N

section Lower

variable (w : ι → ℕ) {p : Ideal (MvPolynomial ι k)} [p.IsPrime] {ε : ℝ}

omit [Fintype ι] [p.IsPrime] in
/-- Polynomials in variables that are algebraically independent modulo `p` vanish if they lie
in `p`. -/
theorem eq_zero_of_mem_of_algebraicIndependent {B : Finset ι}
    (hB : AlgebraicIndependent k fun i : B => Ideal.Quotient.mk p (X (i : ι)))
    {f : MvPolynomial ι k} (hf : ∀ a ∈ f.support, ∀ i ∉ B, a i = 0) (hfp : f ∈ p) : f = 0 := by
  have hs : f ∈ supported k (B : Set ι) := by
    refine mem_supported.mpr fun i hi => ?_
    obtain ⟨a, ha, hia⟩ := (mem_vars_iff_mem_support i).mp hi
    by_contra hiB
    exact Finsupp.mem_support_iff.mp hia (hf a ha i hiB)
  rw [supported_eq_range_rename] at hs
  obtain ⟨g, rfl⟩ := hs
  have h0 : aeval (fun i : B => Ideal.Quotient.mk p (X (i : ι))) g = 0 := by
    have : aeval (fun i : B => Ideal.Quotient.mk p (X (i : ι))) =
        (Ideal.Quotient.mkₐ k p).comp (rename ((↑) : B → ι)) := by
      ext i
      simp
    rw [this]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hfp
  have : g = 0 := hB (h0.trans (map_zero _).symm)
  subst this
  exact map_zero _

/-- A family of finite dimensional spaces that injects modulo `p` gives a lower bound for
its counting function after multiplication by monomials in local parameters. The parameter `m`
allows the family to lie in the degree box only for sufficiently large `M`. -/
theorem exists_finrank_mul_le_hilb [CharZero k] (hw : ∀ i, 0 < w i) {B' : Finset ι}
    (hB' : ∀ v, IsAlgebraic (Algebra.adjoin k ((fun i => Ideal.Quotient.mk p (X i)) '' B'))
      (Ideal.Quotient.mk p (X v)))
    (q : ι → ℕ) (hq : ∀ b ∈ (B'ᶜ.finsupp fun i ↦ Finset.range (q i)), weight w b < ε)
    (m : ℕ) (U : ℕ → Submodule k (MvPolynomial ι k))
    (hUfin : ∀ M, Module.Finite k (U M))
    (hU : ∀ M, m ≤ M → U M ≤ box k w M)
    (hU0 : ∀ M f, f ∈ U M → f ∈ p → f = 0) :
    ∃ M : ℕ, 0 < M ∧ ∀ J ≤ taylorIdeal w ε p,
      Module.finrank k (U M) * ∏ i ∈ B'ᶜ, q i ≤ hilb w J (2 * M) := by
  have hpar (v : ι) : ∃ h W, v ∉ B' → h ∈ p ∧ partialTaylor p (B' : Set ι) h = X v * W ∧
      constantCoeff W ≠ 0 := by
    by_cases hv : v ∈ B'
    · exact ⟨0, 0, fun h => (h hv).elim⟩
    · obtain ⟨h, hh, W, hW⟩ := exists_parameter p (B' : Set ι) (by simpa using hv) (hB' v)
      exact ⟨h, W, fun _ => ⟨hh, hW⟩⟩
  choose h W hhW using hpar
  let t : ℕ := ∑ i, (h i).totalDegree
  have he (i : ι) : h i ∈ box k w t := by
    refine (mem_restrictSupport_iff k).mpr fun a ha j => ?_
    calc a j ≤ a.sum fun _ n => n := by
          rw [Finsupp.sum_fintype _ _ fun _ => rfl]
          exact Finset.single_le_sum (f := fun i => a i) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ j)
      _ ≤ (h i).totalDegree := le_totalDegree ha
      _ ≤ t := Finset.single_le_sum (f := fun i => (h i).totalDegree) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
      _ ≤ t * w j := Nat.le_mul_of_pos_right _ (hw j)
  let M : ℕ := (∑ i, q i) * t + m + 1
  let E := (B'ᶜ.finsupp fun i ↦ Finset.range (q i))
  have : Module.Finite k (U M) := hUfin M
  have hprod (b : ι →₀ ℕ) (hb : b ∈ E) : ∏ i, h i ^ b i ∈ box k w M := by
    refine box_mono w ?_ (prod_mem_box w Finset.univ _ (fun i => b i * t)
      fun i _ => pow_mem_box w (he i) (b i))
    rw [← Finset.sum_mul]
    refine (Nat.mul_le_mul_right t (Finset.sum_le_sum fun i _ => ?_)).trans
      (show (∑ i, q i) * t ≤ M by omega)
    by_cases hi : i ∈ B'ᶜ
    · exact (Finset.mem_range.mp ((Finset.mem_finsupp_iff.mp hb).2 i hi)).le
    · rw [Finsupp.notMem_support_iff.mp (fun h ↦ hi ((Finset.mem_finsupp_iff.mp hb).1 h))]
      exact Nat.zero_le _
  refine ⟨M, Nat.succ_pos _, fun J hJ => ?_⟩
  let Λ₀ : (E → U M) →ₗ[k] MvPolynomial ι k :=
    ∑ b : E, (LinearMap.mulRight k (∏ i, h i ^ b.1 i)).comp ((U M).subtype.comp (LinearMap.proj b))
  have hΛ₀ (F : E → U M) : Λ₀ F = ∑ b : E, (F b : MvPolynomial ι k) * ∏ i, h i ^ b.1 i := by
    simp [Λ₀]
  let Λ : (E → U M) →ₗ[k] boxMod w J (2 * M) :=
    ((Ideal.Quotient.mkₐ k J).toLinearMap.comp Λ₀).codRestrict _ (by
      intro F
      refine ⟨Λ₀ F, ?_, rfl⟩
      rw [hΛ₀, two_mul]
      exact Submodule.sum_mem _ fun b _ => mul_mem_box w (hU M (by omega) (F b).2) (hprod b.1 b.2))
  have hinj : Function.Injective Λ := by
    refine (injective_iff_map_eq_zero Λ).mpr fun F hF => ?_
    have h0 : Λ₀ F ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val hF)
    rw [hΛ₀] at h0
    let F' : (ι →₀ ℕ) → MvPolynomial ι k := fun b => if hb : b ∈ E then F ⟨b, hb⟩ else 0
    have hF' (b : E) : F' b = F b := dite_eq_left b.2
    have h1 : ∑ b ∈ E, F' b * ∏ i, h i ^ b i ∈ taylorIdeal w ε p := by
      rw [← Finset.sum_coe_sort]
      simp_rw [hF']
      exact hJ h0
    have h2 := eq_zero_of_sum_mem w ε p (B' : Set ι) (h := h) (W := W)
      (fun v hv => (hhW v (by simpa using hv)).2) E
      (fun b hb => ⟨fun i hi ↦ Finsupp.notMem_support_iff.mp
        (fun h ↦ Finset.mem_compl.mp ((Finset.mem_finsupp_iff.mp hb).1 h) hi), hq b hb⟩) F'
      (fun b hb hbp => hU0 M _ (by rw [hF' ⟨b, hb⟩]; exact (F ⟨b, hb⟩).2) hbp) h1
    funext b
    apply Subtype.ext
    rw [← hF' b]
    exact h2 b b.2
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    Finset.card_finsupp, smul_eq_mul, mul_comm] at hle
  simp only [Finset.card_range] at hle
  exact hle

/-- The lower bound for the counting function of an ideal inside `taylorIdeal w ε p`. -/
theorem exists_le_hilb [CharZero k] (hw : ∀ i, 0 < w i) {B B' : Finset ι}
    (hB : AlgebraicIndependent k fun i : B => Ideal.Quotient.mk p (X (i : ι)))
    (hB' : ∀ v, IsAlgebraic (Algebra.adjoin k ((fun i => Ideal.Quotient.mk p (X i)) '' B'))
      (Ideal.Quotient.mk p (X v)))
    (q : ι → ℕ) (hq : ∀ b ∈ (B'ᶜ.finsupp fun i ↦ Finset.range (q i)), weight w b < ε) :
    ∃ M : ℕ, 0 < M ∧ ∀ J ≤ taylorIdeal w ε p,
      (∏ i ∈ B, (M * w i + 1)) * ∏ i ∈ B'ᶜ, q i ≤ hilb w J (2 * M) := by
  let U (M : ℕ) : Submodule k (MvPolynomial ι k) :=
    restrictSupport k ((B.finsupp fun i ↦ Finset.range (M * w i + 1)) : Set (ι →₀ ℕ))
  have hUfin (M : ℕ) : Module.Finite k (U M) :=
    Module.Finite.of_basis (basisRestrictSupport k
      ((B.finsupp fun i ↦ Finset.range (M * w i + 1)) : Set (ι →₀ ℕ)))
  obtain ⟨M, hM, hle⟩ := exists_finrank_mul_le_hilb w hw hB' q hq 0 U hUfin
    (fun M _ f hf => by
      refine (mem_restrictSupport_iff k).mpr fun a ha i => ?_
      have := Finset.mem_finsupp_iff.mp ((mem_restrictSupport_iff k).mp hf ha)
      by_cases hi : i ∈ B
      · exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (this.2 i hi))
      · rw [Finsupp.notMem_support_iff.mp (fun h ↦ hi (this.1 h))]
        exact Nat.zero_le _)
    (fun M f hf hfp => eq_zero_of_mem_of_algebraicIndependent hB (fun a ha i hi =>
      Finsupp.notMem_support_iff.mp
        (fun h ↦ hi ((Finset.mem_finsupp_iff.mp ((mem_restrictSupport_iff k).mp hf ha)).1 h))) hfp)
  have hUcard : Module.finrank k (U M) = ∏ i ∈ B, (M * w i + 1) := by
    rw [Module.finrank_eq_card_basis (basisRestrictSupport k
      ((B.finsupp fun i ↦ Finset.range (M * w i + 1)) : Set (ι →₀ ℕ)))]
    simp
  exact ⟨M, hM, hUcard ▸ hle⟩

end Lower

/-- The common numerical comparison: a lower Hilbert bound with an extra factor `e` bounds
`e` times the product of the weights of `B` by the product of the weights of `B'`. -/
theorem mul_prod_weights_le_of_hilb [CharZero k] [Nonempty ι] (w : ι → ℕ)
    (hw : ∀ i, 0 < w i) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (p : Ideal (MvPolynomial ι k)) [p.IsPrime]
    (V : Submodule k (MvPolynomial ι k)) (hV : V ≤ box k w 1)
    (hVp : (V : Set (MvPolynomial ι k)) ⊆ taylorIdeal w ε p)
    (hp : (Ideal.span (V : Set (MvPolynomial ι k))).IsMinimalPrime p) {B B' : Finset ι}
    (hcard : B'.card = B.card) (hh : p.height + B.card = Fintype.card ι) (e : ℕ)
    (hlow : ∀ (q : ι → ℕ),
      (∀ b ∈ (B'ᶜ.finsupp fun i ↦ Finset.range (q i)), weight w b < ε) →
      ∃ M : ℕ, 0 < M ∧ ∀ J ≤ taylorIdeal w ε p,
        (e * ∏ i ∈ B, (M * w i + 1)) * ∏ i ∈ B'ᶜ, q i ≤ hilb w J (2 * M)) :
    ((e * ∏ i ∈ B, w i : ℕ) : ℝ) ≤
      compareConst (Fintype.card ι) ε * (∏ i ∈ B', w i : ℕ) := by
  set N := Fintype.card ι with hN
  have hNpos : 0 < N := Fintype.card_pos
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  have hBN : B.card ≤ N := Finset.card_le_univ B
  have hc : p.height = (N - B.card : ℕ) := by
    have h1 : p.height ≠ ⊤ := fun h => by
      rw [h, top_add] at hh
      exact ENat.natCast_ne_top N hh.symm
    obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.mp h1
    rw [← hc] at hh ⊢
    norm_cast at hh ⊢
    omega
  set c := N - B.card with hcdef
  let q : ι → ℕ := fun i => ⌈ε * w i / N⌉₊
  have hq (b : ι →₀ ℕ) (hb : b ∈ (B'ᶜ.finsupp fun i ↦ Finset.range (q i))) : weight w b < ε := by
    have hi (i : ι) : (b i : ℝ) / w i < ε / N := by
      have hwi : (0 : ℝ) < w i := Nat.cast_pos.mpr (hw i)
      by_cases hiB : i ∈ B'ᶜ
      · have := Nat.lt_ceil.mp (Finset.mem_range.mp ((Finset.mem_finsupp_iff.mp hb).2 i hiB))
        rw [div_lt_iff₀ hwi]
        calc (b i : ℝ) < ε * w i / N := this
          _ = ε / N * w i := by ring
      · rw [Finsupp.notMem_support_iff.mp (fun h ↦ hiB ((Finset.mem_finsupp_iff.mp hb).1 h))]
        simpa using div_pos hε hNr
    calc weight w b < ∑ _i : ι, ε / N :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hi i
      _ = ε := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN]
          field_simp
  have : Infinite k := Infinite.of_injective _ (Nat.cast_injective (R := k))
  obtain ⟨J, hJ, hup⟩ := exists_ideal_hilb_le w V hV p hp hc
  obtain ⟨M, hM, hlow⟩ := hlow q hq
  have hJ' := hJ _ hVp fun s f hs hsf => mem_taylorIdeal_of_mul_mem w ε p hs hsf
  have h1 := (Nat.mul_le_mul_left ((2 * M) ^ c) (hlow J hJ')).trans (hup (2 * M))
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hBc : B'ᶜ.card = c := by rw [Finset.card_compl, hcard]
  -- the upper bound
  have h2 : ((∏ i, (2 ^ c * (2 * M) * w i + 1) : ℕ) : ℝ) ≤
      (2 ^ (N + 2) * (M : ℝ)) ^ N * ∏ i, (w i : ℝ) := by
    rw [hN, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib, Nat.cast_prod]
    refine Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => ?_
    have h3 : 1 ≤ 2 ^ c * (2 * M) * w i :=
      Nat.mul_pos (Nat.mul_pos (by positivity) (by omega)) (hw i)
    have h4 : 2 ^ c ≤ 2 ^ N := Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
    have h5 : 2 ^ c * (2 * M) * w i + 1 ≤ 2 ^ (N + 2) * M * w i := by
      calc 2 ^ c * (2 * M) * w i + 1 ≤ 2 * (2 ^ c * (2 * M) * w i) := by omega
        _ ≤ 2 * (2 ^ N * (2 * M) * w i) := by gcongr
        _ = _ := by ring
    rw [Finset.card_univ, ← hN]
    exact_mod_cast h5
  -- the lower bound
  have h3 : (e : ℝ) * ((M : ℝ) ^ B.card * ∏ i ∈ B, (w i : ℝ)) *
      ((ε / N) ^ c * ∏ i ∈ B'ᶜ, (w i : ℝ)) ≤
      (((e * ∏ i ∈ B, (M * w i + 1)) * ∏ i ∈ B'ᶜ, q i : ℕ) : ℝ) := by
    rw [← hBc, ← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib, Nat.cast_mul, Nat.cast_mul, Nat.cast_prod, Nat.cast_prod]
    refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) ?_ (by positivity)
      (by positivity)
    · refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
      push_cast
      linarith
    · refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
      calc ε / N * w i = ε * w i / N := by ring
        _ ≤ _ := Nat.le_ceil _
  have h4 : (M : ℝ) ^ c * ((e : ℝ) * ((M : ℝ) ^ B.card * ∏ i ∈ B, (w i : ℝ)) *
      ((ε / N) ^ c * ∏ i ∈ B'ᶜ, (w i : ℝ))) ≤
      (2 ^ (N + 2) * (M : ℝ)) ^ N * ∏ i, (w i : ℝ) := by
    refine le_trans ?_ ((Nat.cast_le (α := ℝ)).mpr h1 |>.trans h2)
    rw [Nat.cast_mul]
    refine mul_le_mul ?_ h3 (by positivity) (by positivity)
    push_cast
    exact pow_le_pow_left₀ hMr.le (by linarith) c
  have hcN : c + B.card = N := Nat.sub_add_cancel hBN
  have hsplit : ∏ i, (w i : ℝ) = (∏ i ∈ B', (w i : ℝ)) * ∏ i ∈ B'ᶜ, (w i : ℝ) :=
    (Finset.prod_mul_prod_compl B' _).symm
  have hPc : 0 < ∏ i ∈ B'ᶜ, (w i : ℝ) :=
    Finset.prod_pos fun i _ => Nat.cast_pos.mpr (hw i)
  have hP' : 0 < ∏ i ∈ B', (w i : ℝ) :=
    Finset.prod_pos fun i _ => Nat.cast_pos.mpr (hw i)
  have hMN : (M : ℝ) ^ N = M ^ c * M ^ B.card := by rw [← pow_add, hcN]
  have h5 : (e : ℝ) * (∏ i ∈ B, (w i : ℝ)) * (ε / N) ^ c ≤
      2 ^ (N * (N + 2)) * ∏ i ∈ B', (w i : ℝ) := by
    have hpos : 0 < (M : ℝ) ^ N * ∏ i ∈ B'ᶜ, (w i : ℝ) := by positivity
    refine le_of_mul_le_mul_right ?_ hpos
    rw [hsplit] at h4
    calc _ = (M : ℝ) ^ c * ((e : ℝ) * ((M : ℝ) ^ B.card * ∏ i ∈ B, (w i : ℝ)) *
          ((ε / N) ^ c * ∏ i ∈ B'ᶜ, (w i : ℝ))) := by rw [hMN]; ring
      _ ≤ _ := h4
      _ = _ := by rw [mul_pow, ← pow_mul, mul_comm (N + 2) N]; ring
  have hεN : 0 < ε / N := div_pos hε hNr
  have h6 : 1 ≤ (N : ℝ) / ε := by
    rw [one_le_div hε]
    exact hε₁.trans (by exact_mod_cast hNpos)
  rw [compareConst, Nat.cast_mul, Nat.cast_prod, Nat.cast_prod]
  calc (e : ℝ) * ∏ i ∈ B, (w i : ℝ) =
        (e * ∏ i ∈ B, (w i : ℝ)) * (ε / N) ^ c * (N / ε) ^ c := by
        rw [mul_assoc, ← mul_pow, div_mul_div_cancel₀ hNr.ne', div_self hε.ne', one_pow, mul_one]
    _ ≤ 2 ^ (N * (N + 2)) * (∏ i ∈ B', (w i : ℝ)) * (N / ε) ^ c := by gcongr
    _ ≤ 2 ^ (N * (N + 2)) * (∏ i ∈ B', (w i : ℝ)) * (N / ε) ^ N := by
        gcongr
        exact Nat.sub_le _ _
    _ = _ := by ring

/-- **Comparison of two transcendence bases.** Let `p` be a prime minimal over the ideal of a
linear space `V` of polynomials of degrees at most `w`, such that all elements of `V` have
weighted order at least `ε` along the zero locus of `p`. The products of the weights over two
sets of variables that are transcendence bases modulo `p` are comparable, with a constant that
depends only on `ε` and the number of variables. -/
theorem prod_weights_le [CharZero k] [Nonempty ι] (w : ι → ℕ) (hw : ∀ i, 0 < w i) {ε : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (p : Ideal (MvPolynomial ι k)) [p.IsPrime]
    (V : Submodule k (MvPolynomial ι k)) (hV : V ≤ box k w 1)
    (hVp : (V : Set (MvPolynomial ι k)) ⊆ taylorIdeal w ε p)
    (hp : (Ideal.span (V : Set (MvPolynomial ι k))).IsMinimalPrime p) {B B' : Finset ι}
    (hB : AlgebraicIndependent k fun i : B => Ideal.Quotient.mk p (X (i : ι)))
    (hB' : ∀ v, IsAlgebraic (Algebra.adjoin k ((fun i => Ideal.Quotient.mk p (X i)) '' B'))
      (Ideal.Quotient.mk p (X v)))
    (hcard : B'.card = B.card) (hh : p.height + B.card = Fintype.card ι) :
    ((∏ i ∈ B, w i : ℕ) : ℝ) ≤ compareConst (Fintype.card ι) ε * (∏ i ∈ B', w i : ℕ) := by
  simpa only [one_mul] using mul_prod_weights_le_of_hilb w hw hε hε₁ p V hV hVp hp
    hcard hh 1 (fun q hq => by simpa only [one_mul] using exists_le_hilb w hw hB hB' q hq)

end SectionConjecture.Phase2.ProductTheorem
