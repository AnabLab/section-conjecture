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

/-- The exponents supported in `S` with `a i < n i` for `i ∈ S`. -/
noncomputable def expBox (S : Finset ι) (n : ι → ℕ) : Finset (ι →₀ ℕ) :=
  (Fintype.piFinset fun i => if i ∈ S then Finset.range (n i) else {0}).map
    Finsupp.equivFunOnFinite.symm.toEmbedding

/-- Membership in `expBox`. -/
theorem mem_expBox {S : Finset ι} {n : ι → ℕ} {a : ι →₀ ℕ} :
    a ∈ expBox S n ↔ (∀ i ∈ S, a i < n i) ∧ ∀ i ∉ S, a i = 0 := by
  rw [expBox, Finset.mem_map_equiv, Fintype.mem_piFinset, ← forall_and]
  refine forall_congr' fun i => ?_
  by_cases hi : i ∈ S <;> simp [hi]

/-- The box of exponents has `∏ i ∈ S, n i` elements. -/
theorem card_expBox (S : Finset ι) (n : ι → ℕ) : (expBox S n).card = ∏ i ∈ S, n i := by
  rw [expBox, Finset.card_map, Fintype.card_piFinset]
  have (i : ι) : (if i ∈ S then Finset.range (n i) else {0}).card = if i ∈ S then n i else 1 := by
    split_ifs <;> simp
  simp_rw [this]
  rw [Finset.prod_ite_mem, Finset.univ_inter]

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

/-- The lower bound for the counting function of an ideal inside `taylorIdeal w ε p`. -/
theorem exists_le_hilb [CharZero k] (hw : ∀ i, 0 < w i) {B B' : Finset ι}
    (hB : AlgebraicIndependent k fun i : B => Ideal.Quotient.mk p (X (i : ι)))
    (hB' : ∀ v, IsAlgebraic (Algebra.adjoin k ((fun i => Ideal.Quotient.mk p (X i)) '' B'))
      (Ideal.Quotient.mk p (X v)))
    (q : ι → ℕ) (hq : ∀ b ∈ expBox B'ᶜ q, weight w b < ε) :
    ∃ M : ℕ, 0 < M ∧ ∀ J ≤ taylorIdeal w ε p,
      (∏ i ∈ B, (M * w i + 1)) * ∏ i ∈ B'ᶜ, q i ≤ hilb w J (2 * M) := by
  have hpar (v : ι) : ∃ h W, v ∉ B' → h ∈ p ∧ partialTaylor p (B' : Set ι) h = X v * W ∧
      constantCoeff W ≠ 0 := by
    by_cases hv : v ∈ B'
    · exact ⟨0, 0, fun h => (h hv).elim⟩
    · obtain ⟨h, hh, W, hW⟩ := exists_parameter p (B' : Set ι) (by simpa using hv) (hB' v)
      exact ⟨h, W, fun _ => ⟨hh, hW⟩⟩
  choose h W hhW using hpar
  let e : ℕ := ∑ i, (h i).totalDegree
  have he (i : ι) : h i ∈ box k w e := by
    refine (mem_restrictSupport_iff k).mpr fun a ha j => ?_
    calc a j ≤ a.sum fun _ n => n := by
          rw [Finsupp.sum_fintype _ _ fun _ => rfl]
          exact Finset.single_le_sum (f := fun i => a i) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ j)
      _ ≤ (h i).totalDegree := le_totalDegree ha
      _ ≤ e := Finset.single_le_sum (f := fun i => (h i).totalDegree) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
      _ ≤ e * w j := Nat.le_mul_of_pos_right _ (hw j)
  let M : ℕ := (∑ i, q i) * e + 1
  let U : Submodule k (MvPolynomial ι k) :=
    restrictSupport k (expBox B fun i => M * w i + 1 : Set (ι →₀ ℕ))
  let E := expBox B'ᶜ q
  have hU {f : MvPolynomial ι k} (hf : f ∈ U) : f ∈ box k w M := by
    refine (mem_restrictSupport_iff k).mpr fun a ha i => ?_
    have := mem_expBox.mp ((mem_restrictSupport_iff k).mp hf ha)
    by_cases hi : i ∈ B
    · exact Nat.lt_succ_iff.mp (this.1 i hi)
    · rw [this.2 i hi]
      exact Nat.zero_le _
  have hUfin : Module.Finite k U :=
    Module.Finite.of_basis (basisRestrictSupport k
      (expBox B fun i => M * w i + 1 : Set (ι →₀ ℕ)))
  have hprod (b : ι →₀ ℕ) (hb : b ∈ E) : ∏ i, h i ^ b i ∈ box k w M := by
    refine box_mono w ?_ (prod_mem_box w Finset.univ _ (fun i => b i * e)
      fun i _ => pow_mem_box w (he i) (b i))
    rw [← Finset.sum_mul]
    refine (Nat.mul_le_mul_right e (Finset.sum_le_sum fun i _ => ?_)).trans (Nat.le_succ _)
    by_cases hi : i ∈ B'ᶜ
    · exact ((mem_expBox.mp hb).1 i hi).le
    · rw [(mem_expBox.mp hb).2 i hi]
      exact Nat.zero_le _
  refine ⟨M, Nat.succ_pos _, fun J hJ => ?_⟩
  let Λ₀ : (E → U) →ₗ[k] MvPolynomial ι k :=
    ∑ b : E, (LinearMap.mulRight k (∏ i, h i ^ b.1 i)).comp (U.subtype.comp (LinearMap.proj b))
  have hΛ₀ (F : E → U) : Λ₀ F = ∑ b : E, (F b : MvPolynomial ι k) * ∏ i, h i ^ b.1 i := by
    simp [Λ₀]
  let Λ : (E → U) →ₗ[k] boxMod w J (2 * M) :=
    ((Ideal.Quotient.mkₐ k J).toLinearMap.comp Λ₀).codRestrict _ (by
      intro F
      refine ⟨Λ₀ F, ?_, rfl⟩
      rw [hΛ₀, two_mul]
      exact Submodule.sum_mem _ fun b _ => mul_mem_box w (hU (F b).2) (hprod b.1 b.2))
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
      (fun b hb => ⟨fun i hi => (mem_expBox.mp hb).2 i (by simpa using hi), hq b hb⟩) F'
      (fun b hb hbp => by
        refine eq_zero_of_mem_of_algebraicIndependent hB (fun a ha i hi => ?_) hbp
        have hFb : F' b ∈ U := by
          rw [hF' ⟨b, hb⟩]
          exact (F ⟨b, hb⟩).2
        exact (mem_expBox.mp ((mem_restrictSupport_iff k).mp hFb ha)).2 i hi) h1
    funext b
    apply Subtype.ext
    rw [← hF' b]
    exact h2 b b.2
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  have hUcard : Module.finrank k U = ∏ i ∈ B, (M * w i + 1) := by
    rw [Module.finrank_eq_card_basis (basisRestrictSupport k
      (expBox B fun i => M * w i + 1 : Set (ι →₀ ℕ)))]
    simp [card_expBox]
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    card_expBox, hUcard, smul_eq_mul, mul_comm] at hle
  exact hle

end Lower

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
  have hq (b : ι →₀ ℕ) (hb : b ∈ expBox B'ᶜ q) : weight w b < ε := by
    have hi (i : ι) : (b i : ℝ) / w i < ε / N := by
      have hwi : (0 : ℝ) < w i := Nat.cast_pos.mpr (hw i)
      by_cases hiB : i ∈ B'ᶜ
      · have := Nat.lt_ceil.mp ((mem_expBox.mp hb).1 i hiB)
        rw [div_lt_iff₀ hwi]
        calc (b i : ℝ) < ε * w i / N := this
          _ = ε / N * w i := by ring
      · rw [(mem_expBox.mp hb).2 i hiB]
        simpa using div_pos hε hNr
    calc weight w b < ∑ _i : ι, ε / N :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hi i
      _ = ε := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN]
          field_simp
  have : Infinite k := Infinite.of_injective _ (Nat.cast_injective (R := k))
  obtain ⟨J, hJ, hup⟩ := exists_ideal_hilb_le w V hV p hp hc
  obtain ⟨M, hM, hlow⟩ := exists_le_hilb w (ε := ε) hw hB hB' q hq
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
  have h3 : (M : ℝ) ^ B.card * (∏ i ∈ B, (w i : ℝ)) *
      ((ε / N) ^ c * ∏ i ∈ B'ᶜ, (w i : ℝ)) ≤
      (((∏ i ∈ B, (M * w i + 1)) * ∏ i ∈ B'ᶜ, q i : ℕ) : ℝ) := by
    rw [← hBc, ← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib, Nat.cast_mul, Nat.cast_prod, Nat.cast_prod]
    refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
    · refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
      push_cast
      linarith
    · refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
      calc ε / N * w i = ε * w i / N := by ring
        _ ≤ _ := Nat.le_ceil _
  have h4 : (M : ℝ) ^ c * ((M : ℝ) ^ B.card * (∏ i ∈ B, (w i : ℝ)) *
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
  have h5 : (∏ i ∈ B, (w i : ℝ)) * (ε / N) ^ c ≤
      2 ^ (N * (N + 2)) * ∏ i ∈ B', (w i : ℝ) := by
    have hpos : 0 < (M : ℝ) ^ N * ∏ i ∈ B'ᶜ, (w i : ℝ) := by positivity
    refine le_of_mul_le_mul_right ?_ hpos
    rw [hsplit] at h4
    calc _ = (M : ℝ) ^ c * ((M : ℝ) ^ B.card * (∏ i ∈ B, (w i : ℝ)) *
          ((ε / N) ^ c * ∏ i ∈ B'ᶜ, (w i : ℝ))) := by rw [hMN]; ring
      _ ≤ _ := h4
      _ = _ := by rw [mul_pow, ← pow_mul, mul_comm (N + 2) N]; ring
  have hεN : 0 < ε / N := div_pos hε hNr
  have h6 : 1 ≤ (N : ℝ) / ε := by
    rw [one_le_div hε]
    exact hε₁.trans (by exact_mod_cast hNpos)
  rw [compareConst, Nat.cast_prod, Nat.cast_prod]
  calc ∏ i ∈ B, (w i : ℝ) = (∏ i ∈ B, (w i : ℝ)) * (ε / N) ^ c * (N / ε) ^ c := by
        rw [mul_assoc, ← mul_pow, div_mul_div_cancel₀ hNr.ne', div_self hε.ne', one_pow, mul_one]
    _ ≤ 2 ^ (N * (N + 2)) * (∏ i ∈ B', (w i : ℝ)) * (N / ε) ^ c := by gcongr
    _ ≤ 2 ^ (N * (N + 2)) * (∏ i ∈ B', (w i : ℝ)) * (N / ε) ^ N := by
        gcongr
        exact Nat.sub_le _ _
    _ = _ := by ring

end SectionConjecture.Phase2.ProductTheorem
