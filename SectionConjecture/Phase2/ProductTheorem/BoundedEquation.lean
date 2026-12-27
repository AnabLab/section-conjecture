import SectionConjecture.Phase2.ProductTheorem.Main

/-!
# An equation of bounded degree on a common component

The equation on a proper component in §8 of *The Abelian Zilber–Pink Conjecture* (24 September
2026, `08-cut.tex`, `lemma:conjugate-product-degree` and `prop:product-cut`, lines 307–320), over
the field of definition of the polynomial.

Let `P` have coefficients in a field `F`, and let `p` be a common component of two index loci of
`P` over an algebraic closure of `F`. Its contraction `p₀` to the polynomials over `F` is the ideal
of the union of the conjugates of the component, and the counting estimates of `Comparison` apply
to `p₀` over `F`. Take a prime polynomial `Q ∈ p₀` whose variables form a circuit of the matroid of
`p₀`. If `Q` has degree `e` in `X u`, there is a transcendence basis `B` among the variables such
that the powers `X u ^ j` with `j < e` are linearly independent over the polynomials in `B`
modulo `p₀`. They multiply the lower bound for the counting function by `e`, whereas the upper bound
does not change. All weights cancel, and `e` is at most `compareConst` (`degreeOf_le`). This bounds
the number of conjugates and the degree at the same time, so no field extension is needed.
-/

open MvPolynomial

namespace SectionConjecture.Phase2.ProductTheorem

section Relation

variable {F ι : Type} [Field F] [Finite ι] (p : Ideal (MvPolynomial ι F)) [p.IsPrime]

omit [Finite ι] in
/-- Algebraic independence of variables gives independence in the matroid. -/
theorem indep_of_algebraicIndependent {B : Set ι}
    (hB : AlgebraicIndependent F fun i : B => var p i) : (varMatroid p).Indep B := by
  refine Matroid.comap_indep_iff.mpr ⟨?_, fun i hi j hj hij =>
    congrArg Subtype.val (hB.injective (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) hij)⟩
  rw [AlgebraicIndependent.matroid_indep_iff]
  have h := hB.coe_range
  have hr : Set.range (fun i : B => var p i) = var p '' B := by rw [Set.image_eq_range]
  rw [hr] at h
  exact h

omit [Finite ι] in
/-- A dependent set of variables carries a prime polynomial in `p`. -/
theorem exists_prime_mem_of_not_indep {C : Set ι} (hC : ¬ (varMatroid p).Indep C) :
    ∃ Q ∈ p, Prime Q ∧ Q ∈ supported F C := by
  let φ : MvPolynomial C F →ₐ[F] MvPolynomial ι F := rename ((↑) : C → ι)
  have hne : p.comap φ ≠ ⊥ := by
    intro h
    refine hC (indep_of_algebraicIndependent p ?_)
    refine (injective_iff_map_eq_zero _).mpr fun f hf => ?_
    have hc : aeval (fun i : C => var p i) = (Ideal.Quotient.mkₐ F p).comp φ := by
      ext i
      simp [φ, var]
    rw [hc] at hf
    have : f ∈ p.comap φ := (Ideal.Quotient.eq_zero_iff_mem (I := p)).mp hf
    rwa [h] at this
  have : (p.comap φ).IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨Q, hQ, hQp⟩ := this.exists_mem_prime_of_ne_bot hne
  refine ⟨φ Q, hQ, (prime_rename_iff C).mpr hQp, ?_⟩
  rw [supported_eq_range_rename]
  exact ⟨Q, rfl⟩

/-- In one more variable than a set `B` of variables that is independent modulo `p`, a prime
polynomial in `p` divides each polynomial in `p`: the contraction of `p` has height one. -/
theorem dvd_of_mem_of_algebraicIndependent {B : Finset ι} {u : ι}
    (hB : AlgebraicIndependent F fun i : B => var p i) {Q f : MvPolynomial ι F} (hQ : Prime Q)
    (hQp : Q ∈ p) (hQs : Q ∈ supported F (insert u (B : Set ι))) (hfp : f ∈ p)
    (hfs : f ∈ supported F (insert u (B : Set ι))) : Q ∣ f := by
  classical
  let S : Set ι := insert u (B : Set ι)
  let φ : MvPolynomial S F →ₐ[F] MvPolynomial ι F := rename ((↑) : S → ι)
  rw [supported_eq_range_rename] at hQs hfs
  obtain ⟨Q, rfl⟩ := hQs
  obtain ⟨f, rfl⟩ := hfs
  have hQ' : Prime Q := (prime_rename_iff S).mp hQ
  let p₁ := p.comap φ
  have : p₁.IsPrime := Ideal.comap_isPrime _ _
  have hfin : Fintype S := Fintype.ofFinite S
  have hht : p₁.height ≤ 1 := by
    have h1 := OAI.RingTheory.Dimension.height_add_enatTrdeg_quotient_le F p₁
    have hind : AlgebraicIndependent F
        fun i : B => (Ideal.Quotient.mk p₁ (X ⟨i, Set.mem_insert_of_mem u i.2⟩)) := by
      refine AlgebraicIndependent.of_comp (Ideal.quotientMapₐ p φ le_rfl) ?_
      convert hB using 1
      funext i
      simp [φ, var]
    have h2 := OAI.RingTheory.Dimension.card_le_enatTrdeg hind
    have h3 : ENat.card S ≤ 1 + B.card := by
      rw [ENat.card_coe_set_eq, add_comm]
      simpa using Set.encard_insert_le (B : Set ι) u
    have h4 : ENat.card B = B.card := by simp
    rw [OAI.RingTheory.Dimension.enatTrdeg_mvPolynomial] at h1
    rw [h4] at h2
    exact (ENat.add_le_add_iff_right (ENat.natCast_ne_top B.card)).mp
      (((add_le_add_right h2 _).trans h1).trans h3)
  have hQle : Ideal.span {Q} ≤ p₁ := (Ideal.span_singleton_le_iff_mem _).mpr hQp
  have hprime : (Ideal.span {Q}).IsPrime := (Ideal.span_singleton_prime hQ'.ne_zero).mpr hQ'
  have heq : Ideal.span {Q} = p₁ := by
    by_contra hne
    have h1 := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne hQle hne)
    have h2 : (⊥ : Ideal (MvPolynomial S F)) < Ideal.span {Q} :=
      bot_lt_iff_ne_bot.mpr (by simpa using hQ'.ne_zero)
    have h3 := Ideal.height_add_one_le_of_lt_of_isPrime h2
    have h4 := ((add_le_add_left (le_add_self.trans h3) 1).trans h1).trans hht
    norm_num at h4
  have hf : f ∈ Ideal.span {Q} := heq ▸ hfp
  exact map_dvd φ (Ideal.mem_span_singleton.mp hf)

end Relation

section Lower

variable {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι]
variable (w : ι → ℕ) {p : Ideal (MvPolynomial ι k)} [p.IsPrime] {ε : ℝ}

/-- The lower bound `exists_le_hilb` with the powers of one more variable `X u` of degree less than
`e`, if they are linearly independent modulo `p` over the polynomials in `B`. -/
theorem exists_mul_le_hilb [CharZero k] (hw : ∀ i, 0 < w i) {B : Finset ι} {u : ι} (hu : u ∉ B)
    {e : ℕ} (he : ∀ f ∈ p, f ∈ supported k (insert u (B : Set ι)) →
      (∀ a ∈ f.support, a u < e) → f = 0)
    (hB : ∀ v, IsAlgebraic (Algebra.adjoin k ((fun i => Ideal.Quotient.mk p (X i)) '' B))
      (Ideal.Quotient.mk p (X v)))
    (q : ι → ℕ) (hq : ∀ b ∈ (Bᶜ.finsupp fun i ↦ Finset.range (q i)), weight w b < ε) :
    ∃ M : ℕ, 0 < M ∧ ∀ J ≤ taylorIdeal w ε p,
      (e * ∏ i ∈ B, (M * w i + 1)) * ∏ i ∈ Bᶜ, q i ≤ hilb w J (2 * M) := by
  have hpar (v : ι) : ∃ h W, v ∉ B → h ∈ p ∧ partialTaylor p (B : Set ι) h = X v * W ∧
      constantCoeff W ≠ 0 := by
    by_cases hv : v ∈ B
    · exact ⟨0, 0, fun h => (h hv).elim⟩
    · obtain ⟨h, hh, W, hW⟩ := exists_parameter p (B : Set ι) (by simpa using hv) (hB v)
      exact ⟨h, W, fun _ => ⟨hh, hW⟩⟩
  choose h W hhW using hpar
  let t : ℕ := ∑ i, (h i).totalDegree
  have ht (i : ι) : h i ∈ box k w t := by
    refine (mem_restrictSupport_iff k).mpr fun a ha j => ?_
    calc a j ≤ a.sum fun _ n => n := by
          rw [Finsupp.sum_fintype _ _ fun _ => rfl]
          exact Finset.single_le_sum (f := fun i => a i) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ j)
      _ ≤ (h i).totalDegree := le_totalDegree ha
      _ ≤ t := Finset.single_le_sum (f := fun i => (h i).totalDegree) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
      _ ≤ t * w j := Nat.le_mul_of_pos_right _ (hw j)
  let M : ℕ := (∑ i, q i) * t + e + 1
  -- the exponents in the variables `B` and `u`
  let A : Finset (ι →₀ ℕ) := (insert u B).finsupp
    fun i ↦ Finset.range (if i = u then e else M * w i + 1)
  let U : Submodule k (MvPolynomial ι k) := restrictSupport k (A : Set (ι →₀ ℕ))
  let E := (Bᶜ.finsupp fun i ↦ Finset.range (q i))
  have hA {a : ι →₀ ℕ} (ha : a ∈ A) (i : ι) :
      (i ∉ insert u B → a i = 0) ∧ (i ∈ insert u B → a i < if i = u then e else M * w i + 1) := by
    have := Finset.mem_finsupp_iff.mp ha
    exact ⟨fun hi => Finsupp.notMem_support_iff.mp fun h => hi (this.1 h),
      fun hi => Finset.mem_range.mp (this.2 i hi)⟩
  have hU {f : MvPolynomial ι k} (hf : f ∈ U) : f ∈ box k w M := by
    refine (mem_restrictSupport_iff k).mpr fun a ha i => ?_
    have := hA ((mem_restrictSupport_iff k).mp hf ha) i
    by_cases hi : i ∈ insert u B
    · have h1 := this.2 hi
      split_ifs at h1
      · have h2 : M ≤ M * w i := Nat.le_mul_of_pos_right _ (hw i)
        have h3 : e ≤ M := by omega
        omega
      · omega
    · rw [this.1 hi]
      exact Nat.zero_le _
  have hU0 {f : MvPolynomial ι k} (hf : f ∈ U) (hfp : f ∈ p) : f = 0 := by
    refine he f hfp (mem_supported.mpr fun i hi => ?_) fun a ha => ?_
    · obtain ⟨a, ha, hia⟩ := (mem_vars_iff_mem_support i).mp hi
      by_contra hiB
      exact Finsupp.mem_support_iff.mp hia
        ((hA ((mem_restrictSupport_iff k).mp hf ha) i).1 (by simpa using hiB))
    · simpa using (hA ((mem_restrictSupport_iff k).mp hf ha) u).2 (Finset.mem_insert_self _ _)
  have hUfin : Module.Finite k U :=
    Module.Finite.of_basis (basisRestrictSupport k (A : Set (ι →₀ ℕ)))
  have hprod (b : ι →₀ ℕ) (hb : b ∈ E) : ∏ i, h i ^ b i ∈ box k w M := by
    refine box_mono w ?_ (prod_mem_box w Finset.univ _ (fun i => b i * t)
      fun i _ => pow_mem_box w (ht i) (b i))
    rw [← Finset.sum_mul]
    refine (Nat.mul_le_mul_right t (Finset.sum_le_sum fun i _ => ?_)).trans
      (show (∑ i, q i) * t ≤ M by omega)
    by_cases hi : i ∈ Bᶜ
    · exact (Finset.mem_range.mp ((Finset.mem_finsupp_iff.mp hb).2 i hi)).le
    · rw [Finsupp.notMem_support_iff.mp (fun h ↦ hi ((Finset.mem_finsupp_iff.mp hb).1 h))]
      exact Nat.zero_le _
  refine ⟨M, Nat.succ_pos _, fun J hJ => ?_⟩
  let Λ₀ : (E → U) →ₗ[k] MvPolynomial ι k :=
    ∑ b : E, (LinearMap.mulRight k (∏ i, h i ^ b.1 i)).comp (U.subtype.comp (LinearMap.proj b))
  have hΛ₀ (G : E → U) : Λ₀ G = ∑ b : E, (G b : MvPolynomial ι k) * ∏ i, h i ^ b.1 i := by
    simp [Λ₀]
  let Λ : (E → U) →ₗ[k] boxMod w J (2 * M) :=
    ((Ideal.Quotient.mkₐ k J).toLinearMap.comp Λ₀).codRestrict _ (by
      intro G
      refine ⟨Λ₀ G, ?_, rfl⟩
      rw [hΛ₀, two_mul]
      exact Submodule.sum_mem _ fun b _ => mul_mem_box w (hU (G b).2) (hprod b.1 b.2))
  have hinj : Function.Injective Λ := by
    refine (injective_iff_map_eq_zero Λ).mpr fun G hG => ?_
    have h0 : Λ₀ G ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val hG)
    rw [hΛ₀] at h0
    let G' : (ι →₀ ℕ) → MvPolynomial ι k := fun b => if hb : b ∈ E then G ⟨b, hb⟩ else 0
    have hG' (b : E) : G' b = G b := dite_eq_left b.2
    have h1 : ∑ b ∈ E, G' b * ∏ i, h i ^ b i ∈ taylorIdeal w ε p := by
      rw [← Finset.sum_coe_sort]
      simp_rw [hG']
      exact hJ h0
    have h2 := eq_zero_of_sum_mem w ε p (B : Set ι) (h := h) (W := W)
      (fun v hv => (hhW v (by simpa using hv)).2) E
      (fun b hb => ⟨fun i hi ↦ Finsupp.notMem_support_iff.mp
        (fun h ↦ Finset.mem_compl.mp ((Finset.mem_finsupp_iff.mp hb).1 h) hi), hq b hb⟩) G'
      (fun b hb hbp => hU0 (by rw [hG' ⟨b, hb⟩]; exact (G ⟨b, hb⟩).2) hbp) h1
    funext b
    apply Subtype.ext
    rw [← hG' b]
    exact h2 b b.2
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  have hUcard : Module.finrank k U = e * ∏ i ∈ B, (M * w i + 1) := by
    rw [Module.finrank_eq_card_basis (basisRestrictSupport k (A : Set (ι →₀ ℕ)))]
    simp only [Finset.coe_sort_coe, Fintype.card_coe, A, Finset.card_finsupp, Finset.card_range]
    rw [Finset.prod_insert hu, ite_eq_left rfl]
    congr 1
    exact Finset.prod_congr rfl fun i hi => ite_eq_right fun h : i = u => hu (h ▸ hi)
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    Finset.card_finsupp, hUcard, smul_eq_mul, mul_comm] at hle
  simp only [Finset.card_range] at hle
  exact hle

end Lower

/-- **The degree bound.** Let `p` be a prime minimal over the ideal of a linear space `V` of
polynomials of degrees at most `w`, such that all elements of `V` have weighted order at least `ε`
along the zero locus of `p`. If the powers of `X u` of degree less than `e` are linearly independent
modulo `p` over the polynomials in a transcendence basis `B` of variables, then `e` is at most a
constant that depends only on `ε` and the number of variables. It replaces the comparison of
`eq:cut-local-multiplicity` with `eq:cut-bezout`. -/
theorem le_compareConst {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι] [CharZero k]
    (w : ι → ℕ) (hw : ∀ i, 0 < w i) {ε : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (p : Ideal (MvPolynomial ι k)) [p.IsPrime]
    (V : Submodule k (MvPolynomial ι k)) (hV : V ≤ box k w 1)
    (hVp : (V : Set (MvPolynomial ι k)) ⊆ taylorIdeal w ε p)
    (hp : (Ideal.span (V : Set (MvPolynomial ι k))).IsMinimalPrime p) {B : Finset ι} {u : ι}
    (hu : u ∉ B) {e : ℕ} (he : ∀ f ∈ p, f ∈ supported k (insert u (B : Set ι)) →
      (∀ a ∈ f.support, a u < e) → f = 0)
    (hB : ∀ v, IsAlgebraic (Algebra.adjoin k ((fun i => Ideal.Quotient.mk p (X i)) '' B))
      (Ideal.Quotient.mk p (X v)))
    (hh : p.height + B.card = Fintype.card ι) :
    (e : ℝ) ≤ compareConst (Fintype.card ι) ε := by
  have : Nonempty ι := ⟨u⟩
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
  have hq (b : ι →₀ ℕ) (hb : b ∈ (Bᶜ.finsupp fun i ↦ Finset.range (q i))) : weight w b < ε := by
    have hi (i : ι) : (b i : ℝ) / w i < ε / N := by
      have hwi : (0 : ℝ) < w i := Nat.cast_pos.mpr (hw i)
      by_cases hiB : i ∈ Bᶜ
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
  obtain ⟨M, hM, hlow⟩ := exists_mul_le_hilb w (ε := ε) hw hu he hB q hq
  have hJ' := hJ _ hVp fun s f hs hsf => mem_taylorIdeal_of_mul_mem w ε p hs hsf
  have h1 := (Nat.mul_le_mul_left ((2 * M) ^ c) (hlow J hJ')).trans (hup (2 * M))
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hBc : Bᶜ.card = c := by rw [Finset.card_compl]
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
      ((ε / N) ^ c * ∏ i ∈ Bᶜ, (w i : ℝ)) ≤
      (((e * ∏ i ∈ B, (M * w i + 1)) * ∏ i ∈ Bᶜ, q i : ℕ) : ℝ) := by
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
      ((ε / N) ^ c * ∏ i ∈ Bᶜ, (w i : ℝ))) ≤
      (2 ^ (N + 2) * (M : ℝ)) ^ N * ∏ i, (w i : ℝ) := by
    refine le_trans ?_ ((Nat.cast_le (α := ℝ)).mpr h1 |>.trans h2)
    rw [Nat.cast_mul]
    refine mul_le_mul ?_ h3 (by positivity) (by positivity)
    push_cast
    exact pow_le_pow_left₀ hMr.le (by linarith) c
  have hcN : c + B.card = N := Nat.sub_add_cancel hBN
  have hMN : (M : ℝ) ^ N = M ^ c * M ^ B.card := by rw [← pow_add, hcN]
  have h5 : (e : ℝ) * (ε / N) ^ c ≤ 2 ^ (N * (N + 2)) := by
    have hpos : 0 < (M : ℝ) ^ N * ∏ i, (w i : ℝ) :=
      mul_pos (by positivity) (Finset.prod_pos fun i _ => Nat.cast_pos.mpr (hw i))
    refine le_of_mul_le_mul_right ?_ hpos
    calc _ = (M : ℝ) ^ c * ((e : ℝ) * ((M : ℝ) ^ B.card * ∏ i ∈ B, (w i : ℝ)) *
          ((ε / N) ^ c * ∏ i ∈ Bᶜ, (w i : ℝ))) := by
          rw [hMN, ← Finset.prod_mul_prod_compl B fun i => (w i : ℝ)]
          ring
      _ ≤ _ := h4
      _ = _ := by rw [mul_pow, ← pow_mul, mul_comm (N + 2) N]; ring
  have h6 : 1 ≤ (N : ℝ) / ε := by
    rw [one_le_div hε]
    exact hε₁.trans (by exact_mod_cast hNpos)
  rw [compareConst]
  calc (e : ℝ) = e * (ε / N) ^ c * (N / ε) ^ c := by
        rw [mul_assoc, ← mul_pow, div_mul_div_cancel₀ hNr.ne', div_self hε.ne', one_pow, mul_one]
    _ ≤ 2 ^ (N * (N + 2)) * (N / ε) ^ c := by gcongr
    _ ≤ 2 ^ (N * (N + 2)) * (N / ε) ^ N := by
        gcongr
        exact Nat.sub_le _ _

/-- Let `p` and `V` be as in `le_compareConst`. If a nonzero element of `p` involves only the
variables in `S`, there is one whose degree in each variable is at most `compareConst`. -/
theorem exists_mem_degreeOf_le {F ι : Type} [Field F] [Fintype ι] [CharZero F]
    (w : ι → ℕ) (hw : ∀ i, 0 < w i) {ε : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (p : Ideal (MvPolynomial ι F)) [p.IsPrime]
    (V : Submodule F (MvPolynomial ι F)) (hV : V ≤ box F w 1)
    (hVp : (V : Set (MvPolynomial ι F)) ⊆ taylorIdeal w ε p)
    (hp : (Ideal.span (V : Set (MvPolynomial ι F))).IsMinimalPrime p) {S : Set ι}
    {g : MvPolynomial ι F} (hg : g ∈ p) (hg0 : g ≠ 0) (hgS : g ∈ supported F S) :
    ∃ Q ∈ p, Q ≠ 0 ∧ Q ∈ supported F S ∧
      ∀ u, (Q.degreeOf u : ℝ) ≤ compareConst (Fintype.card ι) ε := by
  classical
  have hdep : (varMatroid p).Dep S := by
    refine ⟨fun h => hg0 ?_, varMatroid_ground p ▸ Set.subset_univ _⟩
    refine eq_zero_of_mem_of_algebraicIndependent (p := p) (B := S.toFinite.toFinset) ?_ ?_ hg
    · exact algebraicIndependent_of_indep p (by simpa using h)
    · intro a ha i hi
      by_contra hai
      exact hi (S.toFinite.mem_toFinset.mpr (mem_supported.mp hgS
        ((mem_vars_iff_mem_support i).mpr ⟨a, ha, Finsupp.mem_support_iff.mpr hai⟩)))
  obtain ⟨C, hCS, hC⟩ := hdep.exists_isCircuit_subset
  obtain ⟨Q, hQp, hQ, hQC⟩ := exists_prime_mem_of_not_indep p hC.not_indep
  refine ⟨Q, hQp, hQ.ne_zero, supported_mono hCS hQC, fun u => ?_⟩
  have hconst : (0 : ℝ) ≤ compareConst (Fintype.card ι) ε := by
    unfold compareConst
    positivity
  by_cases hu : u ∈ C
  swap
  · have : Q.degreeOf u = 0 := by
      refine Nat.le_zero.mp (degreeOf_le_iff.mpr fun a ha => ?_)
      by_contra h
      replace h : a u ≠ 0 := fun h0 => h h0.le
      exact hu (mem_supported.mp hQC
        ((mem_vars_iff_mem_support u).mpr ⟨a, ha, Finsupp.mem_support_iff.mpr h⟩))
    rw [this]
    simpa using hconst
  obtain ⟨B', hB', hCB⟩ := (hC.sdiff_singleton_indep hu).exists_isBase_superset
  obtain ⟨B, rfl⟩ : ∃ B : Finset ι, (B : Set ι) = B' := ⟨B'.toFinite.toFinset, by simp⟩
  have hCuB : C ⊆ insert u (B : Set ι) := fun i hi => by
    by_cases h : i = u
    · exact Or.inl h
    · exact Or.inr (hCB ⟨hi, h⟩)
  have huB : u ∉ B := fun h =>
    hC.not_indep (hB'.indep.subset (hCuB.trans (Set.insert_subset h subset_rfl)))
  refine le_compareConst w hw hε hε₁ p V hV hVp hp huB (fun f hfp hfs hf => ?_)
    (isAlgebraic_of_isBase p hB') (height_add_card p hB')
  by_contra hf0
  obtain ⟨g, rfl⟩ := dvd_of_mem_of_algebraicIndependent p
    (algebraicIndependent_of_indep p hB'.indep) hQ hQp (supported_mono hCuB hQC) hfp hfs
  have h1 := degreeOf_mul_eq (n := u) (left_ne_zero_of_mul hf0) (right_ne_zero_of_mul hf0)
  have h2 : (Q * g).degreeOf u < Q.degreeOf u := by
    obtain ⟨a, ha⟩ := support_nonempty.mpr hf0
    exact (degreeOf_lt_iff ((Nat.zero_le _).trans_lt (hf a ha))).mpr hf
  omega

section Descent

variable {F k ι : Type} [Field F] [Field k] [Algebra F k]

/-- The derivatives of the image of a polynomial over `F` are the images of its
derivatives. -/
theorem IsDeriv.exists_map_eq {P : MvPolynomial ι F} {a : ι →₀ ℕ} {g : MvPolynomial ι k}
    (h : IsDeriv (map (algebraMap F k) P) a g) :
    ∃ g₀, IsDeriv P a g₀ ∧ map (algebraMap F k) g₀ = g := by
  induction h with
  | refl => exact ⟨P, .refl, rfl⟩
  | step i _ ih =>
    obtain ⟨g₀, h₀, rfl⟩ := ih
    exact ⟨_, h₀.step i, (pderiv_map).symm⟩

/-- An extension of the coefficients maps derivatives to derivatives. -/
theorem IsDeriv.map {P : MvPolynomial ι F} {a : ι →₀ ℕ} {g : MvPolynomial ι F}
    (h : IsDeriv P a g) :
    IsDeriv (MvPolynomial.map (algebraMap F k) P) a (MvPolynomial.map (algebraMap F k) g) := by
  induction h with
  | refl => exact .refl
  | step i _ ih =>
    rw [← pderiv_map]
    exact ih.step i

attribute [local instance] MvPolynomial.algebraMvPolynomial in
/-- A minimal prime over an ideal generated by polynomials over `F` contracts to a minimal prime,
by going down. -/
theorem isMinimalPrime_comap_map {I : Ideal (MvPolynomial ι F)} {p : Ideal (MvPolynomial ι k)}
    (hp : (I.map (map (algebraMap F k))).IsMinimalPrime p) :
    I.IsMinimalPrime (p.comap (map (algebraMap F k))) := by
  have : p.IsPrime := hp.isPrime
  have : Module.Flat (MvPolynomial ι F) (MvPolynomial ι k) :=
    Module.Flat.isBaseChange F _ k _ (Algebra.IsPushout.out (R := F))
  refine ⟨⟨Ideal.comap_isPrime _ _, Ideal.map_le_iff_le_comap.mp hp.le⟩, fun q ⟨hq, hIq⟩ hqp => ?_⟩
  have : (p.comap (map (algebraMap F k))).IsPrime := Ideal.comap_isPrime _ _
  have : p.LiesOver (p.comap (map (algebraMap F k))) := ⟨rfl⟩
  obtain ⟨q', hq'p, hq', hover⟩ := Ideal.exists_ideal_le_liesOver_of_le p hqp
  have h1 : I.map (map (algebraMap F k)) ≤ q' := by
    refine Ideal.map_le_iff_le_comap.mpr (hIq.trans ?_)
    exact hover.over.le
  have h2 := hp.2 ⟨hq', h1⟩ hq'p
  exact (Ideal.comap_mono h2).trans hover.over.ge

attribute [local instance] MvPolynomial.algebraMvPolynomial in
/-- A nonzero element of a prime over an algebraic extension of `F`, in the variables of `S`,
gives a nonzero element over `F` in these variables. -/
theorem exists_mem_comap_map_ne_zero [Algebra.IsAlgebraic F k] {p : Ideal (MvPolynomial ι k)}
    {S : Set ι} {g : MvPolynomial ι k} (hg : g ∈ p) (hg0 : g ≠ 0) (hgS : g ∈ supported k S) :
    ∃ f ∈ p.comap (map (algebraMap F k)), f ≠ 0 ∧ f ∈ supported F S := by
  rw [supported_eq_range_rename] at hgS
  obtain ⟨g, rfl⟩ := hgS
  let p₁ : Ideal (MvPolynomial S k) := p.comap (rename ((↑) : S → ι))
  have hne : p₁ ≠ ⊥ := by
    intro h
    have : g ∈ p₁ := hg
    rw [h, Ideal.mem_bot] at this
    exact hg0 (by rw [this]; exact map_zero _)
  have h2 : p₁.under (MvPolynomial S F) ≠ ⊥ := fun h => hne (Ideal.eq_bot_of_under_eq_bot h)
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h2
  refine ⟨rename (↑) f, ?_, ?_, ?_⟩
  · rw [Ideal.mem_comap, map_rename]
    exact hf
  · exact fun h => hf0 (rename_injective _ Subtype.val_injective (h.trans (map_zero _).symm))
  · rw [supported_eq_range_rename]
    exact ⟨f, rfl⟩

/-- **An equation of bounded degree over the field of the coefficients.** Let `P` have coefficients
in `F` and degree at most `w i` in each variable `X i`, and let `p` be a component of the locus of
index at least `σ`, along which the index is at least `σ + ε`. If a nonzero element of `p` involves
only the variables in `S`, there is one with coefficients in `F` whose degree in each variable is at
most `compareConst`. -/
theorem exists_equation_of_common_component [CharZero F] [IsAlgClosed k] [Algebra.IsAlgebraic F k]
    [Fintype ι] (w : ι → ℕ) (hw : ∀ i, 0 < w i) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (P : MvPolynomial ι F) (hP : ∀ a ∈ P.support, ∀ i, a i ≤ w i) (σ : ℝ)
    (p : Ideal (MvPolynomial ι k))
    (hp : (vanishingIdeal k
      {x | IndexGE w (map (algebraMap F k) P) x σ}).IsMinimalPrime p)
    (hp' : vanishingIdeal k {x | IndexGE w (map (algebraMap F k) P) x (σ + ε)} ≤ p)
    {S : Set ι} {g : MvPolynomial ι k} (hg : g ∈ p) (hg0 : g ≠ 0) (hgS : g ∈ supported k S) :
    ∃ Q : MvPolynomial ι F, map (algebraMap F k) Q ∈ p ∧ Q ≠ 0 ∧ Q ∈ supported F S ∧
      ∀ u, (Q.degreeOf u : ℝ) ≤ compareConst (Fintype.card ι) ε := by
  classical
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap F k).injective
  have : p.IsPrime := hp.1.1
  let p₀ := p.comap (map (algebraMap F k))
  have : p₀.IsPrime := Ideal.comap_isPrime _ _
  let G : Set (MvPolynomial ι F) := {g | ∃ a, IsDeriv P a g ∧ weight w a < σ}
  let V : Submodule F (MvPolynomial ι F) := Submodule.span F G
  have hPbox : P ∈ box F w 1 := (mem_restrictSupport_iff F).mpr fun a ha i => by
    rw [one_mul]
    exact hP a ha i
  have hV : V ≤ box F w 1 := Submodule.span_le.mpr fun g ⟨a, hg, _⟩ => hg.mem_box hPbox
  have hspan : Ideal.span (V : Set (MvPolynomial ι F)) = Ideal.span G := by
    refine le_antisymm (Ideal.span_le.mpr fun v hv => ?_) (Ideal.span_mono Submodule.subset_span)
    have : V ≤ (Ideal.span G).restrictScalars F := Submodule.span_le.mpr Ideal.subset_span
    exact this hv
  have hrad : vanishingIdeal k {x | IndexGE w (map (algebraMap F k) P) x σ} =
      ((Ideal.span G).map (map (algebraMap F k))).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := k), Ideal.map_span, zeroLocus_span]
    congr 1
    ext z
    rw [Set.mem_ofPred_eq, indexGE_iff]
    constructor
    · rintro h _ ⟨g, ⟨a, hg, ha⟩, rfl⟩
      exact h a _ hg.map ha
    · intro h a g hg ha
      obtain ⟨g₀, hg₀, rfl⟩ := hg.exists_map_eq
      exact h _ ⟨g₀, ⟨a, hg₀, ha⟩, rfl⟩
  have hmin : (Ideal.span (V : Set (MvPolynomial ι F))).IsMinimalPrime p₀ := by
    rw [hspan]
    refine isMinimalPrime_comap_map ?_
    rw [hrad] at hp
    exact ⟨⟨hp.1.1, Ideal.le_radical.trans hp.1.2⟩, fun q hq hqp =>
      hp.2 ⟨hq.1, hq.1.isRadical.radical_le_iff.mpr hq.2⟩ hqp⟩
  have hchar : CharZero (MvPolynomial ι F ⧸ p₀) :=
    charZero_of_injective_algebraMap (algebraMap F _).injective
  -- the Taylor coefficients of `P` at the generic point
  have hcoeff (e : ι →₀ ℕ) (he : weight w e < σ + ε) : (translate (var p₀) P).coeff e = 0 := by
    obtain ⟨g, hg⟩ := exists_isDeriv P e
    have hgp : g ∈ p₀ := hp' fun z hz => (indexGE_iff w _ z _).mp hz e _ hg.map he
    obtain ⟨c, hc0, hc⟩ := hg.exists_coeff_eq 0
    have h1 := hc _ (var p₀)
    have h2 : (translate (var p₀) g).coeff 0 = 0 :=
      (constantCoeff_genericTaylor p₀ g).trans (Ideal.Quotient.eq_zero_iff_mem.mpr hgp)
    rw [h2, zero_add] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (Nat.cast_ne_zero.mpr hc0)
  have hVT : V ≤ (taylorIdeal w ε p₀).restrictScalars F := by
    refine Submodule.span_le.mpr ?_
    rintro g ⟨a, hg, ha⟩
    refine (mem_taylorIdeal w ε p₀).mpr fun b hb => ?_
    obtain ⟨c, -, hc⟩ := hg.exists_coeff_eq b
    refine (hc _ (var p₀)).trans ?_
    rw [hcoeff _ (by rw [weight_add]; linarith), mul_zero]
  obtain ⟨f, hf, hf0, hfS⟩ := exists_mem_comap_map_ne_zero (F := F) hg hg0 hgS
  obtain ⟨Q, hQ, h⟩ := exists_mem_degreeOf_le w hw hε hε₁ p₀ V hV hVT hmin hf hf0 hfS
  exact ⟨Q, hQ, h⟩

end Descent

end SectionConjecture.Phase2.ProductTheorem
