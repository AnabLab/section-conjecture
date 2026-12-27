import SectionConjecture.Phase2.MinimalProducts.Admissible

/-!
# Dense small points on the components of a hypersurface section

The dense height condition for the component of a hypersurface section chosen in the proof of
`prop:minimal-products` in §5 of *The Abelian Zilber–Pink Conjecture* (24 September 2026,
`05-minimal.tex`, lines 169–196), proved without arithmetic intersection theory
(`exists_small_component`), and the dense height condition for a fixed variety (lines 117–122,
`exists_small_of_fixed`).

Let `p` be the cone of a factor, with dense points of height `O(T)`, and `P` a form of height
`O(T)` not in `p`. Choose linear forms `t₀, t₁, …, tₛ` with bounded natural coefficients which
define finite projections of `p` and, without `t₀`, of the component `q`. The relation of `P` over
`t₀, …, tₛ` given by `exists_monic_relation` may be taken with coefficients of height `O(T)`
(`exists_small_relation`). On `q` the form `P` vanishes, so at a point of `q` over a general tuple
of roots of unity `t₁, …, tₛ`, the value of `t₀` is a root of a nonzero polynomial of height
`O(T)`. Then each coordinate is a root of a relation over `t₀, …, tₛ` of height `O(T)`.
-/

open MvPolynomial OAI.NumberTheory.Transcendence Arith

namespace SectionConjecture.Phase2.MinimalProducts

open FiniteProjection

variable {k σ : Type} [Field k] [Fintype σ]

/-- The roots of unity. -/
def unity (k : Type) [Field k] : Set k := {z | ∃ n : ℕ, 0 < n ∧ z ^ n = 1}

/-- An algebraically closed field of characteristic zero contains infinitely many roots of unity. -/
theorem infinite_unity [IsAlgClosed k] [CharZero k] : (unity k).Infinite := by
  have h (n : ℕ) : ∃ z : k, IsPrimitiveRoot z (n + 1) :=
    HasEnoughRootsOfUnity.exists_primitiveRoot k (n + 1)
  choose z hz using h
  refine Set.infinite_of_injective_forall_mem (f := z) (fun a b hab => ?_)
    fun n => ⟨n + 1, n.succ_pos, (hz n).pow_eq_one⟩
  have h1 := (hz a).eq_orderOf
  have h2 := (hz b).eq_orderOf
  rw [hab] at h1
  omega

/-- A nonzero polynomial over an algebraically closed field of characteristic zero is nonzero
at some tuple of roots of unity. -/
theorem exists_unity_eval_ne_zero [IsAlgClosed k] [CharZero k] {s : ℕ}
    {R : MvPolynomial (Fin s) k} (hR : R ≠ 0) :
    ∃ μ : Fin s → k, (∀ i, μ i ∈ unity k) ∧ eval μ R ≠ 0 := by
  by_contra! h
  exact hR (funext_set (fun _ => unity k) (fun _ => infinite_unity) fun x hx => by
    simpa using h x fun i => hx i (Set.mem_univ i))

/-- A root of unity has absolute logarithmic height zero. -/
theorem height_unity [CharZero k] [Algebra.IsAlgebraic ℚ k] {z : k} (hz : z ∈ unity k) :
    height z = 0 := by
  obtain ⟨n, hn, h⟩ := hz
  exact height_eq_zero_of_pow_eq_one hn.ne' h

/-- The part of a relation of `exists_relation_comb` which does not involve the hypersurface. -/
noncomputable def constPart {r e N : ℕ} (w : relIdx r e N → k) : MvPolynomial (Fin r) k :=
  ∑ x, C (if x.1.1 = 0 then w x else 0) * ∏ i, X i ^ x.1.2 i

/-- The value of the constant part of a relation is the sum of its monomial values with
coefficients whose hypersurface exponent is zero. -/
theorem eval_constPart {r e N : ℕ} (w : relIdx r e N → k) (τ : Fin r → k) :
    eval τ (constPart w) = ∑ x, (if x.1.1 = 0 then w x else 0) * ∏ i, τ i ^ x.1.2 i := by
  simp [constPart, map_sum, map_prod]

/-- If a relation lies in `p ≤ q` and its hypersurface polynomial lies in `q`, its constant part
vanishes on the image of the zero locus of `q` under the linear forms. -/
theorem eval_constPart_eq_zero {r e N : ℕ} (t : Fin r → σ → k) {P : MvPolynomial σ k}
    {w : relIdx r e N → k} {p q : Ideal (MvPolynomial σ k)} (hw : comb t P w ∈ p) (hpq : p ≤ q)
    (hPq : P ∈ q) {v : σ → k} (hv : v ∈ zeroLocus k q) :
    eval (fun i => ∑ j, t i j * v j) (constPart w) = 0 := by
  have h1 : eval v (comb t P w) = 0 := hv _ (hpq hw)
  have h2 : eval v P = 0 := hv _ hPq
  rw [eval_comb] at h1
  rw [eval_constPart]
  refine (Finset.sum_congr rfl fun x _ => ?_).trans h1
  rw [eval_mon, h2]
  split_ifs with h
  · rw [h, pow_zero, mul_one]
  · rw [zero_pow h, mul_zero, mul_zero, zero_mul]

/-- The constant part of a relation is nonzero if a coefficient with hypersurface exponent zero
is nonzero. -/
theorem constPart_ne_zero {r e N : ℕ} {w : relIdx r e N → k} {x₀ : relIdx r e N}
    (hx₀ : x₀.1.1 = 0) (hw : w x₀ ≠ 0) : constPart w ≠ 0 := by
  classical
  intro h
  have h1 := congrArg (coeff x₀.1.2) h
  have hm (a : Fin r →₀ ℕ) : (∏ i, X i ^ a i : MvPolynomial (Fin r) k) = monomial a 1 := by
    rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  simp only [constPart, coeff_sum, coeff_C_mul, hm, coeff_monomial, mul_ite, mul_one,
    mul_zero] at h1
  rw [Finset.sum_eq_single x₀] at h1
  · simp [hx₀] at h1
    exact hw h1
  · intro x _ hne
    split_ifs with h2 h3 <;> try rfl
    exact absurd (Subtype.ext (Sigma.ext (h3.trans hx₀.symm) (heq_of_eq h2))) hne
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The specialization of `constPart w` at a tuple `μ` of the last variables. -/
theorem map_finSuccEquiv_constPart [Infinite k] {s e N : ℕ} (w : relIdx (s + 1) e N → k)
    (μ : Fin s → k) :
    Polynomial.map (eval μ) (finSuccEquiv k s (constPart w)) =
      ∑ x, Polynomial.monomial (x.1.2 0)
        ((if x.1.1 = 0 then w x else 0) * ∏ i : Fin s, μ i ^ x.1.2 i.succ) := by
  refine Polynomial.funext fun ζ => ?_
  rw [← eval_eq_eval_mv_eval', eval_constPart, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Polynomial.eval_monomial, Fin.prod_univ_succ, Fin.cons_zero]
  simp only [Fin.cons_succ]
  ring

omit [Fintype σ] in
/-- A dense set of points of height at most `T` also satisfies every larger height bound. -/
theorem Small.mono [CharZero k] {p : Ideal (MvPolynomial σ k)} {T T' : ℝ} (h : Small p T)
    (hT : T ≤ T') : Small p T' :=
  fun n G hG hGp => (h n G hG hGp).imp fun _ ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4.trans hT⟩

variable [IsAlgClosed k] [CharZero k] [Algebra.IsAlgebraic ℚ k]

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- The forms `t₀, t₁, …, tₛ` of `exists_bounded_forms` with `t₀` first define a finite projection
of `p`, and `t₁, …, tₛ` one of `q`. -/
theorem noZero_cons {p : Ideal (MvPolynomial σ k)} (hh : IsHom p) {t : ℕ → σ → k} {s : ℕ}
    (h : ∀ q ∈ (section' p t (s + 1)).minimalPrimes,
      (∀ j, X j ∈ q) ∨ (Fintype.card σ : ℕ∞) ≤ q.height) :
    NoZero p (Fin.cons (t s) fun i : Fin s => t i) := by
  intro v hv hvt
  refine noZero_of_section hh h hv fun i hi => ?_
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
  · have := hvt (Fin.succ ⟨i, hi⟩)
    rwa [Fin.cons_succ] at this
  · have := hvt 0
    rwa [Fin.cons_zero] at this

/-- **Dense small points on a component of a hypersurface section** (`05-minimal.tex`,
lines 169–196). Let `p` be a homogeneous prime cut out in degree `D` in which the points of height
at most `C₀ T` are dense, and `P` a form of degree `e` not in `p`, with coefficients of height at
most `C₀ T`. In each component of the section of `p` by `P` with a nonzero zero, the points of
height at most `C T` are dense, for a constant `C` which depends only on the number of variables,
`D`, `e` and `C₀`. -/
theorem exists_small_component (σ : Type) [Fintype σ] (D e : ℕ) (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : Ideal (MvPolynomial σ k), p.IsPrime → IsHom p → CutBy D p →
      ∀ P : MvPolynomial σ k, P.IsHomogeneous e → P ∉ p → ∀ T : ℝ, 1 ≤ T →
        affineHeight P.coeff ≤ C₀ * T → Small p (C₀ * T) →
          ∀ q ∈ (p ⊔ Ideal.span {P}).minimalPrimes, (∃ v ∈ zeroLocus k q, v ≠ 0) →
            Small q (C * T) := by
  classical
  set n := Fintype.card σ
  set R := relDeg n D
  obtain ⟨B, hB⟩ := exists_bounded_forms (k := k) σ (max D (relDeg n (max D e))) n
  have h1 := fun s N => exists_small_relation k σ (s + 1) e N B
  choose C1 hC1 h1 using h1
  have h2 := fun s N => exists_small_relation k σ (s + 1) 1 N B
  choose C2 hC2 h2 using h2
  have h3 := fun s N => exists_height_of_relation k (s + 1) 1 N
  choose C3 hC3 h3 using h3
  let M (s N : ℕ) : ℕ := Fintype.card (relIdx (s + 1) e N)
  let Kζ (s N : ℕ) : ℝ :=
    Real.log 2 + ((e * N : ℕ) + 1) * (Real.log (M s N) + M s N * C1 s N)
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hlogM (s N : ℕ) : 0 ≤ Real.log (M s N) := Real.log_natCast_nonneg _
  have hKζ (s N : ℕ) : 0 ≤ Kζ s N := by
    have := hlogM s N
    have := hC1 s N
    positivity
  let K1 : ℝ := ∑ s ∈ Finset.range (n + 1), ∑ N ∈ Finset.range (R + 1), (Kζ s N + 1)
  let K2 : ℝ := ∑ s ∈ Finset.range (n + 1), ∑ N ∈ Finset.range (R + 1), C3 s N * (C2 s N + 1)
  have hK1 (s N : ℕ) (hs : s ≤ n) (hN : N ≤ R) : Kζ s N + 1 ≤ K1 := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun s => ∑ N ∈ Finset.range (R + 1),
      (Kζ s N + 1)) (fun s _ => Finset.sum_nonneg fun N _ => by linarith [hKζ s N])
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hs)))
    exact Finset.single_le_sum (f := fun N => Kζ s N + 1) (fun N _ => by linarith [hKζ s N])
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hN))
  have h0 (s N : ℕ) : 0 ≤ C3 s N * (C2 s N + 1) := by
    have := hC3 s N
    have := hC2 s N
    positivity
  have hK2 (s N : ℕ) (hs : s ≤ n) (hN : N ≤ R) : C3 s N * (C2 s N + 1) ≤ K2 := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun s => ∑ N ∈ Finset.range (R + 1),
      C3 s N * (C2 s N + 1)) (fun s _ => Finset.sum_nonneg fun N _ => h0 s N)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hs)))
    exact Finset.single_le_sum (f := fun N => C3 s N * (C2 s N + 1)) (fun N _ => h0 s N)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hN))
  have hK1n : 0 ≤ K1 :=
    le_trans (by linarith [hKζ 0 0]) (hK1 0 0 (Nat.zero_le _) (Nat.zero_le _))
  have hK2n : 0 ≤ K2 := le_trans (h0 0 0) (hK2 0 0 (Nat.zero_le _) (Nat.zero_le _))
  have hC₀' : 0 ≤ C₀ := by linarith
  refine ⟨n * (K2 * (K1 * C₀)), by positivity, ?_⟩
  intro p hp hh hD P hP hPp T hT hPT hsm q hq hqne
  have hq' : q.IsPrime := hq.1.1
  have hqh : IsHom q := (hh.sup_span hP).of_mem_minimalPrimes hq
  have hpq : p ≤ q := le_sup_left.trans hq.1.2
  have hPq : P ∈ q := hq.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self P))
  obtain ⟨s', hs'⟩ := exists_height_add_one hqh hqne
  set s := s' + 1 with hs
  have hqp := height_of_mem_minimalPrimes hPp hq
  have hqs : q.height + s = n := by rw [← hs', hs]; push_cast; ring
  have hps : p.height + (s + 1 : ℕ) = n := by rw [← hqs, hqp]; push_cast; ring
  have hp' : p.height ≠ ⊤ := Ideal.height_ne_top_of_isPrime
  have hsn1 : s + 1 ≤ n := by
    have h := hps
    rw [← ENat.natCast_toNat hp'] at h
    have : p.height.toNat + (s + 1) = n := by exact_mod_cast h
    omega
  have hsn : s ≤ n := by omega
  -- the linear forms
  obtain ⟨t, htB, ht⟩ := hB (fun b => if b then p else q) (fun b => by cases b <;> simpa)
    (fun b => by cases b <;> simpa) (fun b => by
      cases b
      · exact (hD.of_mem_minimalPrimes hh hP hq).mono (le_max_right _ _)
      · exact hD.mono (le_max_left _ _))
  have htq : NoZero q fun i : Fin s => t i := by
    intro v hv hvt
    refine noZero_of_section hqh (m := s) (fun q' hq' => ?_) hv fun i hi => hvt ⟨i, hi⟩
    refine (ht s hsn false q' hq').imp id fun h => ?_
    simpa [hqs] using h
  let u : Fin (s + 1) → σ → k := Fin.cons (t s) fun i : Fin s => t i
  have hu : NoZero p u := noZero_cons hh fun q' hq' => by
    refine (ht (s + 1) hsn1 true q' hq').imp id fun h => ?_
    rw [← hps]
    simpa using h
  have huB (i : Fin (s + 1)) (j : σ) : ∃ x : ℕ, x ≤ B ∧ u i j = x := by
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [u] using htB s j
    · simpa [u] using htB i j
  -- the small relation of `P`
  obtain ⟨N, hNR, c, hcp, -, x₀, hx₀, hcx₀⟩ := exists_relation_comb hh hD hps (Nat.succ_pos _)
    hu hP hPp
  have hT' : 1 ≤ C₀ * T := one_le_mul_of_one_le_of_one_le hC₀ hT
  obtain ⟨w, hwp, hwx₀, hwT⟩ := h1 s N p hh (C₀ * T) hT' hsm u huB P hP hPT c hcp x₀ hcx₀
  set R0 := (finSuccEquiv k s (constPart w)).leadingCoeff
  have hR0 : R0 ≠ 0 := by
    rw [Ne, Polynomial.leadingCoeff_eq_zero, map_eq_zero_iff _ (finSuccEquiv k s).injective]
    exact constPart_ne_zero hx₀ hwx₀
  -- the small relations of the coordinates
  set T₂ := (Kζ s N + 1) * (C₀ * T)
  have hT₂ : C₀ * T ≤ T₂ := le_mul_of_one_le_left (by positivity) (by linarith [hKζ s N])
  have hcoord (j : σ) : X j ∈ p ∨ ∃ N' ≤ R, ∃ w' : relIdx (s + 1) 1 N' → k,
      comb u (X j) w' ∈ p ∧ (∃ x, x.1.1 = N' ∧ w' x ≠ 0) ∧ affineHeight w' ≤ C2 s N' * T₂ := by
    by_cases hXj : X j ∈ p
    · exact .inl hXj
    obtain ⟨N', hN', c', hc'p, ⟨x₁, hx₁, hc'x₁⟩, -⟩ := exists_relation_comb hh hD hps
      (Nat.succ_pos _) hu (isHomogeneous_X k j) hXj
    obtain ⟨w', hw'p, hw'x₁, hw'T⟩ := h2 s N' p hh T₂ (hT'.trans hT₂) (hsm.mono hT₂) u huB
      (X j) (isHomogeneous_X k j) ((MvSize.var (K := k) j).height.trans (by linarith)) c' hc'p
      x₁ hc'x₁
    exact .inr ⟨N', hN', w', hw'p, ⟨x₁, hx₁, hw'x₁⟩, hw'T⟩
  -- the points
  intro n' G hG hGq
  obtain ⟨R1, hR1, hR1v⟩ := exists_point_over hqh hqs htq hGq
  obtain ⟨μ, hμ, hμR⟩ := exists_unity_eval_ne_zero (mul_ne_zero hR1 hR0)
  rw [eval_mul] at hμR
  obtain ⟨v, hvq, hvμ, hvG⟩ := hR1v μ (left_ne_zero_of_mul hμR)
  have hvp : v ∈ zeroLocus k p := zeroLocus_anti_mono hpq hvq
  have hv0 : v ≠ 0 := by
    rintro rfl
    obtain ⟨m', hm', hm1⟩ := hμ ⟨0, by omega⟩
    have := hvμ ⟨0, by omega⟩
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at this
    rw [← this, zero_pow hm'.ne'] at hm1
    exact zero_ne_one hm1
  set ζ := ∑ j, t s j * v j
  have hτ : (fun i => ∑ j, u i j * v j) = Fin.cons ζ μ := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [u, ζ]
    · simpa [u] using hvμ i
  -- the height of `ζ`
  have hζ : height ζ ≤ Kζ s N * (C₀ * T) := by
    have hroot := eval_constPart_eq_zero u hwp hpq hPq hvq
    rw [hτ, eval_eq_eval_mv_eval', map_finSuccEquiv_constPart,
      Polynomial.eval_finsetSum] at hroot
    have h0 : ∑ x, Polynomial.monomial (x.1.2 0)
        ((if x.1.1 = 0 then w x else 0) * ∏ i : Fin s, μ i ^ x.1.2 i.succ) ≠ 0 := by
      rw [← map_finSuccEquiv_constPart]
      intro h
      have := congrArg (Polynomial.coeff · (finSuccEquiv k s (constPart w)).natDegree) h
      simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at this
      exact right_ne_zero_of_mul hμR this
    have hb (x : relIdx (s + 1) e N) : x.1.2 0 ≤ e * N := by
      have h1 := mem_expo.mp (Finset.mem_sigma.mp x.2).2
      have h2 : x.1.2 0 ≤ ∑ i, x.1.2 i :=
        Finset.single_le_sum (f := fun i => x.1.2 i) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ _)
      rw [h1] at h2
      exact h2.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have hy (x : relIdx (s + 1) e N) : height ((if x.1.1 = 0 then w x else 0) *
        ∏ i : Fin s, μ i ^ x.1.2 i.succ) ≤ C1 s N * (C₀ * T) := by
      refine (height_mul_le _ _).trans ?_
      have h1 : height (∏ i : Fin s, μ i ^ x.1.2 i.succ) ≤ 0 := by
        refine (height_prod_le _ _).trans (le_of_eq (Finset.sum_eq_zero fun i _ => ?_))
        rw [height_pow, height_unity (hμ i), mul_zero]
      have h2 : height (if x.1.1 = 0 then w x else 0) ≤ C1 s N * (C₀ * T) := by
        split_ifs
        · exact (height_le_affineHeight (Set.finite_range w) x).trans hwT
        · rw [height_zero]
          exact le_trans (affineHeight_nonneg _) hwT
      linarith
    have h4 := height_root_sum_le (fun x : relIdx (s + 1) e N => x.1.2 0) hb _ hy h0
      (by simpa only [Polynomial.eval_monomial] using hroot)
    refine h4.trans ?_
    have h5 := hlogM s N
    have h6 := hC1 s N
    have h7 : Real.log 2 ≤ Real.log 2 * (C₀ * T) := le_mul_of_one_le_right hlog2 hT'
    have h8 : Real.log (M s N) ≤ Real.log (M s N) * (C₀ * T) := le_mul_of_one_le_right h5 hT'
    have ha : 0 ≤ ((e * N : ℕ) : ℝ) + 1 := by positivity
    have h9 := mul_le_mul_of_nonneg_left h8 ha
    have h10 : 0 ≤ ((e * N : ℕ) : ℝ) + 1 := ha
    simp only [Kζ, M] at h9 ⊢
    nlinarith
  -- the heights of the coordinates
  have hcj (j : σ) : height (v j) ≤ K2 * (K1 * C₀) * T := by
    have hpos : 0 ≤ K2 * (K1 * C₀) * T := by positivity
    rcases hcoord j with hXj | ⟨N', hN', w', hw'p, ⟨x₁, hx₁, hw'x₁⟩, hw'T⟩
    · have : v j = 0 := by simpa using hvp _ hXj
      rw [this, height_zero]
      exact hpos
    set T₃ := (C2 s N' + 1) * T₂
    have hC2' := hC2 s N'
    have hT₃ : 1 ≤ T₃ := one_le_mul_of_one_le_of_one_le (by linarith) (hT'.trans hT₂)
    have hT₂₃ : T₂ ≤ T₃ := le_mul_of_one_le_left (by linarith [hT'.trans hT₂]) (by linarith)
    have hτT (i : Fin (s + 1)) : height ((fun i => ∑ j, u i j * v j) i) ≤ T₃ := by
      rw [hτ]
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Fin.cons_zero]
        refine le_trans hζ (le_trans ?_ hT₂₃)
        exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      · simp only [Fin.cons_succ]
        rw [height_unity (hμ i)]
        linarith
    have hroot : ∑ x, w' x * ((∏ i, (fun i => ∑ j, u i j * v j) i ^ x.1.2 i) *
        (v j) ^ x.1.1) = 0 := by
      have : eval v (comb u (X j) w') = 0 := hvp _ hw'p
      rw [eval_comb] at this
      refine (Finset.sum_congr rfl fun x _ => ?_).trans this
      rw [eval_mon, eval_X]
    have hw'T₃ : affineHeight w' ≤ T₃ := by
      refine hw'T.trans ?_
      have : 0 ≤ T₂ := by linarith [hT'.trans hT₂]
      simp only [T₃]
      nlinarith
    have h4 := h3 s N' w' _ T₃ hT₃ hw'T₃ hτT ⟨x₁, hx₁, hw'x₁⟩ (v j) hroot
    refine h4.trans ?_
    have h5 : C3 s N' * T₃ = C3 s N' * (C2 s N' + 1) * ((Kζ s N + 1) * C₀ * T) := by
      simp only [T₃, T₂]
      ring
    rw [h5]
    have h6 := hK2 s N' (by omega) hN'
    have h7 := hK1 s N (by omega) hNR
    have h8 : 0 ≤ (Kζ s N + 1) * C₀ * T := by have := hKζ s N; positivity
    calc C3 s N' * (C2 s N' + 1) * ((Kζ s N + 1) * C₀ * T)
        ≤ K2 * ((Kζ s N + 1) * C₀ * T) := mul_le_mul_of_nonneg_right h6 h8
      _ ≤ K2 * (K1 * C₀ * T) := by
          refine mul_le_mul_of_nonneg_left ?_ hK2n
          have : 0 ≤ C₀ * T := by positivity
          nlinarith
      _ = K2 * (K1 * C₀) * T := by ring
  refine ⟨v, hvq, hv0, hvG, ?_⟩
  refine (projectiveHeight_le_affineHeight _).trans ((affineHeight_le_sum _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ _ fun j _ => hcj j).trans_eq ?_
  simp [n]
  ring

end SectionConjecture.Phase2.MinimalProducts
