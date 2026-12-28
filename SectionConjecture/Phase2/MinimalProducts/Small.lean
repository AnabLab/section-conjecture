import SectionConjecture.Phase2.MinimalProducts.Generic
import SectionConjecture.Phase2.MinimalProducts.Heights
import SectionConjecture.Phase2.MinimalProducts.Kernel

/-!
# Dense sets of small points

A homogeneous prime ideal `p` is `Small p T` if the points of height at most `T` are dense in its
zero locus. In §5 of *The Abelian Zilber–Pink Conjecture* (24 September 2026, `05-minimal.tex`),
the components of the section of a factor by a hypersurface of height `O(T)` have a dense set of
points of height `O(T)`, by the arithmetic Bézout inequality and Zhang's inequality of successive
minima; the elementary proof in `exists_small_component` uses the small relations proved here.

By `lemma:height-kernel` the relations of `exists_monic_relation` can be chosen with coefficients of
height `O(T)`, for linear forms `t₀, …, tₛ` with bounded natural coefficients. On the component,
`t₁, …, tₛ` define a finite projection. The points over a general tuple of roots of unity are dense.
At such a point `t₀` is a root of the constant coefficient of the relation of the hypersurface, and
the coordinates are roots of their own relations over `t₀, …, tₛ`. So the point has height `O(T)`.
The same argument gives dense sets of small points on a fixed variety (`exists_small_of_fixed`), as
in the preprint.
-/

open MvPolynomial OAI.NumberTheory.Transcendence Arith

namespace SectionConjecture.Phase2.MinimalProducts

open FiniteProjection

variable {k σ : Type} [Field k] [Fintype σ]

/-- The indices of the monomials in the forms `t` and in a form of degree `e` which are homogeneous
of total degree `e * N`. -/
noncomputable def relIdx (r e N : ℕ) : Finset (Σ _ : ℕ, Fin r →₀ ℕ) :=
  (Finset.range (N + 1)).sigma fun b => expo (e * (N - b))

/-- The monomial in the linear forms `t` and in `P` with a given index. -/
noncomputable def mon {r : ℕ} (t : Fin r → σ → k) (P : MvPolynomial σ k)
    (x : Σ _ : ℕ, Fin r →₀ ℕ) : MvPolynomial σ k :=
  (∏ j, lin (t j) ^ x.2 j) * P ^ x.1

/-- The value of a monomial in linear forms and a polynomial is the product of the corresponding
powers of their values. -/
theorem eval_mon {r : ℕ} (t : Fin r → σ → k) (P : MvPolynomial σ k) (x : Σ _ : ℕ, Fin r →₀ ℕ)
    (v : σ → k) : eval v (mon t P x) = (∏ j, (∑ i, t j i * v i) ^ x.2 j) * eval v P ^ x.1 := by
  have h (j : Fin r) : eval v (lin (t j)) = ∑ i, t j i * v i := aeval_lin (t j) v
  simp [mon, map_prod, h]

/-- A monomial indexed by `relIdx r e N` in linear forms and a degree-`e` form is homogeneous
of degree `e * N`. -/
theorem mon_isHomogeneous {r e N : ℕ} (t : Fin r → σ → k) {P : MvPolynomial σ k}
    (hP : P.IsHomogeneous e) {x : Σ _ : ℕ, Fin r →₀ ℕ} (hx : x ∈ relIdx r e N) :
    (mon t P x).IsHomogeneous (e * N) := by
  obtain ⟨h1, h2⟩ := Finset.mem_sigma.mp hx
  have h1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp h1)
  have h3 : e * N = ∑ j, 1 * x.2 j + e * x.1 := by
    simp only [one_mul]
    rw [mem_expo.mp h2, ← mul_add, Nat.sub_add_cancel h1]
  rw [h3]
  exact (IsHomogeneous.prod _ _ _ fun j _ => (isHomogeneous_lin (t j)).pow _).mul (hP.pow _)

/-- A linear combination of the monomials with coefficients `c`. -/
noncomputable def comb {r e N : ℕ} (t : Fin r → σ → k) (P : MvPolynomial σ k)
    (c : relIdx r e N → k) : MvPolynomial σ k := ∑ x, C (c x) * mon t P x

/-- The value of a linear combination of the indexed monomials is the corresponding linear
combination of their values. -/
theorem eval_comb {r e N : ℕ} (t : Fin r → σ → k) (P : MvPolynomial σ k) (c : relIdx r e N → k)
    (v : σ → k) : eval v (comb t P c) = ∑ x, c x * eval v (mon t P x) := by
  simp [comb, map_sum]

/-- Every linear combination indexed by `relIdx r e N` in linear forms and a degree-`e` form is
homogeneous of degree `e * N`. -/
theorem comb_isHomogeneous {r e N : ℕ} (t : Fin r → σ → k) {P : MvPolynomial σ k}
    (hP : P.IsHomogeneous e) (c : relIdx r e N → k) : (comb t P c).IsHomogeneous (e * N) :=
  IsHomogeneous.sum _ _ _ fun x _ => by
    simpa using (isHomogeneous_C σ (c x)).mul (mon_isHomogeneous t hP x.2)

/-- The points of height at most `T` are dense in the zero locus of `p`. -/
def Small [CharZero k] (p : Ideal (MvPolynomial σ k)) (T : ℝ) : Prop :=
  ∀ (n : ℕ) (G : MvPolynomial σ k), G.IsHomogeneous n → G ∉ p →
    ∃ v ∈ zeroLocus k p, v ≠ 0 ∧ eval v G ≠ 0 ∧ projectiveHeight v ≤ T

variable [IsAlgClosed k]

/-- The relation of `exists_monic_relation` as a combination of monomials. -/
theorem exists_relation_comb {D r e : ℕ} {p : Ideal (MvPolynomial σ k)} [hp : p.IsPrime]
    (hh : IsHom p) (hD : CutBy D p) (hr : p.height + r = Fintype.card σ) (hr0 : 0 < r)
    {t : Fin r → σ → k} (ht : NoZero p t) {P : MvPolynomial σ k} (hP : P.IsHomogeneous e)
    (hPp : P ∉ p) :
    ∃ N ≤ relDeg (Fintype.card σ) D, ∃ c : relIdx r e N → k, comb t P c ∈ p ∧
      (∃ x, x.1.1 = N ∧ c x ≠ 0) ∧ ∃ x, x.1.1 = 0 ∧ c x ≠ 0 := by
  classical
  obtain ⟨f, hfm, hfd, hf0, hfh, hfp⟩ := exists_monic_relation hh hD.minOver hr hr0 ht hP hPp
  set N := f.natDegree
  have hex (b : ℕ) (hb : b ≤ N) (hne : f.coeff b ≠ 0) :
      ∃ x : relIdx r e N, x.1.1 = b ∧ (f.coeff x.1.1).coeff x.1.2 ≠ 0 := by
    obtain ⟨a, ha⟩ := support_nonempty.mpr hne
    exact ⟨⟨⟨b, a⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hb),
      support_subset_expo (hfh b hb) ha⟩⟩, rfl, mem_support_iff.mp ha⟩
  refine ⟨N, hfd, fun x => (f.coeff x.1.1).coeff x.1.2, ?_, hex N le_rfl ?_,
    hex 0 (Nat.zero_le _) hf0⟩
  · convert hfp using 1
    rw [comb, Finset.sum_coe_sort (relIdx r e N)
      fun x => C ((f.coeff x.1).coeff x.2) * mon t P x, relIdx, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [aeval_eq_sum_expo (hfh b (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb))), Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => (mul_assoc _ _ _).symm
  · rw [hfm.coeff_natDegree]
    exact one_ne_zero

variable [CharZero k] [Algebra.IsAlgebraic ℚ k]

/-- Heights of the monomials at a point. -/
theorem exists_height_mon_le (k : Type) [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    (σ : Type) [Fintype σ] (r e N B : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ t : Fin r → σ → k, (∀ i j, ∃ x : ℕ, x ≤ B ∧ t i j = x) →
        ∀ P : MvPolynomial σ k, P.IsHomogeneous e → ∀ (v : σ → k) (T : ℝ), 1 ≤ T →
          affineHeight P.coeff ≤ T → affineHeight v ≤ T → ∀ x ∈ relIdx r e N,
            height (eval v (mon t P x)) ≤ C * T := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_height_lin_le k σ B
  obtain ⟨C₂, hC₂, h2⟩ := exists_height_eval_le k σ e
  refine ⟨∑ x ∈ relIdx r e N, (∑ j, (x.2 j : ℝ) * C₁ + x.1 * C₂), by positivity,
    fun t ht P hP v T hT hPT hvT x hx => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Finset.single_le_sum
    (f := fun x : Σ _ : ℕ, Fin r →₀ ℕ => ∑ j, (x.2 j : ℝ) * C₁ + x.1 * C₂)
    (fun _ _ => by positivity) hx) (by linarith))
  rw [eval_mon, add_mul, Finset.sum_mul]
  refine (height_mul_le _ _).trans (add_le_add ((height_prod_le _ _).trans
    (Finset.sum_le_sum fun j _ => ?_)) ?_)
  · rw [height_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h1 _ (ht j) v T hT hvT) (Nat.cast_nonneg _)
  · rw [height_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h2 P hP v T hT hPT hvT) (Nat.cast_nonneg _)

/-- **Small relations.** Each coefficient which does not vanish in some relation does not vanish
in a relation with small coefficients. -/
theorem exists_small_relation (k : Type) [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    (σ : Type) [Fintype σ] (r e N B : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ p : Ideal (MvPolynomial σ k), IsHom p → ∀ T : ℝ, 1 ≤ T → Small p T →
        ∀ t : Fin r → σ → k, (∀ i j, ∃ x : ℕ, x ≤ B ∧ t i j = x) →
          ∀ P : MvPolynomial σ k, P.IsHomogeneous e → affineHeight P.coeff ≤ T →
            ∀ c : relIdx r e N → k, comb t P c ∈ p → ∀ x₀, c x₀ ≠ 0 →
              ∃ w : relIdx r e N → k, comb t P w ∈ p ∧ w x₀ ≠ 0 ∧ affineHeight w ≤ C * T := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_height_mon_le k σ r e N B
  set M := Fintype.card (relIdx r e N)
  have hM : 0 ≤ Real.log M.factorial := Real.log_natCast_nonneg _
  refine ⟨Real.log M.factorial + M * (M * C₁), by positivity,
    fun p hh T hT hsm t ht P hP hPT c hc x₀ hx₀ => ?_⟩
  let R : Set (relIdx r e N → k) :=
    {y | ∃ v ∈ zeroLocus k p, affineHeight v ≤ T ∧ y = fun x : relIdx r e N => eval v (mon t P x)}
  have hR (y) (hy : y ∈ R) : projectiveHeight y ≤ M * C₁ * T := by
    obtain ⟨v, -, hvT, rfl⟩ := hy
    refine ((projectiveHeight_le_affineHeight _).trans (affineHeight_le_sum _)).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (C₁ * T) fun x _ =>
      h1 t ht P hP v T hT hPT hvT x.1 x.2).trans_eq ?_
    simp [M, mul_assoc]
  have hrel (c : relIdx r e N → k) : (∀ y ∈ R, ∑ x, y x * c x = 0) ↔ comb t P c ∈ p := by
    constructor
    · intro h
      by_contra hcp
      obtain ⟨v, hv, hv0, hvc, hvT⟩ := hsm _ _ (comb_isHomogeneous t hP c) hcp
      obtain ⟨s, hs, hsv⟩ := exists_smul_affineHeight hv0
      have h2 := h _ ⟨s • v, hh.isCone v hv s, hsv.trans_le hvT, rfl⟩
      simp only [mul_comm _ (c _)] at h2
      rw [← eval_comb] at h2
      have h3 := aeval_smul_of_isHomogeneous (comb_isHomogeneous t hP c) s v
      have h4 : eval (s • v) (comb t P c) = s ^ (e * N) * eval v (comb t P c) := h3
      rw [h2] at h4
      exact mul_ne_zero (pow_ne_zero _ hs) hvc h4.symm
    · rintro h _ ⟨v, hv, -, rfl⟩
      simp only [mul_comm _ (c _)]
      rw [← eval_comb]
      exact hv _ h
  obtain ⟨w, hw1, hw2, hw3, -⟩ := exists_small_solutions R (T := M * C₁ * T) (by positivity) hR
  have h2 := hw2 c ((hrel c).mpr hc)
  obtain ⟨b, hb⟩ : ∃ b, w b x₀ ≠ 0 := by
    by_contra! h
    refine hx₀ ?_
    have h3 : Submodule.span k (Set.range w) ≤ LinearMap.ker (LinearMap.proj (R := k) x₀) := by
      rw [Submodule.span_le]
      rintro _ ⟨b, rfl⟩
      exact h b
    exact h3 h2
  refine ⟨w b, (hrel _).mp (hw1 b), hb, (hw3 b).trans ?_⟩
  rw [add_mul]
  exact add_le_add (le_mul_of_one_le_right hM hT) (by simp only [M, mul_assoc]; rfl)

/-- A bound for a coordinate from a small relation with nonzero leading coefficient. -/
theorem exists_height_of_relation (k : Type) [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    (r e N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ (c : relIdx r e N → k) (τ : Fin r → k) (T : ℝ), 1 ≤ T → affineHeight c ≤ T →
        (∀ j, height (τ j) ≤ T) → (∃ x, x.1.1 = N ∧ c x ≠ 0) → ∀ ζ : k,
          ∑ x, c x * ((∏ j, τ j ^ x.1.2 j) * ζ ^ x.1.1) = 0 → height ζ ≤ C * T := by
  let S : ℝ := ∑ x ∈ relIdx r e N, ∑ j, (x.2 j : ℝ)
  have hS : 0 ≤ S := by positivity
  set M := Fintype.card (relIdx r e N)
  have hM : 0 ≤ Real.log M := Real.log_natCast_nonneg _
  have hl : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  refine ⟨Real.log 2 + (N + 1) * (Real.log M + M * (1 + S)), by positivity,
    fun c τ T hT hcT hτ ⟨x₀, hx₀, hcx₀⟩ ζ hζ => ?_⟩
  have hx (x : relIdx r e N) : x.1.1 ≤ N :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp x.2).1)
  have h2 (x : relIdx r e N) (h : x.1.1 = N) : x = x₀ := by
    have h3 (y : relIdx r e N) (h : y.1.1 = N) : y.1.2 = 0 := by
      have := mem_expo.mp (Finset.mem_sigma.mp y.2).2
      rw [h, Nat.sub_self, mul_zero] at this
      ext j
      exact Finset.sum_eq_zero_iff.mp this j (Finset.mem_univ j)
    exact Subtype.ext (Sigma.ext (h.trans hx₀.symm) (heq_of_eq ((h3 x h).trans (h3 x₀ hx₀).symm)))
  have h1 := height_root_sum_le (N := N) (fun x : relIdx r e N => x.1.1) hx
    (fun x => c x * ∏ j, τ j ^ x.1.2 j) (A := (1 + S) * T) (fun x => ?_) (ζ := ζ) (fun h => ?_)
    (by simpa only [mul_assoc] using hζ)
  · refine h1.trans ?_
    have h4 : Real.log 2 + (N + 1) * (Real.log M + M * ((1 + S) * T)) ≤
        Real.log 2 * T + (N + 1) * (Real.log M * T + M * ((1 + S) * T)) := by
      gcongr
      · exact le_mul_of_one_le_right hl hT
      · exact le_mul_of_one_le_right hM hT
    exact h4.trans_eq (by ring)
  · refine (height_mul_le _ _).trans ?_
    rw [add_mul, one_mul]
    refine add_le_add ((height_le_affineHeight (Set.finite_range c) x).trans hcT) ?_
    refine (height_prod_le _ _).trans ((Finset.sum_le_sum (g := fun j => (x.1.2 j : ℝ) * T)
      fun j _ => ?_).trans ?_)
    · rw [height_pow]
      exact mul_le_mul_of_nonneg_left (hτ j) (Nat.cast_nonneg _)
    · rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (Finset.single_le_sum
        (f := fun x : Σ _ : ℕ, Fin r →₀ ℕ => ∑ j, (x.2 j : ℝ))
        (fun _ _ => by positivity) x.2) (by linarith)
  · have h3 := congrArg (Polynomial.coeff · N) h
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at h3
    rw [Finset.sum_eq_single x₀ (fun x _ hne => ite_eq_right fun h => hne (h2 x h))
      (fun h => absurd (Finset.mem_univ _) h), ite_eq_left hx₀] at h3
    refine (mul_ne_zero hcx₀ (Finset.prod_ne_zero_iff.mpr fun j _ => ?_)) h3
    have := mem_expo.mp (Finset.mem_sigma.mp x₀.2).2
    rw [hx₀, Nat.sub_self, mul_zero] at this
    rw [Finset.sum_eq_zero_iff.mp this j (Finset.mem_univ j), pow_zero]
    exact one_ne_zero

end SectionConjecture.Phase2.MinimalProducts
