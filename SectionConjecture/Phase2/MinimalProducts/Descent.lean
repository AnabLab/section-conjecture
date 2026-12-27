import SectionConjecture.Phase2.MinimalProducts.FieldDescent
import SectionConjecture.Phase2.MinimalProducts.Replace

/-!
# The parents are admissible, and a violated cut gives a smaller product

The two inputs of the minimal choice of §5 of *The Abelian Zilber–Pink Conjecture* (24 September
2026, `05-minimal.tex`): the fixed parents form an admissible choice (lines 117–122), and a
choice violating the cut exclusion gives, on a subsequence, an admissible choice with one factor
of larger codimension (lines 156–203).
-/

open MvPolynomial Filter OAI.NumberTheory.Transcendence Arith

namespace SectionConjecture.Phase2.MinimalProducts

variable {k σ : Type} [Field k] [Fintype σ] [CharZero k] [IsAlgClosed k]
  [Algebra.IsAlgebraic ℚ k] {t : ℕ}

omit [Fintype σ] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] in
/-- Stability passes to larger fields. -/
theorem IsStable.mono {K K' : IntermediateField ℚ k} (h : K ≤ K') {p : Ideal (MvPolynomial σ k)}
    (hp : IsStable K p) : IsStable K' p := fun τ P hP =>
  hp { τ.toRingEquiv with commutes' := fun x => τ.commutes ⟨x, h x.2⟩ } P hP

/-- **The parents are admissible** (`05-minimal.tex`, lines 117–122). The fixed homogeneous primes
`p₀ l` through the marked points form an admissible choice: they are defined over a number field,
they are cut out by their generators, and the points over tuples of roots of unity of a finite
linear projection are dense and have bounded height. Since `H i l ≥ 1`, this bound is
`O(H i l)`. -/
theorem exists_admissible_parents (y : ℕ → Fin t → σ → k) (H : ℕ → Fin t → ℝ)
    (hH : ∀ i l, 1 ≤ H i l) (K₀ : IntermediateField ℚ k) [FiniteDimensional ℚ K₀]
    (p₀ : Fin t → Ideal (MvPolynomial σ k)) (hp : ∀ l, (p₀ l).IsPrime) (hh : ∀ l, IsHom (p₀ l))
    (hy : ∀ i l, y i l ∈ zeroLocus k (p₀ l)) (hy0 : ∀ i l, y i l ≠ 0) :
    Nonempty (Admissible y H K₀ p₀) := by
  classical
  have hne (l : Fin t) : ∃ v ∈ zeroLocus k (p₀ l), v ≠ 0 := ⟨y 0 l, hy 0 l, hy0 0 l⟩
  obtain ⟨K, hK₀K, hKf, hKs⟩ := exists_isStable K₀ p₀
  have hD (l : Fin t) := exists_cutBy (p₀ l)
  choose D hD using hD
  have hT (l : Fin t) := have := hp l; exists_small_of_fixed (hh l) (hne l)
  choose T hT0 hT using hT
  have hsum : 0 ≤ ∑ l, T l := Finset.sum_nonneg fun l _ => hT0 l
  exact ⟨{ p := fun _ l => p₀ l
           prime := fun _ l => hp l
           hom := fun _ l => hh l
           le := fun _ _ => le_rfl
           mem := hy
           K := fun _ => K
           base_le := fun _ => hK₀K
           finite := fun _ => hKf
           bounded := ⟨Module.finrank ℚ K, fun _ => le_rfl⟩
           stable := fun _ l => hKs l
           cutBy := ⟨Finset.univ.sup D, fun _ l => (hD l).mono (Finset.le_sup (Finset.mem_univ l))⟩
           small := ⟨∑ l, T l, fun i l => (hT l).mono ((Finset.single_le_sum
             (fun l _ => hT0 l) (Finset.mem_univ l)).trans (le_mul_of_one_le_right hsum
               (hH i l)))⟩ }⟩

/-- **A violated cut gives a smaller product** (`05-minimal.tex`, lines 156–203). If an admissible
choice violates the cut exclusion, then on a subsequence some factor `l` meets a hypersurface of
bounded degree over an extension of `K i` of bounded degree through `y i l`, which does not
contain it. By `lemma:height-kernel` applied to the conjugates of `y i l`, the hypersurface may
be taken of height `O(H i l)`. The component through `y i l` of the intersection has smaller
dimension and bounded degree. Its conjugates are components of the intersection, so it is defined
over an extension of bounded degree. Points of height `O(H i l)` are dense in it. The other
factors are kept. This needs further decomposition. -/
theorem exists_descent {y : ℕ → Fin t → σ → k} {H : ℕ → Fin t → ℝ} (hH : ∀ i l, 1 ≤ H i l)
    (hy0 : ∀ i l, y i l ≠ 0) (hy : ∃ C : ℝ, ∀ i l, projectiveHeight (y i l) ≤ C * H i l)
    {K₀ : IntermediateField ℚ k} {p₀ : Fin t → Ideal (MvPolynomial σ k)}
    (A : Admissible y H K₀ p₀) (hA : ¬ A.AvoidsCuts) :
    ∃ v : ℕ → ℕ, StrictMono v ∧ ∃ A' : Admissible (y ∘ v) (H ∘ v) K₀ p₀,
      (∀ i l, (A.p (v i) l).height ≤ (A'.p i l).height) ∧
        ∃ l, ∀ i, (A.p (v i) l).height < (A'.p i l).height := by
  classical
  obtain ⟨Cy, hCy⟩ := hy
  obtain ⟨DA, hDA⟩ := A.cutBy
  obtain ⟨CA, hCA⟩ := A.small
  obtain ⟨B₀, hB₀⟩ := A.bounded
  simp only [Admissible.AvoidsCuts, not_forall, Filter.not_eventually] at hA
  obtain ⟨D, B, hfr⟩ := hA
  obtain ⟨v₁, hv₁, hv₁P⟩ := extraction_of_frequently_atTop hfr
  simp only [exists_prop] at hv₁P
  choose l L hL hLB e he P hP hPdef hPy hPp using hv₁P
  -- a fixed factor and a fixed degree
  let f : ℕ → Fin t × Fin (D + 1) := fun i => (l i, ⟨e i, Nat.lt_succ_of_le (he i)⟩)
  obtain ⟨c, hc⟩ := Finite.exists_infinite_fiber f
  obtain ⟨v₂, hv₂, hv₂c⟩ := extraction_of_frequently_atTop
    (Nat.frequently_atTop_iff_infinite.mpr (Set.infinite_coe_iff.mp hc))
  set l₀ := c.1
  set e₀ : ℕ := (c.2 : ℕ)
  have hl (i : ℕ) : l (v₂ i) = l₀ := congrArg Prod.fst (hv₂c i)
  have he (i : ℕ) : e (v₂ i) = e₀ := congrArg (fun x => (x.2 : ℕ)) (hv₂c i)
  -- the constants
  obtain ⟨CR, hCR, hR⟩ := exists_small_cut (k := k) σ e₀ Cy
  set C₀ := max 1 (max CA CR)
  obtain ⟨Cq, hCq, hq⟩ := exists_small_component (k := k) σ DA e₀ C₀ (le_max_left _ _)
  set Dq := relDeg (Fintype.card σ) (max DA e₀)
  set Bq := numComp (Fintype.card σ) DA e₀ * (B₀ * B)
  -- the new factor for each index
  have key (i : ℕ) : ∃ (q : Ideal (MvPolynomial σ k)) (F : IntermediateField ℚ k),
      q.IsPrime ∧ IsHom q ∧ A.p (v₁ (v₂ i)) l₀ ≤ q ∧ y (v₁ (v₂ i)) l₀ ∈ zeroLocus k q ∧
      (A.p (v₁ (v₂ i)) l₀).height < q.height ∧ A.K (v₁ (v₂ i)) ≤ F ∧ FiniteDimensional ℚ F ∧
      Module.finrank ℚ F ≤ Bq ∧ IsStable F q ∧ CutBy Dq q ∧ Small q (Cq * H (v₁ (v₂ i)) l₀) := by
    set j := v₂ i
    set p := A.p (v₁ (v₂ i)) l₀
    have hp : p.IsPrime := A.prime _ _
    have hh : IsHom p := A.hom _ _
    have hyp : y (v₁ (v₂ i)) l₀ ∈ zeroLocus k p := A.mem _ _
    have hPe : (P j).IsHomogeneous e₀ := he i ▸ hP j
    have hPp' : P j ∉ p := by have := hPp j; rwa [hl i] at this
    have hPy' : eval (y (v₁ (v₂ i)) l₀) (P j) = 0 := by have := hPy j; rwa [hl i] at this
    obtain ⟨P', hP', ⟨Q', hQ'⟩, hP'y, hP'p, hP'T⟩ := hR (A.K (v₁ (v₂ i))) (L j) (y (v₁ (v₂ i)) l₀)
      (H (v₁ (v₂ i)) l₀) (hH _ _) (hCy _ _) p (P j) hPe (hPdef j) hPy' hPp'
    -- the component through the marked point
    have hJ : p ⊔ Ideal.span {P'} ≤ vanishingIdeal k {y (v₁ (v₂ i)) l₀} := by
      refine sup_le (fun R hR => ?_) ?_
      · rw [mem_vanishingIdeal_singleton_iff]
        exact hyp R hR
      · rw [Ideal.span_singleton_le_iff_mem, mem_vanishingIdeal_singleton_iff]
        exact hP'y
    have hmax : (vanishingIdeal k {y (v₁ (v₂ i)) l₀}).IsPrime :=
      (isMaximal_iff_eq_vanishingIdeal_singleton.mpr ⟨_, rfl⟩).isPrime
    obtain ⟨q, hqm, hqy⟩ := Ideal.exists_minimalPrimes_le hJ
    have hq' : q.IsPrime := hqm.1.1
    have hyq : y (v₁ (v₂ i)) l₀ ∈ zeroLocus k q := fun R hR =>
      (mem_vanishingIdeal_singleton_iff _ _).mp (hqy hR)
    -- its field of definition
    have hKf : FiniteDimensional ℚ ((L j).restrictScalars ℚ) := by
      have := A.finite (v₁ (v₂ i))
      have := hL j
      exact FiniteDimensional.trans ℚ (A.K (v₁ (v₂ i))) (L j)
    have hKfr : Module.finrank ℚ ((L j).restrictScalars ℚ) ≤ B₀ * B := by
      have h1 := Module.finrank_mul_finrank ℚ (A.K (v₁ (v₂ i))) (L j)
      change Module.finrank ℚ (L j) ≤ _
      rw [← h1]
      exact Nat.mul_le_mul (hB₀ _) (hLB j)
    have hKK : A.K (v₁ (v₂ i)) ≤ (L j).restrictScalars ℚ := fun x hx => by
      rw [IntermediateField.mem_restrictScalars]
      exact (L j).algebraMap_mem ⟨x, hx⟩
    have hsp : IsStable ((L j).restrictScalars ℚ) p := (A.stable _ _).mono hKK
    have hP'F (m : σ →₀ ℕ) : coeff m P' ∈ (L j).restrictScalars ℚ := by
      rw [IntermediateField.mem_restrictScalars, ← hQ']
      simp only [MvPolynomial.coeff_map]
      exact (coeff m Q').2
    obtain ⟨F, hKF, hF, hFr, hFq⟩ := exists_field_component hh (hDA _ _) hsp hP' hP'p hP'F hqm
    refine ⟨q, F, hq', (hh.sup_span hP').of_mem_minimalPrimes hqm,
      le_sup_left.trans hqm.1.2, hyq, ?_, hKK.trans hKF, hF,
      hFr.trans (Nat.mul_le_mul_left _ hKfr), hFq,
      (hDA _ _).of_mem_minimalPrimes hh hP' hqm, ?_⟩
    · rw [height_of_mem_minimalPrimes hP'p hqm]
      obtain ⟨r, hr⟩ := exists_height_add p
      have h1 : p.height ≠ ⊤ := fun h => by simp [h] at hr
      rw [← ENat.natCast_toNat h1]
      exact_mod_cast Nat.lt_succ_self _
    · have hsm : Small p (C₀ * H (v₁ (v₂ i)) l₀) := (hCA _ _).mono
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
          (by linarith [hH (v₁ (v₂ i)) l₀]))
      have hT : affineHeight P'.coeff ≤ C₀ * H (v₁ (v₂ i)) l₀ := hP'T.trans
        (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
          (by linarith [hH (v₁ (v₂ i)) l₀]))
      exact hq p hp hh (hDA _ _) P' hP' hP'p _ (hH _ _) hT hsm q hqm
        ⟨_, hyq, hy0 _ _⟩
  choose q F hqp hqh hqle hqy hqlt hKF hF hFr hFq hqD hqS using key
  let p' : ℕ → Fin t → Ideal (MvPolynomial σ k) := fun i l' =>
    if l' = l₀ then q i else A.p (v₁ (v₂ i)) l'
  have hp'0 (i : ℕ) : p' i l₀ = q i := by simp [p']
  have hp'1 (i : ℕ) (l' : Fin t) (h : l' ≠ l₀) : p' i l' = A.p (v₁ (v₂ i)) l' := by
    simp [p', h]
  refine ⟨v₁ ∘ v₂, hv₁.comp hv₂, {
    p := p'
    prime := fun i l' => by
      by_cases h : l' = l₀
      · subst h; rw [hp'0]; exact hqp i
      · rw [hp'1 i l' h]; exact A.prime _ _
    hom := fun i l' => by
      by_cases h : l' = l₀
      · subst h; rw [hp'0]; exact hqh i
      · rw [hp'1 i l' h]; exact A.hom _ _
    le := fun i l' => by
      by_cases h : l' = l₀
      · subst h; rw [hp'0]; exact (A.le _ _).trans (hqle i)
      · rw [hp'1 i l' h]; exact A.le _ _
    mem := fun i l' => by
      by_cases h : l' = l₀
      · subst h; rw [hp'0]; exact hqy i
      · rw [hp'1 i l' h]; exact A.mem _ _
    K := F
    base_le := fun i => (A.base_le _).trans (hKF i)
    finite := hF
    bounded := ⟨Bq, hFr⟩
    stable := fun i l' => by
      by_cases h : l' = l₀
      · subst h; rw [hp'0]; exact hFq i
      · rw [hp'1 i l' h]; exact (A.stable _ _).mono (hKF i)
    cutBy := ⟨max DA Dq, fun i l' => by
      by_cases h : l' = l₀
      · subst h; rw [hp'0]; exact (hqD i).mono (le_max_right _ _)
      · rw [hp'1 i l' h]; exact (hDA _ _).mono (le_max_left _ _)⟩
    small := ⟨max CA Cq, fun i l' => by
      have hH0 : 0 ≤ H (v₁ (v₂ i)) l' := by linarith [hH (v₁ (v₂ i)) l']
      by_cases h : l' = l₀
      · subst h; rw [hp'0]
        exact (hqS i).mono (mul_le_mul_of_nonneg_right (le_max_right _ _) hH0)
      · rw [hp'1 i l' h]
        exact (hCA _ _).mono (mul_le_mul_of_nonneg_right (le_max_left _ _) hH0)⟩ },
    fun i l' => ?_, l₀, fun i => ?_⟩
  · by_cases h : l' = l₀
    · rw [h]
      change _ ≤ (p' i l₀).height
      rw [hp'0]
      exact (hqlt i).le
    · change _ ≤ (p' i l').height
      rw [hp'1 i l' h]
      exact le_rfl
  · change _ < (p' i l₀).height
    rw [hp'0]
    exact hqlt i

/-- **The cut exclusion for a minimal choice**, `prop:minimal-products` (1) (`05-minimal.tex`,
lines 117–140 and 156–203), with constant heights of the factors after a further extraction. -/
theorem exists_admissible_avoidsCuts (y : ℕ → Fin t → σ → k) (H : ℕ → Fin t → ℝ)
    (hH : ∀ i l, 1 ≤ H i l) (hy0 : ∀ i l, y i l ≠ 0)
    (hy : ∃ C : ℝ, ∀ i l, projectiveHeight (y i l) ≤ C * H i l)
    (K₀ : IntermediateField ℚ k) [FiniteDimensional ℚ K₀]
    (p₀ : Fin t → Ideal (MvPolynomial σ k)) (hp : ∀ l, (p₀ l).IsPrime) (hh : ∀ l, IsHom (p₀ l))
    (hyp : ∀ i l, y i l ∈ zeroLocus k (p₀ l)) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ ∃ A : Admissible (y ∘ u) (H ∘ u) K₀ p₀, A.AvoidsCuts ∧
      ∃ c : Fin t → ℕ, ∀ i l, (A.p i l).height = c l := by
  obtain ⟨A₀⟩ := exists_admissible_parents y H hH K₀ p₀ hp hh hyp hy0
  obtain ⟨u, hu, A, hA⟩ := exists_avoidsCuts_of_descent y H K₀ p₀ A₀ fun u hu A hA =>
    exists_descent (fun i l => hH (u i) l) (fun i l => hy0 (u i) l)
      (hy.imp fun C h i l => h (u i) l) A hA
  obtain ⟨v, hv, c, hc⟩ := exists_height_const A
  exact ⟨u ∘ v, hu.comp hv, A.comp v, hA.comp hv, c, hc⟩

end SectionConjecture.Phase2.MinimalProducts
