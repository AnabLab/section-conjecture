import SectionConjecture.Phase2.MinimalProducts.Cut

/-!
# Linear forms with bounded coefficients

The finite projections used in the proof of `prop:minimal-products` in §5 of *The Abelian
Zilber–Pink Conjecture* (24 September 2026, `05-minimal.tex`) can be given by linear forms whose
coefficients are natural numbers bounded in terms of the number of variables and of the degrees of
the equations (`exists_bounded_forms`). Successive hyperplane sections have a bounded number of
components (`section'_components`), and each of them excludes a bounded number of forms with
coefficients `x ^ 0, x ^ 1, …`.
-/

open MvPolynomial

namespace SectionConjecture.Phase2.MinimalProducts

open FiniteProjection

variable {k σ : Type} [Field k] [Fintype σ]

/-- The degree of equations of the components after `m` hyperplane sections. -/
def secDeg (n D : ℕ) : ℕ → ℕ
  | 0 => D
  | m + 1 => max (secDeg n D m) (relDeg n (max (secDeg n D m) 1))

/-- The number of components after `m` hyperplane sections. -/
def secNum (n D : ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 => secNum n D m * (numComp n (secDeg n D m) 1 + 1)

/-- An ideal in a polynomial ring over a field in finitely many variables has finitely many
minimal primes. -/
theorem finite_minimalPrimes' (J : Ideal (MvPolynomial σ k)) : J.minimalPrimes.Finite :=
  Ideal.finite_minimalPrimes_of_isNoetherianRing _ J

/-- Few forms `(x ^ 0, x ^ 1, …)` lie in finitely many proper subspaces. -/
theorem exists_moment [CharZero k] (S : Finset (Submodule k (σ → k))) (hS : ∀ U ∈ S, U ≠ ⊤) :
    ∃ x ≤ S.card * Fintype.card σ,
      ∀ U ∈ S, (fun j => (x : k) ^ (Fintype.equivFin σ j : ℕ)) ∉ U := by
  classical
  have h1 (U : Submodule k (σ → k)) (hU : U ≠ ⊤) :
      ∃ f : Polynomial k, f ≠ 0 ∧ f.natDegree ≤ Fintype.card σ ∧
        ∀ x : k, (fun j => x ^ (Fintype.equivFin σ j : ℕ)) ∈ U → f.IsRoot x := by
    obtain ⟨φ, hφ, hφU⟩ := Submodule.exists_le_ker_of_lt_top U (lt_top_iff_ne_top.mpr hU)
    let a (j : σ) : k := φ (Pi.single j 1)
    have ha (x : σ → k) : φ x = ∑ j, a j * x j := by
      conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
    refine ⟨∑ j, Polynomial.monomial (Fintype.equivFin σ j : ℕ) (a j), fun h0 => hφ ?_, ?_,
      fun x hx => ?_⟩
    · ext1 j
      have := congrArg (Polynomial.coeff · (Fintype.equivFin σ j : ℕ)) h0
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero,
        Fin.val_inj, (Fintype.equivFin σ).apply_eq_iff_eq, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true] at this
      ext
      simpa [a] using this
    · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
      exact (Polynomial.natDegree_monomial_le _).trans (Fintype.equivFin σ j).2.le
    · have := hφU hx
      rw [LinearMap.mem_ker, ha] at this
      rw [Polynomial.IsRoot, Polynomial.eval_finsetSum, ← this]
      exact Finset.sum_congr rfl fun j _ => Polynomial.eval_monomial
  choose! f hf0 hfd hf using h1
  let B : Finset k := S.biUnion fun U => (f U).roots.toFinset
  have hB : B.card ≤ S.card * Fintype.card σ := Finset.card_biUnion_le_card_mul _ _ _ fun U hU =>
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)).trans (hfd U (hS U hU))
  let A : Finset k := (Finset.range (S.card * Fintype.card σ + 1)).image fun x : ℕ => (x : k)
  have hA : A.card = S.card * Fintype.card σ + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  obtain ⟨y, hyA, hyB⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := B) (t := A) (by omega)
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hyA
  refine ⟨x, Nat.lt_succ_iff.mp (Finset.mem_range.mp hx), fun U hU h => hyB ?_⟩
  refine Finset.mem_biUnion.mpr ⟨U, hU, ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (hf0 U (hS U hU))]
  exact hf U (hS U hU) _ h

variable [IsAlgClosed k]

/-- The components of successive hyperplane sections have bounded degree and number. -/
theorem section'_components {D : ℕ} {p : Ideal (MvPolynomial σ k)} [hp : p.IsPrime] (hh : IsHom p)
    (hD : CutBy D p) (t : ℕ → σ → k) (m : ℕ) :
    (∀ q ∈ (section' p t m).minimalPrimes, CutBy (secDeg (Fintype.card σ) D m) q) ∧
      (section' p t m).minimalPrimes.ncard ≤ secNum (Fintype.card σ) D m := by
  classical
  induction m with
  | zero =>
    have : section' p t 0 = p := by simp [section']
    rw [this, Ideal.minimalPrimes_eq_subsingleton_self]
    refine ⟨?_, by simp [secNum]⟩
    rintro _ rfl
    exact hD
  | succ m ih =>
    set S := section' p t m
    have hS : IsHom S := section'_isHom hh t m
    have hstep (q' : Ideal (MvPolynomial σ k)) (hq' : q' ∈ (section' p t (m + 1)).minimalPrimes) :
        ∃ q ∈ S.minimalPrimes, q' = q ∨
          (lin (t m) ∉ q ∧ q' ∈ (q ⊔ Ideal.span {lin (t m)}).minimalPrimes) := by
      rw [section'_succ] at hq'
      have : q'.IsPrime := hq'.1.1
      obtain ⟨q, hq, hqq⟩ := Ideal.exists_minimalPrimes_le (le_sup_left.trans hq'.1.2)
      refine ⟨q, hq, ?_⟩
      by_cases h : lin (t m) ∈ q
      · refine .inl (le_antisymm (hq'.2 ⟨hq.1.1, sup_le hq.1.2 ?_⟩ hqq) hqq)
        rwa [Ideal.span_singleton_le_iff_mem]
      · refine .inr ⟨h, ⟨hq'.1.1, sup_le hqq (le_sup_right.trans hq'.1.2)⟩, fun a ha haq => ?_⟩
        exact hq'.2 ⟨ha.1, sup_le (hq.1.2.trans (le_sup_left.trans ha.2))
          (le_sup_right.trans ha.2)⟩ haq
    constructor
    · intro q' hq'
      obtain ⟨q, hq, rfl | ⟨-, h⟩⟩ := hstep q' hq'
      · exact (ih.1 _ hq).mono (le_max_left _ _)
      · exact ((ih.1 q hq).of_mem_minimalPrimes (hS.of_mem_minimalPrimes hq)
          (isHomogeneous_lin _) h).mono (le_max_right _ _)
    · let F (q : Ideal (MvPolynomial σ k)) : Finset (Ideal (MvPolynomial σ k)) :=
        insert q (if lin (t m) ∈ q then ∅ else
          (finite_minimalPrimes' (q ⊔ Ideal.span {lin (t m)})).toFinset)
      have hsub : (finite_minimalPrimes' (section' p t (m + 1))).toFinset ⊆
          (finite_minimalPrimes' S).toFinset.biUnion F := by
        intro q' hq'
        obtain ⟨q, hq, h⟩ := hstep q' ((Set.Finite.mem_toFinset _).mp hq')
        refine Finset.mem_biUnion.mpr ⟨q, (Set.Finite.mem_toFinset _).mpr hq, ?_⟩
        rcases h with rfl | ⟨h, h'⟩
        · exact Finset.mem_insert_self _ _
        · refine Finset.mem_insert_of_mem ?_
          rw [ite_eq_right h]
          exact (Set.Finite.mem_toFinset _).mpr h'
      have hF (q) (hq : q ∈ (finite_minimalPrimes' S).toFinset) :
          (F q).card ≤ numComp (Fintype.card σ) (secDeg (Fintype.card σ) D m) 1 + 1 := by
        have hq := (Set.Finite.mem_toFinset _).mp hq
        have : q.IsPrime := hq.1.1
        refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
        split_ifs with h
        · simp
        · rw [← Set.ncard_eq_toFinset_card _ (finite_minimalPrimes' _)]
          exact ncard_minimalPrimes_le (hS.of_mem_minimalPrimes hq) (ih.1 q hq)
            (isHomogeneous_lin _) h
      rw [Set.ncard_eq_toFinset_card _ (finite_minimalPrimes' _)]
      refine ((Finset.card_le_card hsub).trans (Finset.card_biUnion_le_card_mul _ _ _ hF)).trans ?_
      rw [← Set.ncard_eq_toFinset_card _ (finite_minimalPrimes' _)]
      exact Nat.mul_le_mul_right _ ih.2

/-- **Finite projections with bounded coefficients**, simultaneously for two cones. -/
theorem exists_bounded_forms [CharZero k] (σ : Type) [Fintype σ] (D M : ℕ) :
    ∃ B : ℕ, ∀ J : Bool → Ideal (MvPolynomial σ k), (∀ a, (J a).IsPrime) → (∀ a, IsHom (J a)) →
      (∀ a, CutBy D (J a)) → ∃ t : ℕ → σ → k, (∀ i j, ∃ x : ℕ, x ≤ B ∧ t i j = x) ∧
        ∀ m ≤ M, ∀ a, ∀ q ∈ (section' (J a) t m).minimalPrimes,
          (∀ j, X j ∈ q) ∨ (J a).height + m ≤ q.height := by
  classical
  set n := Fintype.card σ
  let N : ℕ := ∑ m ∈ Finset.range M, 2 * secNum n D m
  refine ⟨(N * n + 1) ^ n, fun J hJ hh hD => ?_⟩
  refine exists_forms_seq J {L | ∀ j, ∃ x : ℕ, x ≤ (N * n + 1) ^ n ∧ L j = x} M
    (fun t _ m hm => ?_) ⟨0, fun j => ⟨0, Nat.zero_le _, by simp⟩⟩
  let S : Finset (Submodule k (σ → k)) := Finset.univ.biUnion fun a =>
    ((finite_minimalPrimes' (section' (J a) t m)).toFinset.filter fun q => ¬ ∀ j, X j ∈ q).image
      linMem
  have hScard : S.card ≤ N := by
    have h1 : S.card ≤ (Finset.univ : Finset Bool).card * secNum n D m := by
      refine Finset.card_biUnion_le_card_mul _ _ _ fun a _ => ?_
      refine (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans ?_
      rw [← Set.ncard_eq_toFinset_card _ (finite_minimalPrimes' _)]
      have := hJ a
      exact (section'_components (hh a) (hD a) t m).2
    refine h1.trans ?_
    rw [Finset.card_univ, Fintype.card_bool]
    exact Finset.single_le_sum (f := fun m => 2 * secNum n D m) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr hm)
  obtain ⟨x, hx, hxS⟩ := exists_moment S (by
    intro U hU htop
    obtain ⟨a, -, hU⟩ := Finset.mem_biUnion.mp hU
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hU
    exact (Finset.mem_filter.mp hq).2 (X_mem_of_linMem_eq_top htop))
  refine ⟨_, fun j => ⟨x ^ (Fintype.equivFin σ j : ℕ), ?_, by push_cast; rfl⟩, fun a q hq => ?_⟩
  · have h1 : x ≤ N * n + 1 := (hx.trans (Nat.mul_le_mul_right _ hScard)).trans (Nat.le_succ _)
    exact (Nat.pow_le_pow_left h1 _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Fintype.equivFin σ j).2.le)
  · by_cases hX : ∀ j, X j ∈ q
    · exact .inl hX
    · refine .inr fun h => hxS (linMem q) ?_ (mem_linMem.mpr h)
      refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, Finset.mem_image_of_mem _ ?_⟩
      exact Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hq, hX⟩

end SectionConjecture.Phase2.MinimalProducts
