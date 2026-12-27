import SectionConjecture.Phase2.MinimalProducts.Admissible
import SectionConjecture.Phase2.MinimalProducts.Replace

/-!
# Small spanning families of forms of bounded degree in an ideal

Let `p` be a homogeneous ideal, stable under the automorphisms of `k` over a number field `K`, such
that the points of height `O(H)` are dense in its zero locus. The forms of a given degree in `p`
are the solutions of a linear system whose rows are the monomials at these points. By
`lemma:height-kernel` of §5 of *The Abelian Zilber–Pink Conjecture* (24 September 2026,
`05-minimal.tex`, lines 24–48) they are spanned by forms over `K` with coefficients of height
`O(H)`, as in the proof of `prop:minimal-products` (2) (`exists_small_forms`).
-/

open MvPolynomial OAI.NumberTheory.Transcendence Arith

namespace SectionConjecture.Phase2.MinimalProducts

variable {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]

/-- The height of the coefficients of a form is the height of its vector of coefficients. -/
theorem affineHeight_coeff_formOf_le {σ : Type} [Fintype σ] [DecidableEq σ] (e : ℕ)
    (w : expo (σ := σ) e → k) : affineHeight (formOf e w).coeff ≤ affineHeight w := by
  refine affineHeight_le_allow_zero (Set.finite_range _) fun m => ?_
  rw [formOf_apply]
  simp only [MvPolynomial.coeff_sum, coeff_monomial]
  by_cases hm : m ∈ expo (σ := σ) e
  · refine Set.mem_insert_of_mem _ ⟨⟨m, hm⟩, ?_⟩
    rw [Finset.sum_eq_single ⟨m, hm⟩]
    · simp
    · intro a _ ha
      exact ite_eq_right fun h => ha (Subtype.ext h)
    · exact fun h => absurd (Finset.mem_univ _) h
  · refine Set.mem_insert_iff.mpr (.inl (Finset.sum_eq_zero fun a _ => ?_))
    split_ifs with h
    · exact absurd (h ▸ a.2) hm
    · rfl

variable [IsAlgClosed k]

/-- **Small spanning families in one degree** (`lemma:height-kernel` for a dense set of small
points). -/
theorem exists_small_forms_degree (σ : Type) [Fintype σ] [DecidableEq σ] (e : ℕ) (Cs : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : IntermediateField ℚ k) (p : Ideal (MvPolynomial σ k)) (H : ℝ), 1 ≤ H →
      IsStable K p → Small p (Cs * H) →
        ∃ f : expo (σ := σ) e → MvPolynomial σ k,
          (∀ a, ∃ Q : MvPolynomial σ K, map K.val.toRingHom Q = f a) ∧
          (∀ a, (f a).IsHomogeneous e) ∧ (∀ a, f a ∈ p) ∧
          (∀ a, projectiveHeight (fun α => coeff α (f a)) ≤ C * H) ∧
          ∀ P ∈ p, P.IsHomogeneous e → P ∈ Submodule.span k (Set.range f) := by
  set ι := expo (σ := σ) e
  set I := Fintype.card ι
  set CV : ℝ := ((I * e : ℕ) : ℝ)
  have hI : 0 ≤ Real.log (I.factorial) := Real.log_natCast_nonneg _
  refine ⟨Real.log I.factorial + I * (CV * max Cs 0), by positivity, ?_⟩
  intro K p H hH hst hsm
  have : Algebra.IsAlgebraic K k := Algebra.IsAlgebraic.tower_top (K := ℚ) _
  have : IsAlgClosure K k := ⟨inferInstance, inferInstance⟩
  have : IsGalois K k := {}
  let R : Set (ι → k) := {x | ∃ v ∈ zeroLocus k p, projectiveHeight v ≤ Cs * H ∧ x = monos e v}
  have hR (x : ι → k) (hx : x ∈ R) : projectiveHeight x ≤ CV * max Cs 0 * H := by
    obtain ⟨v, -, hv, rfl⟩ := hx
    refine (projectiveHeight_monos_le e _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (hv.trans ?_) (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  -- the solutions are the forms in `p`
  have hsol (c : ι → k) : (∀ x ∈ R, ∑ a, x a * c a = 0) ↔ formOf e c ∈ p := by
    constructor
    · intro h
      by_contra hc
      obtain ⟨v, hv, -, hvc, hvT⟩ := hsm e _ (formOf_isHomogeneous e c) hc
      rw [eval_formOf] at hvc
      exact hvc (h _ ⟨v, hv, hvT, rfl⟩)
    · rintro h _ ⟨v, hv, -, rfl⟩
      rw [← eval_formOf]
      exact hv _ h
  obtain ⟨w, hw1, hw2, hw3, hw4⟩ :=
    exists_small_solutions R (T := CV * max Cs 0 * H) (by positivity) hR
  have hwK (b a : ι) : w b a ∈ K := by
    have h1 : w b a ∈ (⊥ : IntermediateField K k) := by
      rw [InfiniteGalois.mem_bot_iff_fixed]
      intro τ
      refine hw4 (τ : k →+* k) (fun c hc => ?_) b a
      rw [hsol] at hc
      refine (hsol _).mpr ?_
      have h2 : map (τ : k →+* k) (formOf e c) = formOf e fun a => (τ : k →+* k) (c a) := by
        simp only [formOf_apply, map_sum, map_monomial]
      exact h2 ▸ hst τ _ hc
    obtain ⟨x, hx⟩ := IntermediateField.mem_bot.mp h1
    exact hx ▸ x.2
  refine ⟨fun b => formOf e (w b), fun b => ⟨∑ a, monomial a.1 ⟨w b a, hwK b a⟩, ?_⟩,
    fun b => formOf_isHomogeneous e _, fun b => (hsol _).mp (hw1 b), fun b => ?_,
    fun P hP hPe => ?_⟩
  · refine Eq.trans ?_ (formOf_apply e (w b)).symm
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_monomial]
    rfl
  · refine (projectiveHeight_le_affineHeight _).trans
      ((affineHeight_coeff_formOf_le e _).trans ((hw3 b).trans ?_))
    rw [add_mul, mul_assoc (I : ℝ)]
    exact add_le_add (le_mul_of_one_le_right hI hH) le_rfl
  · rw [← formOf_coeff hPe] at hP ⊢
    have h1 := Submodule.mem_map_of_mem (f := formOf (k := k) (σ := σ) e) (hw2 _ ((hsol _).mpr hP))
    rwa [Submodule.map_span, ← Set.range_comp] at h1

/-- **Small spanning families in bounded degree.** The number of forms and the constant depend only
on the number of variables, the degree and the constant for the small points. -/
theorem exists_small_forms (σ : Type) [Fintype σ] (D : ℕ) (Cs : ℝ) :
    ∃ (m : ℕ) (C : ℝ), ∀ (K : IntermediateField ℚ k) (p : Ideal (MvPolynomial σ k)) (H : ℝ),
      1 ≤ H → IsStable K p → Small p (Cs * H) →
        ∃ f : Fin m → MvPolynomial σ k,
          (∀ a, ∃ Q : MvPolynomial σ K, map K.val.toRingHom Q = f a) ∧
          (∀ a, ∃ e ≤ D, (f a).IsHomogeneous e) ∧ (∀ a, f a ∈ p) ∧
          (∀ a, projectiveHeight (fun α => coeff α (f a)) ≤ C * H) ∧
          ∀ e ≤ D, ∀ P ∈ p, P.IsHomogeneous e → P ∈ Submodule.span k (Set.range f) := by
  classical
  choose C hC0 hC using exists_small_forms_degree (k := k) σ (Cs := Cs)
  let ε := Fintype.equivFin (Σ e : Fin (D + 1), expo (σ := σ) (e : ℕ))
  refine ⟨Fintype.card (Σ e : Fin (D + 1), expo (σ := σ) (e : ℕ)), ∑ e : Fin (D + 1), C e,
    fun K p H hH hst hsm => ?_⟩
  choose f h1 h2 h3 h4 h5 using fun e : ℕ => hC e K p H hH hst hsm
  refine ⟨fun a => f (ε.symm a).1 (ε.symm a).2, fun a => h1 _ _,
    fun a => ⟨_, Nat.lt_succ_iff.mp (ε.symm a).1.2, h2 _ _⟩, fun a => h3 _ _,
    fun a => (h4 _ _).trans (mul_le_mul_of_nonneg_right ?_ (by linarith)), fun e he P hP hPe => ?_⟩
  · exact Finset.single_le_sum (f := fun e : Fin (D + 1) => C e) (fun e _ => hC0 e)
      (Finset.mem_univ _)
  · refine Submodule.span_mono ?_ (h5 e P hP hPe)
    rintro _ ⟨a, rfl⟩
    exact ⟨ε ⟨⟨e, Nat.lt_succ_of_le he⟩, a⟩, congrArg
      (fun x : Σ e : Fin (D + 1), expo (σ := σ) (e : ℕ) => f x.1 x.2) (ε.symm_apply_apply _)⟩

end SectionConjecture.Phase2.MinimalProducts
