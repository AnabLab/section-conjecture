import SectionConjecture.Phase2.MinimalProducts.Fixed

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
  sorry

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
