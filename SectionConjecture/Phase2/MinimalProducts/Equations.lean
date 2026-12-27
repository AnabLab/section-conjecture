import SectionConjecture.Phase2.MinimalProducts.Admissible
import SectionConjecture.Phase2.MinimalProducts.Northcott

/-!
# Equations of the minimal products, and Northcott's theorem

`prop:minimal-products` (2) and (3) of §5 of *The Abelian Zilber–Pink Conjecture* (24 September
2026, `05-minimal.tex`, lines 141–149 and 205–226), in homogeneous coordinates.
-/

open MvPolynomial Filter OAI.NumberTheory.Transcendence Arith

namespace SectionConjecture.Phase2.MinimalProducts

variable {k σ : Type} [Field k] [Fintype σ] [CharZero k] [IsAlgClosed k]
  [Algebra.IsAlgebraic ℚ k] {t : ℕ}

/-- **Equations and smoothness of a minimal choice**, `prop:minimal-products` (2)
(`05-minimal.tex`, lines 141–144 and 205–222). The forms of bounded degree in the ideal of a
factor have a basis over `K i` of height `O(H i l)`, by `lemma:height-kernel` applied to the dense
set of small points; in degrees up to the degree bound they cut out the factor. Eventually the
marked points are smooth: otherwise a Jacobian minor of these equations which does not vanish on
the factor would contradict the cut exclusion. At a smooth point `y i l ≠ 0` of the cone the
equations span the conormal space (`lemma:bounded-conormal`), whose dimension is the height of
the ideal. This needs further decomposition. -/
theorem exists_equations {y : ℕ → Fin t → σ → k} {H : ℕ → Fin t → ℝ} (hH : ∀ i l, 1 ≤ H i l)
    (hy0 : ∀ i l, y i l ≠ 0) {K₀ : IntermediateField ℚ k} {p₀ : Fin t → Ideal (MvPolynomial σ k)}
    (A : Admissible y H K₀ p₀) (hA : A.AvoidsCuts) (c : Fin t → ℕ)
    (hc : ∀ i l, (A.p i l).height = c l) :
    ∃ N m : ℕ, ∃ f : ℕ → Fin t → Fin m → MvPolynomial σ k,
      (∀ i l a, ∃ Q : MvPolynomial σ (A.K i), map (A.K i).val.toRingHom Q = f i l a) ∧
      (∃ D : ℕ, ∀ i l a, ∃ e ≤ D, (f i l a).IsHomogeneous e) ∧
      (∃ C : ℝ, ∀ i l a, projectiveHeight (fun α => coeff α (f i l a)) ≤ C * H i l) ∧
      (∀ i l (v : σ → k), (∀ a, eval v (f i l a) = 0) ↔ v ∈ zeroLocus k (A.p i l)) ∧
      ∀ i, N ≤ i → ∀ l, Module.finrank k (Submodule.span k (Set.range fun a j =>
        eval (y i l) (pderiv j (f i l a)))) = c l := by
  sorry

-- The proof does not need `k` to be algebraically closed, which the section assumes.
set_option linter.unusedSectionVars false in
/-- **Northcott's theorem for zero loci** (`05-minimal.tex`, lines 223–226). Forms of bounded
number and degree, defined over number fields of bounded degree and with bounded coefficient
height, have only finitely many common zero loci: after division by a nonzero coefficient, the
coefficients are algebraic numbers of bounded degree and height. -/
theorem finite_zeroLoci (m D B : ℕ) (C : ℝ) :
    {S : Set (σ → k) | ∃ K : IntermediateField ℚ k, FiniteDimensional ℚ K ∧
      Module.finrank ℚ K ≤ B ∧ ∃ f : Fin m → MvPolynomial σ k,
        (∀ a, ∃ Q : MvPolynomial σ K, map K.val.toRingHom Q = f a) ∧
        (∀ a, ∃ e ≤ D, (f a).IsHomogeneous e) ∧
        (∀ a, projectiveHeight (fun α => coeff α (f a)) ≤ C) ∧
        S = {v | ∀ a, eval v (f a) = 0}}.Finite := by
  obtain ⟨G, hG, h⟩ := exists_finite_smul_mem k σ D B C
  refine ((Set.Finite.pi' (ι := Fin m) fun _ => hG).image
    fun g => {v : σ → k | ∀ a, eval v (g a) = 0}).subset ?_
  rintro S ⟨K, hK, hKB, f, hfK, hfD, hfC, rfl⟩
  have hc (a : Fin m) : ∃ c : k, c ≠ 0 ∧ c • f a ∈ G := by
    obtain ⟨e, he, hfe⟩ := hfD a
    refine h K hKB (f a) (fun α => ?_) e he hfe (hfC a)
    obtain ⟨Q, hQ⟩ := hfK a
    rw [← hQ]
    exact (congrArg (· ∈ K) (coeff_map K.val.toRingHom Q α)).mpr (coeff α Q).2
  choose c hc0 hcG using hc
  refine ⟨fun a => c a • f a, hcG, ?_⟩
  ext v
  simp [smul_eval, hc0]

end SectionConjecture.Phase2.MinimalProducts
