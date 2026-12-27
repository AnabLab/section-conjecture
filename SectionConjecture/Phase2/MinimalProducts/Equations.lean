import SectionConjecture.Phase2.MinimalProducts.Admissible
import SectionConjecture.Phase2.MinimalProducts.Basis
import SectionConjecture.Phase2.MinimalProducts.Gradient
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

omit [Fintype σ] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] in
/-- A family of elements of a homogeneous ideal cut out in degree `D` whose span contains the forms
of degree at most `D` in the ideal has the same zeros as the ideal. -/
theorem forall_eval_eq_zero_iff {D : ℕ} {p : Ideal (MvPolynomial σ k)} (hh : IsHom p)
    (hD : CutBy D p) {ι : Type} {f : ι → MvPolynomial σ k} (hfp : ∀ a, f a ∈ p)
    (hf : ∀ e ≤ D, ∀ P ∈ p, P.IsHomogeneous e → P ∈ Submodule.span k (Set.range f)) (v : σ → k) :
    (∀ a, eval v (f a) = 0) ↔ v ∈ zeroLocus k p := by
  refine ⟨fun hv => hD v fun P hP hd => ?_, fun hv a => hv _ (hfp a)⟩
  have h1 : Submodule.span k (Set.range f) ≤ LinearMap.ker (aeval (R := k) v).toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact hv a
  rw [← sum_homogeneousComponent P, map_sum]
  refine Finset.sum_eq_zero fun e he => ?_
  have he := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
  exact h1 (hf e (he.trans hd) _ (hh P hP e) (homogeneousComponent_isHomogeneous e P))

omit [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] [Fintype σ] in
/-- The minors of the gradients of forms of degree at most `D` are forms of bounded degree. -/
theorem exists_isHomogeneous_minor {D c : ℕ} {f : Fin c → MvPolynomial σ k}
    (hf : ∀ a, ∃ e ≤ D, (f a).IsHomogeneous e) (b : Fin c → σ) :
    ∃ e ≤ c * D, (Matrix.of fun i j => pderiv (b j) (f i)).det.IsHomogeneous e := by
  choose e he hfe using hf
  refine ⟨∑ i, (e i - 1), ?_, ?_⟩
  · refine (Finset.sum_le_card_nsmul _ _ D fun i _ => (Nat.sub_le _ _).trans (he i)).trans_eq ?_
    simp
  · rw [Matrix.det_apply]
    refine IsHomogeneous.sum _ _ _ fun τ _ => ?_
    have h1 : (∏ i, (Matrix.of fun i j => pderiv (b j) (f i)) (τ i) i).IsHomogeneous
        (∑ i, (e i - 1)) := by
      rw [← Equiv.sum_comp τ]
      exact IsHomogeneous.prod _ _ _ fun i _ => (hfe (τ i)).pderiv
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h
    · simpa [h] using h1
    · simpa [h] using h1.neg

/-- **Equations and smoothness of a minimal choice**, `prop:minimal-products` (2)
(`05-minimal.tex`, lines 141–144 and 205–222). Each factor is cut out by forms over `K i` of bounded
number and degree and of height `O(H i l)`, and eventually the rank of their gradients at the marked
point is the height of its ideal, that is, the marked points are smooth.

The forms of bounded degree in the ideal of a factor are spanned by forms over `K i` of height
`O(H i l)`, by `lemma:height-kernel` applied to the dense set of small points
(`exists_small_forms`). In degrees up to the degree bound they cut out the factor. Monic relations
of least degree over a finite linear projection are forms of bounded degree in the ideal with
independent gradients at a general point, so some Jacobian minor of the equations of size the
height does not lie in the ideal (`exists_minor_notMem`). It is a form of bounded degree over
`K i`, so by the cut exclusion it does not vanish at the marked points eventually. The rank at a
zero of the ideal is never larger than the height (`finrank_gradients_le`). -/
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
  classical
  obtain ⟨D₀, hD₀⟩ := A.cutBy
  obtain ⟨Cs, hCs⟩ := A.small
  set n := Fintype.card σ
  set D := max D₀ (relDeg n D₀)
  obtain ⟨m, C, hf⟩ := exists_small_forms (k := k) σ D Cs
  choose f h1 h2 h3 h4 h5 using fun i l =>
    hf (A.K i) (A.p i l) (H i l) (hH i l) (A.stable i l) (hCs i l)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hA (n * D) 1)
  refine ⟨N, m, f, h1, ⟨D, h2⟩, ⟨C, h4⟩, fun i l => ?_, fun i hi l => ?_⟩
  · exact forall_eval_eq_zero_iff (A.hom i l) (hD₀ i l) (h3 i l)
      fun e he => h5 i l e (he.trans (le_max_left _ _))
  have hp := A.prime i l
  refine le_antisymm (finrank_gradients_le (hc i l) (h3 i l) (A.mem i l)) ?_
  obtain ⟨a, b, hab⟩ := exists_minor_notMem (A.hom i l) (hD₀ i l) ⟨_, A.mem i l, hy0 i l⟩ (hc i l)
    fun e he => h5 i l e (he.trans (le_max_right _ _))
  refine le_finrank_of_minor_ne_zero a b fun h0 => hab ?_
  -- the minor is a form of bounded degree over `K i`
  obtain ⟨e, he, hhom⟩ := exists_isHomogeneous_minor (fun s => h2 i l (a s)) b
  have hcn : c l ≤ n := by
    have := Admissible.height_toNat_le (A.p i l)
    rwa [hc, ENat.toNat_natCast] at this
  choose Q hQ using fun s => h1 i l (a s)
  refine hN i hi l ⊥ inferInstance IntermediateField.finrank_bot.le e
    (he.trans (Nat.mul_le_mul_right _ hcn)) _ hhom
    ⟨map (algebraMap (A.K i) (⊥ : IntermediateField (A.K i) k))
      (Matrix.of fun s j => pderiv (b j) (Q s)).det, ?_⟩ ?_
  · rw [MvPolynomial.map_map]
    change MvPolynomial.map (A.K i).val.toRingHom _ = _
    rw [RingHom.map_det]
    congr 1
    ext1 s j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    rw [← pderiv_map, hQ]
  · rw [RingHom.map_det]
    exact h0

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
