import SectionConjecture.Phase2.MinimalProducts.SmallComponent

/-!
# The parents are admissible

A fixed homogeneous prime ideal is cut out in bounded degree, is defined over a number field, and
the points of bounded height are dense in its zero locus (§5 of *The Abelian Zilber–Pink
Conjecture* (24 September 2026), `05-minimal.tex`, lines 117–122): over a general tuple of roots
of unity of a finite linear projection, the coordinates are roots of fixed relations.
-/

open MvPolynomial OAI.NumberTheory.Transcendence Arith

namespace SectionConjecture.Phase2.MinimalProducts

open FiniteProjection

variable {k σ : Type} [Field k] [Fintype σ]

omit [Fintype σ] in
/-- An ideal of polynomials is cut out by its elements of bounded degree. -/
theorem exists_cutBy [Finite σ] (p : Ideal (MvPolynomial σ k)) : ∃ D : ℕ, CutBy D p := by
  classical
  obtain ⟨S, hS⟩ := (IsNoetherian.noetherian p : p.FG)
  refine ⟨S.sup totalDegree, fun v hv => ?_⟩
  have h (g : MvPolynomial σ k) (hg : g ∈ S) : eval v g = 0 :=
    hv g (hS ▸ Submodule.subset_span hg) (Finset.le_sup hg)
  intro P hP
  rw [← hS] at hP
  change eval v P = 0
  induction hP using Submodule.span_induction with
  | mem g hg => exact h g hg
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | smul a b _ hb => simp [hb]

/-- **Fields of definition**: finitely many ideals are stable under the automorphisms of `k` over a
number field containing `K₀`, generated over `K₀` by the coefficients of generators. -/
theorem exists_isStable [CharZero k] [Algebra.IsAlgebraic ℚ k] {t : ℕ}
    (K₀ : IntermediateField ℚ k) [FiniteDimensional ℚ K₀]
    (p : Fin t → Ideal (MvPolynomial σ k)) :
    ∃ K : IntermediateField ℚ k, K₀ ≤ K ∧ FiniteDimensional ℚ K ∧ ∀ l, IsStable K (p l) := by
  classical
  have hfg (l : Fin t) := (IsNoetherian.noetherian (p l) : (p l).FG)
  choose S hS using hfg
  let A : Finset k := Finset.univ.biUnion fun l => (S l).biUnion coeffs
  let K := K₀ ⊔ IntermediateField.adjoin ℚ (A : Set k)
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (A : Set k)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  refine ⟨K, le_sup_left, inferInstance, fun l τ P hP => ?_⟩
  have hg (g : MvPolynomial σ k) (hg : g ∈ S l) : map (τ : k →+* k) g = g := by
    ext m
    rw [coeff_map]
    by_cases h0 : coeff m g = 0
    · simp [h0]
    have hA : coeff m g ∈ K := (le_sup_right : IntermediateField.adjoin ℚ (A : Set k) ≤ K)
      (IntermediateField.subset_adjoin ℚ _
      (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨g, hg, mem_coeffs_iff.mpr ⟨m, mem_support_iff.mpr h0, rfl⟩⟩⟩)))
    exact τ.commutes ⟨_, hA⟩
  rw [← hS l] at hP ⊢
  induction hP using Submodule.span_induction with
  | mem g hg' => rw [hg g hg']; exact Submodule.subset_span hg'
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul a b _ hb =>
    rw [smul_eq_mul, map_mul]
    exact Ideal.mul_mem_left _ _ hb

variable [IsAlgClosed k] [CharZero k] [Algebra.IsAlgebraic ℚ k]

/-- **Small points on a fixed variety** (`05-minimal.tex`, lines 117–122): the points of bounded
height are dense in the zero locus of a homogeneous prime ideal with a nonzero zero. -/
theorem exists_small_of_fixed {p : Ideal (MvPolynomial σ k)} [hp : p.IsPrime] (hh : IsHom p)
    (hne : ∃ v ∈ zeroLocus k p, v ≠ 0) : ∃ T : ℝ, 0 ≤ T ∧ Small p T := by
  classical
  set n := Fintype.card σ
  obtain ⟨D, hD⟩ := exists_cutBy p
  obtain ⟨d, hd⟩ := exists_height_add_one hh hne
  have hd' : p.height + (d + 1 : ℕ) = n := by rw [← hd]; push_cast; ring
  have hdn : d + 1 ≤ n := by
    have h1 : p.height ≠ ⊤ := Ideal.height_ne_top_of_isPrime
    have h := hd'
    rw [← ENat.natCast_toNat h1] at h
    have : p.height.toNat + (d + 1) = n := by exact_mod_cast h
    omega
  obtain ⟨B, hB⟩ := exists_bounded_forms (k := k) σ D n
  obtain ⟨t, -, ht⟩ := hB (fun _ => p) (fun _ => hp) (fun _ => hh) (fun _ => hD)
  let τ : Fin (d + 1) → σ → k := fun i => t i
  have hτ : NoZero p τ := by
    intro v hv hvt
    refine noZero_of_section hh (m := d + 1) (fun q hq => ?_) hv fun i hi => hvt ⟨i, hi⟩
    refine (ht (d + 1) hdn true q hq).imp id fun h => ?_
    rw [← hd']
    simpa using h
  have hc (j : σ) : ∃ (N : ℕ) (c : relIdx (d + 1) 1 N → k),
      X j ∈ p ∨ (comb τ (X j) c ∈ p ∧ ∃ x, x.1.1 = N ∧ c x ≠ 0) := by
    by_cases hXj : X j ∈ p
    · exact ⟨0, 0, .inl hXj⟩
    obtain ⟨N, -, c, hcp, hlead, -⟩ := exists_relation_comb hh hD hd' (Nat.succ_pos _) hτ
      (isHomogeneous_X k j) hXj
    exact ⟨N, c, .inr ⟨hcp, hlead⟩⟩
  choose N c hc using hc
  have h3 := fun N => exists_height_of_relation k (d + 1) 1 N
  choose C3 hC3 h3 using h3
  let A (j : σ) : ℝ := max 1 (affineHeight (c j))
  have hA (j : σ) : 1 ≤ A j := le_max_left _ _
  refine ⟨∑ j, C3 (N j) * A j, Finset.sum_nonneg fun j _ =>
    mul_nonneg (hC3 _) (by linarith [hA j]), ?_⟩
  intro n' G hG hGp
  obtain ⟨R, hR, hRv⟩ := exists_point_over hh hd' hτ hGp
  obtain ⟨μ, hμ, hμR⟩ := exists_unity_eval_ne_zero hR
  obtain ⟨v, hv, hvμ, hvG⟩ := hRv μ hμR
  have hv0 : v ≠ 0 := by
    rintro rfl
    obtain ⟨m', hm', hm1⟩ := hμ 0
    have := hvμ 0
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at this
    rw [← this, zero_pow hm'.ne'] at hm1
    exact zero_ne_one hm1
  refine ⟨v, hv, hv0, hvG, ?_⟩
  refine (projectiveHeight_le_affineHeight _).trans ((affineHeight_le_sum _).trans ?_)
  refine Finset.sum_le_sum fun j _ => ?_
  rcases hc j with hXj | ⟨hcp, hlead⟩
  · have : v j = 0 := by simpa using hv _ hXj
    rw [this, height_zero]
    exact mul_nonneg (hC3 _) (by linarith [hA j])
  refine h3 (N j) (c j) (fun i => ∑ j', τ i j' * v j') (A j) (hA j) (le_max_right _ _)
    (fun i => ?_) hlead (v j) ?_
  · rw [hvμ i, height_unity (hμ i)]
    linarith [hA j]
  · have : eval v (comb τ (X j) (c j)) = 0 := hv _ hcp
    rw [eval_comb] at this
    refine (Finset.sum_congr rfl fun x _ => ?_).trans this
    rw [eval_mon, eval_X]

end SectionConjecture.Phase2.MinimalProducts
