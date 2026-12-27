import SectionConjecture.Masser.S8.Core.Heights
import SectionConjecture.Phase2.MinimalProducts.Fixed

/-!
# Small hypersurfaces through a marked point

`lemma:height-kernel` applied to the conjugates of a marked point, as in the proof of
`prop:minimal-products` (1) in §5 of *The Abelian Zilber–Pink Conjecture* (24 September 2026,
`05-minimal.tex`, lines 154–159; see also the example in lines 50–54): a form of degree `e` over a
field `L` which vanishes at a point `y` of height `O(H)` but does not lie in an ideal `p` can be
replaced by one over `L` with the same
properties and coefficients of height `O(H)`. The forms of degree `e` vanishing at the conjugates
of `y` over `L` have a small spanning family over `L` (`exists_small_solutions`), and one of its
elements is not in `p`.
-/

open MvPolynomial OAI.NumberTheory.Transcendence Arith

namespace SectionConjecture.Phase2.MinimalProducts

variable {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k] {σ : Type} [Fintype σ]

/-- The monomials of degree `e` at a point. -/
noncomputable def monos [DecidableEq σ] (e : ℕ) (z : σ → k) : expo (σ := σ) e → k :=
  fun a => ∏ j, z j ^ a.1 j

/-- The height of the monomials of degree `e` at a point is at most a multiple of its height. -/
theorem projectiveHeight_monos_le [DecidableEq σ] (e : ℕ) (z : σ → k) :
    projectiveHeight (monos e z) ≤ (Fintype.card (expo (σ := σ) e) * e : ℕ) *
      projectiveHeight z := by
  obtain ⟨c, hc, hcz⟩ : ∃ c : k, c ≠ 0 ∧ affineHeight (c • z) ≤ projectiveHeight z := by
    by_cases hz : z = 0
    · exact ⟨1, one_ne_zero, by simp [hz]⟩
    · obtain ⟨c, hc, h⟩ := exists_smul_affineHeight hz
      exact ⟨c, hc, h.le⟩
  have h1 : monos e (c • z) = fun a => c ^ e * monos e z a := by
    funext a
    have ha := mem_expo.mp a.2
    simp only [monos, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, ha]
  have h2 : projectiveHeight (monos e z) = projectiveHeight (monos e (c • z)) := by
    rw [h1, projectiveHeight_mul (Set.finite_range _) (pow_ne_zero _ hc)]
  rw [h2]
  refine (projectiveHeight_le_affineHeight _).trans ((affineHeight_le_sum _).trans ?_)
  have h3 : ∀ a : expo (σ := σ) e,
      height (monos e (c • z) a) ≤ e * projectiveHeight z := by
    have hm := SectionConjecture.Masser.affineHeight_monomials_le (c • z) e
      (fun a : expo (σ := σ) e => a.1) (fun a => by
        rw [Finsupp.degree_eq_sum, mem_expo.mp a.2])
    exact fun a => (height_le_affineHeight (Set.finite_range _) a).trans
      (hm.trans (mul_le_mul_of_nonneg_left hcz (Nat.cast_nonneg _)))
  refine (Finset.sum_le_card_nsmul _ _ _ fun a _ => h3 a).trans_eq ?_
  simp only [nsmul_eq_mul, Finset.card_univ]
  push_cast
  ring

/-- The form with a given vector of coefficients of the monomials of degree `e`. -/
noncomputable def formOf [DecidableEq σ] (e : ℕ) : (expo (σ := σ) e → k) →ₗ[k] MvPolynomial σ k :=
  ∑ a : expo (σ := σ) e, (monomial a.1 : k →ₗ[k] MvPolynomial σ k) ∘ₗ LinearMap.proj a

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- The form with coefficient vector `c` is the sum of its degree-`e` monomials with coefficients
`c`. -/
theorem formOf_apply [DecidableEq σ] (e : ℕ) (c : expo (σ := σ) e → k) :
    formOf e c = ∑ a, monomial a.1 (c a) := by
  simp [formOf]

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- The form associated to a coefficient vector indexed by `expo e` is homogeneous of degree `e`. -/
theorem formOf_isHomogeneous [DecidableEq σ] (e : ℕ) (c : expo (σ := σ) e → k) :
    (formOf e c).IsHomogeneous e := by
  rw [formOf_apply]
  refine IsHomogeneous.sum _ _ _ fun a _ => isHomogeneous_monomial _ ?_
  rw [Finsupp.degree_eq_sum, mem_expo.mp a.2]

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- The value of a form is the scalar product of its coefficient vector with the degree-`e`
monomial vector at that point. -/
theorem eval_formOf [DecidableEq σ] (e : ℕ) (c : expo (σ := σ) e → k) (z : σ → k) :
    eval z (formOf e c) = ∑ a, monos e z a * c a := by
  rw [formOf_apply, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [eval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, mul_comm]
  rfl

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- A homogeneous polynomial of degree `e` is recovered from its coefficients indexed by
`expo e`. -/
theorem formOf_coeff [DecidableEq σ] {e : ℕ} {P : MvPolynomial σ k} (hP : P.IsHomogeneous e) :
    formOf e (fun a => coeff a.1 P) = P := by
  rw [formOf_apply]
  conv_rhs => rw [as_sum P]
  refine (Finset.sum_coe_sort (expo e) fun a => monomial a (coeff a P)).trans ?_
  exact (Finset.sum_subset (support_subset_expo hP) fun a _ ha => by
    simp [notMem_support_iff.mp ha]).symm

variable [IsAlgClosed k]

/-- **A small hypersurface through a marked point** (`lemma:height-kernel`, `05-minimal.tex`,
lines 24–48, 50–54 and 154–159). -/
theorem exists_small_cut (σ : Type) [Fintype σ] (e : ℕ) (Cy : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (K : IntermediateField ℚ k) (L : IntermediateField K k) (y : σ → k) (H : ℝ), 1 ≤ H →
      projectiveHeight y ≤ Cy * H → ∀ (p : Ideal (MvPolynomial σ k)) (P : MvPolynomial σ k),
        P.IsHomogeneous e → (∃ Q : MvPolynomial σ L, map L.val.toRingHom Q = P) →
          eval y P = 0 → P ∉ p →
            ∃ P' : MvPolynomial σ k, P'.IsHomogeneous e ∧
              (∃ Q : MvPolynomial σ L, map L.val.toRingHom Q = P') ∧ eval y P' = 0 ∧ P' ∉ p ∧
                affineHeight P'.coeff ≤ C * H := by
  classical
  set ι := expo (σ := σ) e
  set I := Fintype.card ι
  set CV : ℝ := ((I * e : ℕ) : ℝ)
  have hI : 0 ≤ Real.log (I.factorial) := Real.log_natCast_nonneg _
  refine ⟨I * (Real.log I.factorial + I * (CV * max Cy 0)), by positivity, ?_⟩
  intro K L y H hH hy p P hP ⟨Q, hQ⟩ hPy hPp
  have : Algebra.IsAlgebraic K k := Algebra.IsAlgebraic.tower_top (K := ℚ) _
  have : IsAlgClosure K k := ⟨inferInstance, inferInstance⟩
  have : IsGalois K k := {}
  have hfix (τ : k ≃ₐ[K] k) (hτ : τ ∈ L.fixingSubgroup) (x : k) (hx : x ∈ L) : τ x = x :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).mp hτ x hx
  let R : Set (ι → k) := {x | ∃ τ ∈ L.fixingSubgroup, x = monos e fun j => τ (y j)}
  set T := CV * (Cy * H)
  have hyH : 0 ≤ Cy * H := (projectiveHeight_nonneg _).trans hy
  have hT0 : 0 ≤ T := by positivity
  have hR (x : ι → k) (hx : x ∈ R) : projectiveHeight x ≤ T := by
    obtain ⟨τ, -, rfl⟩ := hx
    refine (projectiveHeight_monos_le e _).trans ?_
    rw [projectiveHeight_map τ y]
    exact mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg _)
  obtain ⟨w, hw1, hw2, hw3, hw4⟩ := exists_small_solutions R hT0 hR
  -- the coefficients of `P` solve the system
  have hPmap (τ : k ≃ₐ[K] k) (hτ : τ ∈ L.fixingSubgroup) : map (τ : k →+* k) P = P := by
    have hc : (τ : k →+* k).comp L.val.toRingHom = L.val.toRingHom :=
      RingHom.ext fun x : L => hfix τ hτ _ x.2
    rw [← hQ, map_map, hc]
  have hPW : ∀ x ∈ R, ∑ a, x a * coeff a.1 P = 0 := by
    rintro _ ⟨τ, hτ, rfl⟩
    rw [← eval_formOf, formOf_coeff hP]
    have h1 : eval (fun j => τ (y j)) P = τ (eval y P) := by
      conv_lhs => rw [← hPmap τ hτ]
      rw [eval_map]
      change _ = (τ : k →+* k) (eval₂ (RingHom.id k) y P)
      rw [eval₂_comp_left, RingHom.comp_id]
      rfl
    rw [h1, hPy, map_zero]
  -- some element of the small basis is not in `p`
  obtain ⟨b, hb⟩ : ∃ b, formOf e (w b) ∉ p := by
    by_contra! h
    have h1 := hw2 _ hPW
    refine hPp ?_
    rw [← formOf_coeff hP]
    have key : ∀ c ∈ Submodule.span k (Set.range w), formOf e c ∈ p := by
      intro c hc
      induction hc using Submodule.span_induction with
      | mem c hc => obtain ⟨b, rfl⟩ := hc; exact h b
      | zero => simp
      | add a c _ _ ha hc => rw [map_add]; exact p.add_mem ha hc
      | smul s c _ hc =>
        rw [map_smul, smul_eq_C_mul]
        exact p.mul_mem_left _ hc
    exact key _ h1
  -- its entries lie in `L`
  have hwL (a : ι) : w b a ∈ L := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup L]
    intro ⟨τ, hτ⟩
    refine hw4 (τ : k →+* k) (fun c hc => ?_) b a
    rintro _ ⟨τ₁, hτ₁, rfl⟩
    have h1 := hc _ ⟨τ⁻¹ * τ₁, L.fixingSubgroup.mul_mem (L.fixingSubgroup.inv_mem hτ) hτ₁, rfl⟩
    have h2 := congrArg τ h1
    rw [map_zero, map_sum] at h2
    refine (Finset.sum_congr rfl fun a _ => ?_).trans h2
    rw [map_mul]
    congr 1
    simp only [monos, map_prod, map_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 1
    rw [AlgEquiv.mul_apply, ← AlgEquiv.mul_apply τ, mul_inv_cancel, AlgEquiv.one_apply]
  refine ⟨formOf e (w b), formOf_isHomogeneous e _, ⟨∑ a, monomial a.1 ⟨w b a, hwL a⟩, ?_⟩,
    ?_, hb, ?_⟩
  · rw [map_sum, formOf_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_monomial]
    rfl
  · rw [eval_formOf]
    have := hw1 b _ ⟨1, L.fixingSubgroup.one_mem, rfl⟩
    simpa using this
  · -- the height of the coefficients
    let z : Option ι → k := fun o => o.elim 0 (w b)
    have h1 : affineHeight (formOf e (w b)).coeff ≤ affineHeight z := by
      refine (affineHeight_le_sum_of_cover (y := fun _ : Unit => z) (s := {()})
        (fun _ _ => Set.finite_range _) fun m => ⟨(), Finset.mem_singleton_self _, ?_⟩).trans
        (by simp)
      rw [formOf_apply]
      simp only [MvPolynomial.coeff_sum, coeff_monomial]
      by_cases hm : m ∈ expo (σ := σ) e
      · refine ⟨some ⟨m, hm⟩, ?_⟩
        rw [Finset.sum_eq_single ⟨m, hm⟩]
        · simp [z]
        · intro a _ ha
          exact ite_eq_right fun h => ha (Subtype.ext h)
        · exact fun h => absurd (Finset.mem_univ _) h
      · refine ⟨none, ?_⟩
        refine (Finset.sum_eq_zero fun a _ => ?_).symm
        split_ifs with h
        · exact absurd (h ▸ a.2) hm
        · rfl
    have h2 : affineHeight z ≤ I * (Real.log I.factorial + I * T) := by
      refine (affineHeight_le_sum z).trans ?_
      rw [Fintype.sum_option]
      simp only [z, Option.elim_none, Option.elim_some, height_zero, zero_add]
      refine (Finset.sum_le_card_nsmul _ _ _ fun a _ =>
        (height_le_affineHeight (Set.finite_range _) a).trans (hw3 b)).trans_eq ?_
      simp [I, ι]
      ring
    refine h1.trans (h2.trans ?_)
    have h3 : T ≤ CV * max Cy 0 * H := by
      simp only [T]
      have : Cy * H ≤ max Cy 0 * H := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
      have : 0 ≤ CV := Nat.cast_nonneg _
      nlinarith
    have h4 : Real.log I.factorial ≤ Real.log I.factorial * H := le_mul_of_one_le_right hI hH
    have h5 : (0 : ℝ) ≤ I := Nat.cast_nonneg _
    calc (I : ℝ) * (Real.log I.factorial + I * T)
        ≤ I * (Real.log I.factorial * H + I * (CV * max Cy 0 * H)) :=
          mul_le_mul_of_nonneg_left (add_le_add h4 (mul_le_mul_of_nonneg_left h3 h5)) h5
      _ = I * (Real.log I.factorial + I * (CV * max Cy 0)) * H := by ring

end SectionConjecture.Phase2.MinimalProducts
