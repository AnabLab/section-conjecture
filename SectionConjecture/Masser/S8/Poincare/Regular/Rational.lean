import SectionConjecture.Masser.S8.Poincare.Regular.Galois

/-!
# S8b (v). Regularity of the Poincaré projections: rationality at a point

If the ratios of the coordinates of `y` lie in the field generated over `ℚ̄` by those of
`x`, then `y` is the value at `x` of a tuple of forms with algebraic coefficients
(`exists_forms_of_ratios_subset`): write each ratio of `y` as a quotient of polynomials over
`ℚ̄` in the affine coordinates `x_i / x_{i₀}`, clear denominators and homogenize with respect
to `x_{i₀}`. Applied to the projection (`ratios_proj_subset`) this gives such a tuple for
`f x` at every point `x` (`exists_forms_proj`).
-/

open scoped SectionConjecture.Masser.PS SectionConjecture.Masser.Hilbert

open MvPolynomial OAI.NumberTheory.ShaFiniteness

namespace SectionConjecture.Masser.S8b

noncomputable section

variable {σ τ : Type}

/-! ## Homogenization -/

/-- Homogenization of `p` to degree `D` with respect to the variable `i₀`. -/
def homogenize (i₀ : σ) (D : ℕ) (p : MvPolynomial σ ℂ) : MvPolynomial σ ℂ :=
  ∑ m ∈ p.support, monomial m (p.coeff m) * X i₀ ^ (D - m.degree)

theorem isHomogeneous_homogenize (i₀ : σ) {D : ℕ} {p : MvPolynomial σ ℂ}
    (hD : p.totalDegree ≤ D) : (homogenize i₀ D p).IsHomogeneous D := by
  refine IsHomogeneous.sum _ _ _ fun m hm => ?_
  have hm' : m.degree ≤ p.totalDegree := by
    simpa [Finsupp.degree_apply, Finsupp.sum] using le_totalDegree hm
  have := (isHomogeneous_monomial (p.coeff m) (n := m.degree) rfl).mul
    ((isHomogeneous_X ℂ i₀).pow (D - m.degree))
  convert this using 1
  omega

theorem coeff_homogenize_mem (i₀ : σ) (D : ℕ) {p : MvPolynomial σ ℂ}
    (hp : ∀ m, p.coeff m ∈ alg) (m : σ →₀ ℕ) : (homogenize i₀ D p).coeff m ∈ alg := by
  classical
  simp only [homogenize, coeff_sum]
  refine sum_mem fun m' _ => ?_
  rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one, coeff_monomial]
  split_ifs
  · exact hp m'
  · exact zero_mem _

theorem prod_div_pow (m : σ →₀ ℕ) (u : σ → ℂ) (t : ℂ) :
    (m.prod fun i e => (u i / t) ^ e) = (m.prod fun i e => u i ^ e) / t ^ m.degree := by
  simp only [Finsupp.prod, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum,
    Finsupp.degree_apply]

theorem eval_homogenize (i₀ : σ) {D : ℕ} {p : MvPolynomial σ ℂ} (hD : p.totalDegree ≤ D)
    {u : σ → ℂ} (hu : u i₀ ≠ 0) :
    eval u (homogenize i₀ D p) = u i₀ ^ D * eval (fun i => u i / u i₀) p := by
  rw [homogenize, map_sum, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' : m.degree ≤ p.totalDegree := by
    simpa [Finsupp.degree_apply, Finsupp.sum] using le_totalDegree hm
  rw [map_mul, eval_monomial, map_pow, eval_X]
  change _ = u i₀ ^ D * (p.coeff m * ∏ i ∈ m.support, (u i / u i₀) ^ m i)
  rw [show (∏ i ∈ m.support, (u i / u i₀) ^ m i) = m.prod fun i e => (u i / u i₀) ^ e
    from rfl, prod_div_pow]
  have hD' : D = (D - m.degree) + m.degree := by omega
  conv_rhs => rw [hD', pow_add]
  field_simp

/-! ## Rationality -/

theorem isAlgebraic_of_mem_alg {a : ℂ} (h : a ∈ alg) : IsAlgebraic ℚ a :=
  mem_algebraicClosure_iff.mp h

/-- A point whose ratios lie in `ℚ̄(x)` is the value at `x` of forms over `ℚ̄`. -/
theorem exists_forms_of_ratios_subset [Fintype τ] {x : PS σ} {y : PS τ}
    (h : PS.ratios y ⊆ IntermediateField.adjoin ℚ ((alg : Set ℂ) ∪ PS.ratios x)) :
    ∃ (D : ℕ) (P : τ → MvPolynomial σ ℂ), 1 ≤ D ∧ (∀ k m, IsAlgebraic ℚ ((P k).coeff m)) ∧
      (∀ k, (P k).IsHomogeneous D) ∧
      ∃ hP : (fun k => eval x.rep (P k)) ≠ 0, PS.mk _ hP = y := by
  classical
  set u := x.rep
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp x.rep_ne_zero
  replace hi₀ : u i₀ ≠ 0 := hi₀
  set r : σ → ℂ := fun i => u i / u i₀
  set w := y.rep
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp y.rep_ne_zero
  replace hk₀ : w k₀ ≠ 0 := hk₀
  -- the field `ℚ̄(x)` is generated over `ℚ̄` by the affine coordinates `r`
  have hle : IntermediateField.adjoin ℚ ((alg : Set ℂ) ∪ PS.ratios x) ≤
      (IntermediateField.adjoin alg (Set.range r)).restrictScalars ℚ := by
    rw [IntermediateField.restrictScalars_adjoin]
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro z (hz | ⟨i, j, hj, rfl⟩)
    · exact IntermediateField.subset_adjoin ℚ _ (Or.inl hz)
    · have e : u i / u j = r i / r j := by
        simp only [r]
        rw [div_div_div_cancel_right₀ hi₀]
      rw [e]
      exact div_mem (IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨i, rfl⟩))
        (IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨j, rfl⟩))
  have hquot : ∀ k, ∃ A B : MvPolynomial σ alg, aeval r B ≠ 0 ∧
      aeval r A = w k / w k₀ * aeval r B := by
    intro k
    have hz : w k / w k₀ ∈ IntermediateField.adjoin alg (Set.range r) :=
      hle (h ⟨k, k₀, hk₀, rfl⟩)
    obtain ⟨A, B, hAB⟩ := (IntermediateField.mem_adjoin_range_iff alg r _).mp hz
    by_cases hB : aeval r B = 0
    · refine ⟨0, 1, by simp, ?_⟩
      rw [hAB, hB, div_zero, zero_mul, map_zero]
    · exact ⟨A, B, hB, by rw [hAB, div_mul_cancel₀ _ hB]⟩
  choose A B hB hAB using hquot
  set Q : τ → MvPolynomial σ alg := fun k => A k * ∏ l ∈ Finset.univ.erase k, B l
  set β : ℂ := ∏ l, aeval r (B l)
  have hβ : β ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ => hB l
  have hQ : ∀ k, aeval r (Q k) = w k / w k₀ * β := by
    intro k
    simp only [Q, β, map_mul, map_prod, hAB]
    rw [← Finset.mul_prod_erase Finset.univ (fun l => aeval r (B l)) (Finset.mem_univ k)]
    ring
  set C : τ → MvPolynomial σ ℂ := fun k => map (algebraMap alg ℂ) (Q k)
  have hC : ∀ k, eval r (C k) = aeval r (Q k) := fun k => by
    simp only [C, eval_map, aeval_def]
  set D := (Finset.univ.sup fun k => (C k).totalDegree) + 1
  have hD : ∀ k, (C k).totalDegree ≤ D := fun k =>
    (Finset.le_sup (f := fun k => (C k).totalDegree) (Finset.mem_univ k)).trans (by omega)
  set c : ℂ := u i₀ ^ D * β / w k₀
  have hc : c ≠ 0 := div_ne_zero (mul_ne_zero (pow_ne_zero _ hi₀) hβ) hk₀
  have hval : (fun k => eval u (homogenize i₀ D (C k))) = c • w := by
    funext k
    rw [eval_homogenize i₀ (hD k) hi₀, hC, hQ, Pi.smul_apply, smul_eq_mul]
    simp only [c]
    field_simp
  refine ⟨D, fun k => homogenize i₀ D (C k), by omega, fun k m => ?_, fun k =>
    isHomogeneous_homogenize i₀ (hD k), ?_⟩
  · refine isAlgebraic_of_mem_alg (coeff_homogenize_mem i₀ D (fun m' => ?_) m)
    simp only [C, coeff_map]
    exact ((Q k).coeff m').2
  · have hne : (fun k => eval u (homogenize i₀ D (C k))) ≠ 0 := by
      rw [hval]
      exact smul_ne_zero hc y.rep_ne_zero
    refine ⟨hne, ?_⟩
    conv_rhs => rw [← PS.mk_rep y]
    rw [PS.mk_eq_mk_iff]
    exact ⟨Units.mk0 c hc, by rw [hval]; rfl⟩

/-! ## The projection -/

section Projection

variable [Fintype σ] {E : ProjGroup σ} (hQ : E.IsDefinedOverQbar)
  {H K : AddSubgroup E.G} (hHc : IsClosed (E.ι '' H)) (hHi : IsIrreducible (E.ι '' H))
  (hKc : IsClosed (E.ι '' K)) (hKi : IsIrreducible (E.ι '' K))
  (hHQ : (E.restrict H hHc hHi).IsDefinedOverQbar)
  (hKQ : (E.restrict K hKc hKi).IsDefinedOverQbar)
  (hsup : H ⊔ K = ⊤) {n : ℕ} {f : E.G →+ H}
  (hf : ∀ h ∈ H, ∀ k ∈ K, (f (h + k) : E.G) = n • h)

include hQ hHQ hKQ hsup hf in
/-- At every point, the projection is given by forms with algebraic coefficients. -/
theorem exists_forms_proj (x : E.G) :
    ∃ (D : ℕ) (P : σ → MvPolynomial σ ℂ), 1 ≤ D ∧ (∀ k m, IsAlgebraic ℚ ((P k).coeff m)) ∧
      (∀ k, (P k).IsHomogeneous D) ∧
      ∃ hP : (fun k => eval (E.ι x).rep (P k)) ≠ 0, PS.mk _ hP = E.ι (f x : E.G) :=
  exists_forms_of_ratios_subset
    (ratios_proj_subset hQ hHc hHi hKc hKi hHQ hKQ hsup hf x)

end Projection

end

end SectionConjecture.Masser.S8b
