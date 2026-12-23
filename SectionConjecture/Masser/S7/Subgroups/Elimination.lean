import SectionConjecture.Masser.S0.Embedded
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The main theorem of elimination theory

For forms `f_i(x, y)`, homogeneous in `x`, the set of parameters `y` for which the `f_i(·, y)`
have a common nonzero zero is cut out by polynomials in `y`
(`MvPolynomial.exists_elim`); if the `f_i` are also homogeneous in `y`, this set is
Zariski closed in projective space (`Masser.PS.isClosed_elim`).

Proof: by the Nullstellensatz, the `f_i(·, y)` have no common nonzero zero if and only if
for some `N` every monomial of degree `N` lies in the ideal they generate, that is, if the
vectors `x^ν f_i(·, y)` span the forms of degree `N`. This is the nonvanishing of some
maximal minor of a matrix whose entries are polynomials in `y`.
-/

open MvPolynomial Finset

namespace SectionConjecture.Masser.Elim

section Span

variable {τ : Type*} {C ρ : Type*} [Fintype ρ] [DecidableEq ρ]

/-- A family of vectors in `ρ → ℂ` depending polynomially on `y` spans everything if and only if
some maximal minor does not vanish at `y`. -/
theorem exists_minors (A : C → ρ → MvPolynomial τ ℂ) :
    ∃ Q : Set (MvPolynomial τ ℂ), ∀ y : τ → ℂ,
      Submodule.span ℂ (Set.range fun c r => eval y (A c r)) = ⊤ ↔
        ∃ q ∈ Q, eval y q ≠ 0 := by
  refine ⟨Set.range fun g : ρ → C => (Matrix.of fun r r' => A (g r') r).det, fun y => ?_⟩
  set v : C → ρ → ℂ := fun c r => eval y (A c r)
  have hdet : ∀ g : ρ → C, eval y (Matrix.of fun r r' => A (g r') r).det =
      (Matrix.of fun r r' => v (g r') r).det := by
    intro g
    rw [RingHom.map_det]
    rfl
  constructor
  · intro h
    obtain ⟨s, hs, hspan, hli⟩ := exists_linearIndependent ℂ (Set.range v)
    have hspan' : Submodule.span ℂ s = ⊤ := hspan.trans h
    have hcard : Module.finrank ℂ (Submodule.span ℂ s) = Fintype.card ρ := by
      rw [hspan', finrank_top, Module.finrank_fintype_fun_eq_card]
    have hfin : s.Finite := hli.setFinite
    have := hfin.fintype
    have hcs : Fintype.card s = Fintype.card ρ := by
      rw [← hcard, finrank_span_set_eq_card hli, Set.toFinset_card]
    obtain ⟨e⟩ : Nonempty (ρ ≃ s) := Fintype.card_eq.mp hcs.symm
    have hpre : ∀ r, ∃ c, v c = (e r).1 := fun r => hs (e r).2
    choose g hg using hpre
    refine ⟨_, ⟨g, rfl⟩, ?_⟩
    rw [hdet]
    have hli' : LinearIndependent ℂ
        (fun r => Matrix.transpose (Matrix.of fun r r' => v (g r') r) r) := by
      have : (fun r => Matrix.transpose (Matrix.of fun r r' => v (g r') r) r) =
          fun r => ((e r : s) : ρ → ℂ) := by
        funext r
        ext r'
        simp [hg]
      rw [this]
      exact hli.comp _ e.injective
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_cols_iff_isUnit.mp hli')).ne_zero
  · rintro ⟨_, ⟨g, rfl⟩, hq⟩
    rcases isEmpty_or_nonempty ρ with hρ | hρ
    · exact Subsingleton.elim _ _
    rw [hdet] at hq
    have hu : IsUnit (Matrix.of fun r r' => v (g r') r) := (Matrix.isUnit_iff_isUnit_det _).mpr
      (Ne.isUnit hq)
    have hli := Matrix.linearIndependent_cols_iff_isUnit.mpr hu
    have htop : Submodule.span ℂ
        (Set.range fun r => Matrix.transpose (Matrix.of fun r r' => v (g r') r) r) =
        ⊤ := hli.span_eq_top_of_card_eq_finrank (by
          rw [Module.finrank_fintype_fun_eq_card])
    refine eq_top_iff.mpr (htop ▸ Submodule.span_mono ?_)
    rintro _ ⟨r, rfl⟩
    exact ⟨g r, by funext r'; simp⟩

end Span

section Null

variable {σ ι : Type*} [Fintype σ] [DecidableEq σ]

/-- Exponents of the monomials of degree `N`. -/
abbrev Mon (σ : Type*) [Fintype σ] [DecidableEq σ] (N : ℕ) : Finset (σ →₀ ℕ) :=
  finsuppAntidiag univ N

omit [Fintype σ] [DecidableEq σ] in
theorem weight_one_eq (μ : σ →₀ ℕ) : Finsupp.weight 1 μ = μ.degree := by
  rw [Finsupp.degree_eq_weight_one]
  rfl

theorem mem_Mon {N : ℕ} {μ : σ →₀ ℕ} : μ ∈ Mon σ N ↔ μ.degree = N := by
  rw [mem_finsuppAntidiag, Finsupp.degree_eq_sum]
  simp

theorem coeff_eq_zero_of_isHomogeneous {R : Type*} [CommSemiring R] {p : MvPolynomial σ R}
    {k N : ℕ} (hp : p.IsHomogeneous k) (hk : k ≠ N) {μ : σ →₀ ℕ} (hμ : μ ∈ Mon σ N) :
    p.coeff μ = 0 := by
  by_contra h
  have := hp h
  rw [weight_one_eq] at this
  exact hk (this.symm.trans (mem_Mon.mp hμ))

/-- The coefficient vectors, in degree `N`, of the products `x^ν g_i` with `|ν| = N - d_i`. -/
noncomputable def vecs (g : ι → MvPolynomial σ ℂ) (d : ι → ℕ) (N : ℕ) :
    (Σ i, Mon σ (N - d i)) → Mon σ N → ℂ :=
  fun c μ => (monomial c.2.1 1 * g c.1).coeff μ.1

/-- Coefficients in degree `N`. -/
noncomputable def coeffs (N : ℕ) : MvPolynomial σ ℂ →ₗ[ℂ] (Mon σ N → ℂ) :=
  LinearMap.pi fun μ => MvPolynomial.lcoeff ℂ μ.1

theorem coeffs_apply (N : ℕ) (p : MvPolynomial σ ℂ) (μ : Mon σ N) :
    coeffs N p μ = p.coeff μ.1 := rfl

omit [Fintype σ] [DecidableEq σ] in
theorem isHomogeneous_monomial_mul {g : MvPolynomial σ ℂ} {d : ℕ} (hg : g.IsHomogeneous d)
    (ν : σ →₀ ℕ) : (monomial ν (1 : ℂ) * g).IsHomogeneous (ν.degree + d) :=
  (isHomogeneous_monomial _ rfl).mul hg

/-- **Projective Nullstellensatz**, linear-algebra form. -/
theorem exists_span_eq_top_iff [Fintype ι] (g : ι → MvPolynomial σ ℂ) (d : ι → ℕ)
    (hg : ∀ i, (g i).IsHomogeneous (d i)) :
    (∃ N, Submodule.span ℂ (Set.range (vecs g d N)) = ⊤) ↔
      ∀ x : σ → ℂ, (∀ i, eval x (g i) = 0) → x = 0 := by
  constructor
  · rintro ⟨N, hN⟩ x hx
    by_contra hx0
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hx0
    simp only [Pi.zero_apply] at hj
    have hμ : Finsupp.single j N ∈ Mon σ N := by
      rw [mem_Mon, Finsupp.degree_single]
    have hmem : (Pi.single ⟨_, hμ⟩ 1 : Mon σ N → ℂ) ∈
        Submodule.span ℂ (Set.range (vecs g d N)) := hN ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
    set p : MvPolynomial σ ℂ := ∑ k, c k • (monomial k.2.1 1 * g k.1)
    have hq : homogeneousComponent N p = monomial (Finsupp.single j N) 1 := by
      ext ν
      rw [coeff_homogeneousComponent, coeff_monomial]
      by_cases hν : ν.degree = N
      · have hνm : ν ∈ Mon σ N := mem_Mon.mpr hν
        rw [ite_eq_left_of_eq_true _ _ (eq_true hν)]
        have := congrFun hc ⟨ν, hνm⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecs] at this
        simp only [p, coeff_sum, coeff_smul, smul_eq_mul]
        rw [this, Pi.single_apply]
        simp only [Subtype.ext_iff, eq_comm]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hν), ite_eq_right_of_eq_false]
        refine eq_false fun h => ?_
        subst h
        exact hν (Finsupp.degree_single _ _)
    have h0 : eval x (homogeneousComponent N p) = 0 := by
      simp only [p, map_sum, map_smul]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [homogeneousComponent_of_mem (isHomogeneous_monomial_mul (hg k.1) k.2.1)]
      split_ifs
      · simp [hx k.1]
      · simp
    rw [hq, ← X_pow_eq_monomial, map_pow, eval_X] at h0
    exact pow_ne_zero N hj h0
  · intro hx
    classical
    set I := Ideal.span (Set.range g)
    have hrad : ∀ j, X j ∈ I.radical := by
      intro j
      rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ),
        MvPolynomial.mem_vanishingIdeal_iff]
      intro x hxI
      have : x = 0 := hx x fun i => by
        have := hxI (g i) (Ideal.subset_span ⟨i, rfl⟩)
        exact this
      simp [this]
    choose m hm using hrad
    refine ⟨∑ j, m j + 1, ?_⟩
    set N := ∑ j, m j + 1
    rw [Submodule.eq_top_iff']
    intro v
    rw [pi_eq_sum_univ v]
    refine Submodule.sum_mem _ fun μ _ => Submodule.smul_mem _ _ ?_
    obtain ⟨μ, hμ⟩ := μ
    -- some exponent is large
    have hμs : ∑ j, μ j = N := by
      have := mem_Mon.mp hμ
      rwa [Finsupp.degree_eq_sum] at this
    obtain ⟨j, hj⟩ : ∃ j, m j ≤ μ j := by
      by_contra h
      push Not at h
      have : ∑ j, μ j ≤ ∑ j, m j := Finset.sum_le_sum fun j _ => (h j).le
      omega
    have hmon : monomial μ (1 : ℂ) ∈ I := by
      have : monomial μ (1 : ℂ) = X j ^ m j * monomial (μ - Finsupp.single j (m j)) 1 := by
        rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul,
          add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr hj)]
      rw [this]
      exact I.mul_mem_right _ (hm j)
    obtain ⟨h, hh⟩ := Ideal.mem_span_range_iff_exists_fun.mp hmon
    have hsingle : (fun ν : Mon σ N => (if ⟨μ, hμ⟩ = ν then (1 : ℂ) else 0)) =
        coeffs N (monomial μ 1) := by
      funext ν
      rw [coeffs_apply, coeff_monomial]
      simp only [Subtype.ext_iff]
    rw [hsingle, ← hh, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [(h i).as_sum, Finset.sum_mul, map_sum]
    refine Submodule.sum_mem _ fun ν _ => ?_
    have : monomial ν ((h i).coeff ν) * g i = (h i).coeff ν • (monomial ν 1 * g i) := by
      rw [smul_eq_C_mul, ← mul_assoc, C_mul_monomial, mul_one]
    rw [this, map_smul]
    refine Submodule.smul_mem _ _ ?_
    by_cases hν : ν ∈ Mon σ (N - d i)
    · refine Submodule.subset_span ⟨⟨i, ν, hν⟩, ?_⟩
      funext μ'
      rfl
    · have hz : coeffs N (monomial ν 1 * g i) = 0 := by
        funext μ'
        rw [coeffs_apply, Pi.zero_apply]
        refine coeff_eq_zero_of_isHomogeneous (isHomogeneous_monomial_mul (hg i) ν) ?_ μ'.2
        intro he
        apply hν
        rw [mem_Mon]
        omega
      rw [hz]
      exact Submodule.zero_mem _

end Null

/-- **Main theorem of elimination**, affine form: the parameters `y` for which the forms
`f_i(·, y)` have a common nonzero zero are cut out by polynomials in `y`. -/
theorem exists_elim {σ τ ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι]
    (f : ι → MvPolynomial σ (MvPolynomial τ ℂ)) (d : ι → ℕ)
    (hf : ∀ i, (f i).IsHomogeneous (d i)) :
    ∃ Q : Set (MvPolynomial τ ℂ), ∀ y : τ → ℂ,
      (∃ x : σ → ℂ, x ≠ 0 ∧ ∀ i, eval x (map (eval y) (f i)) = 0) ↔
        ∀ q ∈ Q, eval y q = 0 := by
  classical
  have hA : ∀ N : ℕ, ∃ Q : Set (MvPolynomial τ ℂ), ∀ y : τ → ℂ,
      Submodule.span ℂ (Set.range (vecs (fun i => map (eval y) (f i)) d N)) = ⊤ ↔
        ∃ q ∈ Q, eval y q ≠ 0 := by
    intro N
    obtain ⟨Q, hQ⟩ := exists_minors (C := Σ i, Mon σ (N - d i)) (ρ := Mon σ N)
      fun c μ => (monomial c.2.1 1 * f c.1).coeff μ.1
    refine ⟨Q, fun y => ?_⟩
    rw [← hQ y]
    congr!
    simp only [vecs]
    rw [← coeff_map, map_mul, map_monomial, (eval y).map_one]
  choose Q hQ using hA
  refine ⟨⋃ N, Q N, fun y => ?_⟩
  have := exists_span_eq_top_iff (fun i => map (eval y) (f i)) d fun i => (hf i).map _
  simp only [hQ] at this
  constructor
  · rintro ⟨x, hx0, hx⟩ q hq
    obtain ⟨N, hqN⟩ := Set.mem_iUnion.mp hq
    by_contra hne
    exact hx0 (this.mp ⟨N, q, hqN, hne⟩ x hx)
  · intro h
    by_contra hne
    push Not at hne
    obtain ⟨N, q, hq, hne'⟩ := this.mpr fun x hx => by
      by_contra hx0
      obtain ⟨i, hi⟩ := hne x hx0
      exact hi (hx i)
    exact hne' (h q (Set.mem_iUnion.mpr ⟨N, hq⟩))

section Cone

variable {τ : Type*}

theorem eval_smul_eq_sum (q : MvPolynomial τ ℂ) (t : ℂ) (y : τ → ℂ) :
    eval (t • y) q = ∑ n ∈ range (q.totalDegree + 1),
      t ^ n * eval y (homogeneousComponent n q) := by
  conv_lhs => rw [← sum_homogeneousComponent q]
  rw [map_sum]
  exact Finset.sum_congr rfl fun n _ =>
    eval_smul_of_isHomogeneous (homogeneousComponent_isHomogeneous n q) t y

/-- A zero set which is a cone is cut out by the homogeneous components. -/
theorem forall_homogeneousComponent_iff {Q : Set (MvPolynomial τ ℂ)} {S : Set (τ → ℂ)}
    (hS : ∀ y, y ∈ S ↔ ∀ q ∈ Q, eval y q = 0)
    (hcone : ∀ (t : ℂ) (y : τ → ℂ), t ≠ 0 → y ∈ S → t • y ∈ S) (y : τ → ℂ) :
    y ∈ S ↔ ∀ q ∈ Q, ∀ k, eval y (homogeneousComponent k q) = 0 := by
  constructor
  · intro hy q hq k
    set P : Polynomial ℂ := ∑ n ∈ range (q.totalDegree + 1),
      Polynomial.C (eval y (homogeneousComponent n q)) * Polynomial.X ^ n
    have hP : P = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot _ ?_
      refine Set.Infinite.mono (s := {t : ℂ | t ≠ 0}) (fun t ht => ?_)
        (Set.finite_singleton (0 : ℂ)).infinite_compl
      have := (hS _).mp (hcone t y ht hy) q hq
      rw [eval_smul_eq_sum] at this
      simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, P, Polynomial.eval_finsetSum,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      rw [← this]
      exact Finset.sum_congr rfl fun n _ => mul_comm _ _
    by_cases hk : k ≤ q.totalDegree
    · have := congrArg (fun P => Polynomial.coeff P k) hP
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
        Polynomial.coeff_zero] at this
      rw [Finset.sum_eq_single k (fun n _ hn => by simp [Ne.symm hn])
        (fun h => absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) h)] at this
      simpa using this
    · rw [homogeneousComponent_eq_zero k q (not_le.mp hk), map_zero]
  · intro h
    refine (hS y).mpr fun q hq => ?_
    rw [← sum_homogeneousComponent q, map_sum]
    exact Finset.sum_eq_zero fun k _ => h q hq k

end Cone

/-- Rescaling the parameters of a form whose coefficients are homogeneous of degree `e`. -/
theorem map_eval_smul {σ τ : Type*} {e : ℕ} {f : MvPolynomial σ (MvPolynomial τ ℂ)}
    (he : ∀ m, (f.coeff m).IsHomogeneous e) (t : ℂ) (y : τ → ℂ) :
    map (eval (t • y)) f = t ^ e • map (eval y) f := by
  ext m
  rw [coeff_map, coeff_smul, coeff_map, eval_smul_of_isHomogeneous (he m), smul_eq_mul]

/-- **Main theorem of elimination**, projective form: for forms `f_i(x, y)`, bihomogeneous of
bidegree `(d_i, e_i)`, the set of `y ∈ ℙ^τ` for which the `f_i(·, y)` have a common nonzero
zero is Zariski closed. -/
theorem isClosed_elim {σ τ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι]
    (f : ι → MvPolynomial σ (MvPolynomial τ ℂ)) (d e : ι → ℕ)
    (hf : ∀ i, (f i).IsHomogeneous (d i)) (he : ∀ i m, ((f i).coeff m).IsHomogeneous (e i)) :
    IsClosed {y : PS τ | ∃ x : σ → ℂ, x ≠ 0 ∧ ∀ i, eval x (map (eval y.rep) (f i)) = 0} := by
  obtain ⟨Q, hQ⟩ := exists_elim f d hf
  set S : Set (τ → ℂ) := {y | ∃ x : σ → ℂ, x ≠ 0 ∧ ∀ i, eval x (map (eval y) (f i)) = 0}
  have hcone : ∀ (t : ℂ) (y : τ → ℂ), t ≠ 0 → y ∈ S → t • y ∈ S := by
    rintro t y ht ⟨x, hx0, hx⟩
    refine ⟨x, hx0, fun i => ?_⟩
    rw [map_eval_smul (he i), smul_eval, hx i, mul_zero]
  have key := forall_homogeneousComponent_iff (S := S) (fun y => hQ y) hcone
  have : {y : PS τ | ∃ x : σ → ℂ, x ≠ 0 ∧ ∀ i, eval x (map (eval y.rep) (f i)) = 0} =
      PS.zeroLocus {p | ∃ q ∈ Q, ∃ k, p = homogeneousComponent k q} := by
    ext y
    change y.rep ∈ S ↔ _
    rw [key]
    simp only [PS.zeroLocus, Set.mem_ofPred_eq]
    constructor
    · rintro h p ⟨q, hq, k, rfl⟩
      exact h q hq k
    · exact fun h q hq k => h _ ⟨q, hq, k, rfl⟩
  rw [this]
  refine PS.isClosed_zeroLocus fun p hp => ?_
  obtain ⟨q, -, k, rfl⟩ := hp
  exact ⟨k, homogeneousComponent_isHomogeneous k q⟩

end SectionConjecture.Masser.Elim
