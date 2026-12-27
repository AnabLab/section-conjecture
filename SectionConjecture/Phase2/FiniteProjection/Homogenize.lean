import SectionConjecture.Phase2.FiniteProjection.Factor

/-!
# Homogenization and immersions for a finite projection

Two complements on the finite projection of one factor in §8 of *The Abelian Zilber–Pink
Conjecture* (24 September 2026, `08-cut.tex`, lines 47–62). A polynomial in the affine coordinates
of the projection which vanishes at the projected point homogenizes to a form over the same field
which vanishes at the marked point, and the form vanishes on the cone only if the polynomial is
zero (`IsChart.eq_zero_of_homogenize`). The formal parameters are immersive
(`IsChart.linearIndependent`).
-/

open MvPolynomial

namespace SectionConjecture.Phase2.FiniteProjection

section Homogenize

variable {σ ι R : Type*} [Fintype ι] [CommSemiring R]

/-- The form of degree `D` obtained from a polynomial `Q` of degree at most `D` by substituting the
quotients of the forms `l i` by `l₀`. -/
noncomputable def homogenize (l₀ : MvPolynomial σ R) (l : ι → MvPolynomial σ R) (D : ℕ)
    (Q : MvPolynomial ι R) : MvPolynomial σ R :=
  ∑ a ∈ Q.support, C (Q.coeff a) * (l₀ ^ (D - ∑ i, a i) * ∏ i, l i ^ a i)

/-- The exponents of a polynomial have sum at most its total degree. -/
theorem sum_le_of_mem_support {Q : MvPolynomial ι R} {D : ℕ} (hQ : Q.totalDegree ≤ D)
    {a : ι →₀ ℕ} (ha : a ∈ Q.support) : ∑ i, a i ≤ D := by
  have := (le_totalDegree ha).trans hQ
  rwa [Finsupp.sum_fintype _ _ fun _ => rfl] at this

/-- The homogenization with linear forms is homogeneous of degree `D`. -/
theorem isHomogeneous_homogenize {l₀ : MvPolynomial σ R} {l : ι → MvPolynomial σ R} {D : ℕ}
    {Q : MvPolynomial ι R} (h₀ : l₀.IsHomogeneous 1) (h : ∀ i, (l i).IsHomogeneous 1)
    (hQ : Q.totalDegree ≤ D) : (homogenize l₀ l D Q).IsHomogeneous D := by
  refine IsHomogeneous.sum _ _ _ fun a ha => ?_
  have h1 := (h₀.pow (D - ∑ i, a i)).mul
    (IsHomogeneous.prod Finset.univ _ _ fun i _ => (h i).pow (a i))
  have h2 := (isHomogeneous_C σ (Q.coeff a)).mul h1
  convert h2 using 1
  have := sum_le_of_mem_support hQ ha
  simp only [one_mul]
  omega

/-- Homogenization commutes with extension of the coefficients. -/
theorem map_homogenize {S : Type*} [CommSemiring S] {g : R →+* S} (hg : Function.Injective g)
    (l₀ : MvPolynomial σ R) (l : ι → MvPolynomial σ R) (D : ℕ) (Q : MvPolynomial ι R) :
    map g (homogenize l₀ l D Q) = homogenize (map g l₀) (fun i => map g (l i)) D (map g Q) := by
  simp only [homogenize, support_map_of_injective _ hg, map_sum, map_mul, map_pow, map_prod,
    map_C, coeff_map]

/-- The value of the homogenization is that of the polynomial at the quotients of the forms. -/
theorem aeval_homogenize {A : Type*} [CommSemiring A] [Algebra R A] {l₀ : MvPolynomial σ R}
    {l : ι → MvPolynomial σ R} {D : ℕ} {Q : MvPolynomial ι R} (hQ : Q.totalDegree ≤ D)
    (z : σ → A) {x₀ : A} {x : ι → A} (h₀ : aeval z l₀ = x₀) (h : ∀ i, aeval z (l i) = x₀ * x i) :
    aeval z (homogenize l₀ l D Q) = x₀ ^ D * aeval x Q := by
  rw [homogenize, map_sum, aeval_def x, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have h1 : x₀ ^ D = x₀ ^ (D - ∑ i, a i) * x₀ ^ ∑ i, a i := by
    rw [← pow_add, Nat.sub_add_cancel (sum_le_of_mem_support hQ ha)]
  simp only [map_mul, map_pow, map_prod, aeval_C, h₀, h, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, h1]
  ring

end Homogenize

variable {K k σ : Type} [Field K] [Field k] [Algebra K k] [Fintype σ] {d : ℕ} {V : Set (σ → k)}
  {v : σ → k} {L : Fin (d + 1) → σ → K} {φ : σ → MvPowerSeries (Fin d) k} {U : ℕ}

/-- The bound for the degrees may be enlarged. -/
theorem IsChart.mono (h : IsChart V v L φ U) {U' : ℕ} (hU : U ≤ U') : IsChart V v L φ U' :=
  { h with
    relation := fun j => (h.relation j).imp fun _ h' => ⟨h'.1.trans hU, h'.2⟩ }

/-- The affine coordinates of the projection have no polynomial relation on the cone. -/
theorem IsChart.eq_zero_of_homogenize (h : IsChart V v L φ U) {D : ℕ} {Q : MvPolynomial (Fin d) k}
    (hQ : Q.totalDegree ≤ D)
    (hV : homogenize (form (L 0)) (fun i : Fin d => form (L i.succ)) D Q ∈ vanishingIdeal k V) :
    Q = 0 := by
  have h1 := h.vanish _ hV
  rw [aeval_homogenize hQ φ h.first fun i => (h.coords i).trans (one_mul _).symm, one_pow,
    one_mul] at h1
  exact eq_zero_of_aeval_shift _ h1

/-- The formal parameters are immersive. -/
theorem IsChart.linearIndependent (h : IsChart V v L φ U) :
    LinearIndependent k fun o : Option (Fin d) => o.elim v fun i j =>
      aeval v (form (k := k) (L 0)) * MvPowerSeries.coeff (Finsupp.single i 1) (φ j) := by
  classical
  set c := aeval v (form (k := k) (L 0)) with hc
  let Λ (m : Fin (d + 1)) : (σ → k) →ₗ[k] k :=
    ∑ j, algebraMap K k (L m j) • LinearMap.proj j
  have hΛ (m) (w : σ → k) : Λ m w = aeval w (form (k := k) (L m)) := by
    simp [Λ, form, Algebra.smul_def]
  have hΛd (m : Fin (d + 1)) (i : Fin d) :
      Λ m (fun j => c * MvPowerSeries.coeff (Finsupp.single i 1) (φ j)) =
        c * MvPowerSeries.coeff (Finsupp.single i 1) (aeval φ (form (k := k) (L m))) := by
    rw [hΛ, form, aeval_lin, aeval_lin, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← MvPowerSeries.c_eq_algebraMap, MvPowerSeries.coeff_C_mul, Algebra.algebraMap_self,
      RingHom.id_apply]
    ring
  have h0 (i : Fin d) : (Finsupp.single i 1 : Fin d →₀ ℕ) ≠ 0 := by simp
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fintype.sum_option] at hg
  have h1 : g none = 0 := by
    have := congrArg (Λ 0) hg
    simp only [map_add, map_smul, map_sum, Option.elim_none, Option.elim_some, hΛd, h.first,
      map_zero, MvPowerSeries.coeff_one, h0, ite_false, mul_zero, smul_zero,
      Finset.sum_const_zero, add_zero] at this
    rw [hΛ, ← hc, smul_eq_mul] at this
    exact (mul_eq_zero.mp this).resolve_right h.ne_zero
  rw [h1, zero_smul, zero_add] at hg
  rintro (_ | i)
  · exact h1
  · have := congrArg (Λ i.succ) hg
    simp only [map_smul, map_sum, Option.elim_some, hΛd, h.coords, map_zero, map_add,
      MvPowerSeries.coeff_C, h0, ite_false, zero_add, MvPowerSeries.coeff_X,
      Finsupp.single_left_inj one_ne_zero, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
    exact (mul_eq_zero.mp this).resolve_right h.ne_zero

end SectionConjecture.Phase2.FiniteProjection
