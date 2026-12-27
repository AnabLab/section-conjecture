import Mathlib.RingTheory.Algebraic.Basic
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Hasse
import SectionConjecture.Phase2.ProductTheorem.HilbertFunction

/-!
# Polynomials of positive weighted order along a subvariety

Step 3 of the proof of the product theorem used in §8 of *The Abelian Zilber–Pink Conjecture*
(24 September 2026, `08-cut.tex`, `eq:cut-product-threshold`). It replaces the count of local
monomials in `eq:cut-local-multiplicity`.

`taylorIdeal w ε p` consists of the polynomials all of whose Taylor coefficients of weighted order
less than `ε` vanish along the zero locus of the prime `p`. The coefficients are taken at the
generic point. If the variables outside `B'` are algebraic over those in `B'` modulo `p`, there
are polynomials `h v ∈ p` for `v ∉ B'` which serve as local parameters, and the powers of them of
small weight are independent modulo `taylorIdeal w ε p` over the polynomials in a set of variables
that is algebraically independent modulo `p`.
-/

open MvPolynomial

namespace SectionConjecture.Phase2.ProductTheorem

variable {k ι : Type*} [Field k] [Fintype ι] (w : ι → ℕ) (ε : ℝ)

/-- The weighted order of an exponent, §7, `eq:weighted-index`. -/
noncomputable def weight (a : ι →₀ ℕ) : ℝ := ∑ i, (a i : ℝ) / w i

/-- The weighted order is monotone. -/
theorem weight_mono {a b : ι →₀ ℕ} (h : a ≤ b) : weight w a ≤ weight w b :=
  Finset.sum_le_sum fun i _ =>
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (h i)) (Nat.cast_nonneg _)

/-- The weighted order is additive. -/
theorem weight_add (a b : ι →₀ ℕ) : weight w (a + b) = weight w a + weight w b := by
  simp [weight, add_div, Finset.sum_add_distrib]

section Taylor

variable (p : Ideal (MvPolynomial ι k))

/-- Taylor expansion at the generic point of the zero locus of `p`. -/
noncomputable def genericTaylor : MvPolynomial ι k →ₐ[k] MvPolynomial ι (MvPolynomial ι k ⧸ p) :=
  aeval fun i => X i + C (Ideal.Quotient.mk p (X i))

/-- The polynomials whose Taylor coefficients of weighted order less than `ε` vanish at the
generic point of the zero locus of `p`. -/
noncomputable def taylorIdeal : Ideal (MvPolynomial ι k) :=
  (restrictSupportIdeal (R := MvPolynomial ι k ⧸ p) {b : ι →₀ ℕ | ε ≤ weight w b}
    fun _ _ hab (ha : ε ≤ _) => ha.trans (weight_mono w hab)).comap (genericTaylor p)

/-- Membership in `taylorIdeal`, by the Taylor coefficients of small weighted order. -/
theorem mem_taylorIdeal {f : MvPolynomial ι k} :
    f ∈ taylorIdeal w ε p ↔ ∀ b, weight w b < ε → (genericTaylor p f).coeff b = 0 := by
  change (↑(genericTaylor p f).support ⊆ {b : ι →₀ ℕ | ε ≤ weight w b}) ↔ _
  refine ⟨fun h b hb => ?_, fun h b hb => ?_⟩
  · by_contra hne
    exact (h (mem_support_iff.mpr hne)).not_gt hb
  · by_contra hlt
    exact mem_support_iff.mp hb (h b (not_le.mp hlt))

omit [Fintype ι] in
theorem constantCoeff_genericTaylor (f : MvPolynomial ι k) :
    constantCoeff (genericTaylor p f) = Ideal.Quotient.mk p f := by
  have ht : genericTaylor p =
      ((MvPolynomial.translate (fun i ↦ Ideal.Quotient.mk p (X i))).restrictScalars k).comp
        (mapAlgHom (Algebra.ofId k (MvPolynomial ι k ⧸ p))) := by
    ext i
    simp [genericTaylor, add_comm]
  rw [ht]
  change constantCoeff (MvPolynomial.translate (fun i ↦ Ideal.Quotient.mk p (X i))
    (map (algebraMap k (MvPolynomial ι k ⧸ p)) f)) = _
  rw [MvPolynomial.constantCoeff_translate, eval_map]
  change eval₂Hom (algebraMap k (MvPolynomial ι k ⧸ p))
    (fun i ↦ Ideal.Quotient.mk p (X i)) f = _
  congr 1
  ext <;> simp
  rfl

/-- `taylorIdeal w ε p` is saturated with respect to the complement of `p`. -/
theorem mem_taylorIdeal_of_mul_mem [p.IsPrime] {s f : MvPolynomial ι k} (hs : s ∉ p)
    (h : s * f ∈ taylorIdeal w ε p) : f ∈ taylorIdeal w ε p := by
  classical
  rw [mem_taylorIdeal] at h ⊢
  dsimp only [MvPolynomial.coeff] at h ⊢
  intro b
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    intro hb
    have h1 := h b hb
    rw [map_mul, coeff_mul, Finset.sum_eq_single (0, b)] at h1
    · refine (mul_eq_zero.mp h1).resolve_left ?_
      change constantCoeff (genericTaylor p s) ≠ 0
      rw [constantCoeff_genericTaylor]
      exact fun h0 => hs (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    · rintro ⟨x, y⟩ hxy hne
      have hxy' : x + y = b := Finset.HasAntidiagonal.mem_antidiagonal.mp hxy
      have hyb : y ≤ b := hxy' ▸ le_add_self
      have hy : y ≠ b := by
        rintro rfl
        exact hne (by simpa using hxy')
      rw [ih y (lt_of_le_of_ne hyb hy) ((weight_mono w hyb).trans_lt hb), mul_zero]
    · simp

variable (B : Set ι) [DecidablePred (· ∈ B)]

/-- Taylor expansion at the generic point in the variables outside `B` only. -/
noncomputable def partialTaylor : MvPolynomial ι k →ₐ[k] MvPolynomial ι (MvPolynomial ι k ⧸ p) :=
  aeval fun i => (if i ∈ B then 0 else X i) + C (Ideal.Quotient.mk p (X i))

omit [Fintype ι] in
theorem coeff_partialTaylor (f : MvPolynomial ι k) {b : ι →₀ ℕ} (hb : ∀ i ∈ B, b i = 0) :
    (partialTaylor p B f).coeff b = (genericTaylor p f).coeff b := by
  classical
  dsimp only [MvPolynomial.coeff]
  let σ : MvPolynomial ι (MvPolynomial ι k ⧸ p) →ₐ[MvPolynomial ι k ⧸ p]
      MvPolynomial ι (MvPolynomial ι k ⧸ p) := aeval fun i => if i ∈ B then 0 else X i
  have hσ : partialTaylor p B f = σ (genericTaylor p f) := by
    have : partialTaylor p B = (σ.restrictScalars k).comp (genericTaylor p) := by
      ext i
      simp [partialTaylor, genericTaylor, σ, algebraMap_eq]
    rw [this]
    rfl
  rw [hσ]
  generalize genericTaylor p f = g
  induction g using MvPolynomial.induction_on' with
  | add g h hg hh => simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hg, hh]
  | monomial a c =>
    rw [aeval_monomial, algebraMap_eq]
    by_cases ha : ∀ i ∈ B, a i = 0
    · have : (a.prod fun i n => (if i ∈ B then 0 else X i) ^ n :
          MvPolynomial ι (MvPolynomial ι k ⧸ p)) = a.prod fun i n => X i ^ n := by
        refine Finset.prod_congr rfl fun i hi => ?_
        dsimp only
        rw [ite_eq_right]
        exact fun hiB => Finsupp.mem_support_iff.mp hi (ha i hiB)
      rw [this, ← monomial_eq]
    · push Not at ha
      obtain ⟨i, hiB, hi⟩ := ha
      rw [Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi), mul_zero,
        AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, coeff_monomial, ite_eq_right]
      · rintro rfl
        exact hi (hb i hiB)
      · simp [hiB, hi]

omit [Fintype ι] in
theorem partialTaylor_of_mem_supported {f : MvPolynomial ι k} (hf : f ∈ supported k B) :
    partialTaylor p B f = C (Ideal.Quotient.mk p f) := by
  rw [supported_eq_range_rename] at hf
  obtain ⟨g, rfl⟩ := hf
  have h : (partialTaylor p B).comp (rename ((↑) : B → ι)) =
      ((IsScalarTower.toAlgHom k (MvPolynomial ι k ⧸ p)
        (MvPolynomial ι (MvPolynomial ι k ⧸ p))).comp (Ideal.Quotient.mkₐ k p)).comp
        (rename ((↑) : B → ι)) := by
    ext i
    simp [partialTaylor, algebraMap_eq]
  exact AlgHom.congr_fun h g

omit [Fintype ι] in
/-- A local parameter in the direction of a variable that is algebraic over those in `B`
modulo `p`. -/
theorem exists_parameter [CharZero k] [p.IsPrime] {v : ι} (hv : v ∉ B)
    (halg : IsAlgebraic (Algebra.adjoin k ((fun i => Ideal.Quotient.mk p (X i)) '' B))
      (Ideal.Quotient.mk p (X v))) :
    ∃ h ∈ p, ∃ W, partialTaylor p B h = X v * W ∧ constantCoeff W ≠ 0 := by
  classical
  let K := MvPolynomial ι k ⧸ p
  let x : K := Ideal.Quotient.mk p (X v)
  let S := supported k B
  let φ : S →+* K := (Ideal.Quotient.mk p).comp S.val.toRingHom
  have hchar : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let Good (n : ℕ) : Prop := ∃ Q : Polynomial S, Q.map φ ≠ 0 ∧ (Q.map φ).eval x = 0 ∧
    (Q.map φ).natDegree = n
  have hex : ∃ n, Good n := by
    obtain ⟨P, hP, hPx⟩ := halg
    let ψ : S →+* Algebra.adjoin k ((fun i => Ideal.Quotient.mk p (X i)) '' B) :=
      φ.codRestrict _ (by
        intro s
        have hs : (s : MvPolynomial ι k) ∈ Algebra.adjoin k (X '' B) := s.2
        have := Subalgebra.mem_map.mpr ⟨_, hs, (rfl : Ideal.Quotient.mkₐ k p s = _)⟩
        rw [AlgHom.map_adjoin, Set.image_image] at this
        exact (this : Ideal.Quotient.mkₐ k p s ∈ _))
    have hψ : Function.Surjective ψ := by
      rintro ⟨y, hy⟩
      have hy' : y ∈ (Algebra.adjoin k (X '' B)).map (Ideal.Quotient.mkₐ k p) := by
        rw [AlgHom.map_adjoin, Set.image_image]
        exact hy
      obtain ⟨s, hs, rfl⟩ := Subalgebra.mem_map.mp hy'
      exact ⟨⟨s, hs⟩, rfl⟩
    obtain ⟨Q, rfl⟩ := Polynomial.map_surjective ψ hψ P
    have hmap : (Q.map ψ).map (algebraMap _ K) = Q.map φ := by
      rw [Polynomial.map_map]
      rfl
    refine ⟨_, Q, ?_, ?_, rfl⟩
    · rw [← hmap]
      exact (Polynomial.map_ne_zero_iff Subtype.val_injective).mpr hP
    · rw [← hmap, Polynomial.eval_map_algebraMap]
      exact hPx
  obtain ⟨Q, hQ, hQx, hdeg⟩ := Nat.find_spec hex
  have hder : (Q.map φ).derivative.eval x ≠ 0 := by
    intro h0
    have hpos : (Q.map φ).natDegree ≠ 0 := by
      intro h1
      rw [Polynomial.eq_C_of_natDegree_eq_zero h1, Polynomial.eval_C] at hQx
      apply hQ
      rw [Polynomial.eq_C_of_natDegree_eq_zero h1, hQx, map_zero]
    have hne : (Q.map φ).derivative ≠ 0 := fun h1 =>
      hpos (Polynomial.derivative_eq_zero.mp h1)
    refine Nat.find_min hex (m := (Q.map φ).derivative.natDegree) ?_
      ⟨Q.derivative, ?_, ?_, ?_⟩
    · rw [← hdeg]
      exact Polynomial.natDegree_derivative_lt hpos
    · rwa [← Polynomial.derivative_map]
    · rwa [← Polynomial.derivative_map]
    · rw [← Polynomial.derivative_map]
  refine ⟨Q.eval₂ S.val.toRingHom (X v), ?_, ?_⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem, Polynomial.hom_eval₂]
    rwa [Polynomial.eval_map] at hQx
  have hT : partialTaylor p B (Q.eval₂ S.val.toRingHom (X v)) =
      ((Q.map φ).map C).eval (C x + X v) := by
    change (partialTaylor p B).toRingHom _ = _
    rw [Polynomial.hom_eval₂, Polynomial.map_map, Polynomial.eval_map]
    congr 1
    · ext1 s
      exact partialTaylor_of_mem_supported p B s.2
    · simp [partialTaylor, hv, x, add_comm]
  obtain ⟨r, hr⟩ := ((Q.map φ).map C).binomExpansion (C x) (X v : MvPolynomial ι K)
  rw [Polynomial.derivative_map, Polynomial.eval_map_apply, Polynomial.eval_map_apply, hQx,
    map_zero, zero_add] at hr
  refine ⟨C ((Q.map φ).derivative.eval x) + r * X v, ?_, ?_⟩
  · rw [hT, hr]
    ring
  · simpa using hder

/-- Powers of local parameters of weight less than `ε` are independent modulo
`taylorIdeal w ε p`, over polynomials that vanish as soon as they lie in `p`. -/
theorem eq_zero_of_sum_mem [p.IsPrime] {h W : ι → _}
    (hW : ∀ v, v ∉ B → partialTaylor p B (h v) = X v * W v ∧ constantCoeff (W v) ≠ 0)
    (E : Finset (ι →₀ ℕ)) (hE : ∀ b ∈ E, (∀ i ∈ B, b i = 0) ∧ weight w b < ε)
    (F : (ι →₀ ℕ) → MvPolynomial ι k) (hF : ∀ b ∈ E, F b ∈ p → F b = 0)
    (hsum : ∑ b ∈ E, F b * ∏ i, h i ^ b i ∈ taylorIdeal w ε p) :
    ∀ b ∈ E, F b = 0 := by
  classical
  have hprod (b : ι →₀ ℕ) (hb : b ∈ E) :
      partialTaylor p B (∏ i, h i ^ b i) = monomial b 1 * ∏ i, W i ^ b i := by
    have : (monomial b 1 : MvPolynomial ι (MvPolynomial ι k ⧸ p)) = ∏ i, X i ^ b i := by
      rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ fun i => pow_zero _]
    rw [this, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ B
    · simp [(hE b hb).1 i hi]
    · rw [map_pow, (hW i hi).1, mul_pow]
  intro b
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    intro hb
    have h1 := (mem_taylorIdeal w ε p).mp hsum b (hE b hb).2
    rw [← coeff_partialTaylor p B _ (hE b hb).1, map_sum] at h1
    dsimp only [MvPolynomial.coeff] at h1
    rw [coeff_sum, Finset.sum_eq_single_of_mem b hb] at h1
    · rw [map_mul, hprod b hb, mul_left_comm, coeff_monomial_mul', ite_eq_left le_rfl, tsub_self,
        one_mul] at h1
      change constantCoeff _ = 0 at h1
      rw [map_mul, map_prod] at h1
      have h2 : constantCoeff (partialTaylor p B (F b)) = 0 := by
        refine (mul_eq_zero.mp h1).resolve_right (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
        by_cases hi : i ∈ B
        · simp [(hE b hb).1 i hi]
        · rw [map_pow]
          exact pow_ne_zero _ (hW i hi).2
      refine hF b hb (Ideal.Quotient.eq_zero_iff_mem.mp ?_)
      rw [← constantCoeff_genericTaylor, ← h2]
      exact (coeff_partialTaylor p B (F b) fun _ _ => rfl).symm
    · intro b' hb' hne
      rw [map_mul, hprod b' hb', mul_left_comm, coeff_monomial_mul']
      split_ifs with hle
      · rw [ih b' (lt_of_le_of_ne hle hne) hb', map_zero, zero_mul, AddMonoidAlgebra.coeff_zero,
          Finsupp.zero_apply, mul_zero]
      · rfl

end Taylor

end SectionConjecture.Phase2.ProductTheorem
