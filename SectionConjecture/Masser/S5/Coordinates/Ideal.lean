import SectionConjecture.Masser.S4.Uniformization
import SectionConjecture.Masser.S6.Hilbert.Bounds

/-!
# S5b. The vanishing ideal of an irreducible set and its transcendence degree

For an irreducible `S ⊆ ℙ^σ(ℂ)` the homogeneous vanishing ideal `P = I(S)` is prime, and
`hilbertFn S = hf P`. Graded Noether normalization gives `r + 1` linear forms that are
algebraically independent modulo `P`, with `hf P ν ≤ e · (ν + r).choose r` (Chardin). So
`dim S ≤ r` and the transcendence degree of `ℂ[X_σ]/P` is at least `dim S + 1`.

The image of a linear form not vanishing on `S` is transcendental in `ℂ[X_σ]/P`: an
algebraic element of a `ℂ`-domain is a root of a split polynomial, so it would be a constant
`λ`, and `ℓ₀ - λ` vanishes at all multiples of a point of `S`.
-/

open scoped SectionConjecture.Masser.PS SectionConjecture.Masser.Hilbert

open MvPolynomial

namespace SectionConjecture.Masser.S5b

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra FractionRing.liftAlgebra

open SectionConjecture.Masser.Hilbert

set_option synthInstance.maxHeartbeats 200000 in
/-- `prime_bounds` (upper bound only), with the Noether forms. -/
theorem noether_upper {σ k : Type*} [Fintype σ] [Field k] [IsAlgClosed k] [CharZero k]
    (P : Ideal (MvPolynomial σ k)) (hP : P.IsPrime)
    (hhom : P.IsHomogeneous (homogeneousSubmodule σ k)) (hX : ∃ i, X i ∉ P) :
    ∃ r e : ℕ, ∃ ℓ : Fin (r + 1) → MvPolynomial σ k,
      (∀ q : MvPolynomial (Fin (r + 1)) k, aeval ℓ q ∈ P → q = 0) ∧
      ∀ ν, hf P ν ≤ e * (ν + r).choose r := by
  have : Infinite k := Infinite.of_injective _ Nat.cast_injective
  obtain ⟨m, ℓ, hℓ, hind, hint⟩ := exists_noether P hhom hP.ne_top
  obtain _ | r := m
  · exact (noether_pos P hhom hX hint).elim
  let A := MvPolynomial σ k ⧸ P
  let : Algebra (MvPolynomial (Fin (r + 1)) k) A := (nnMap P ℓ).toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin (r + 1)) k) A :=
    IsScalarTower.of_algebraMap_eq fun c => ((nnMap P ℓ).commutes c).symm
  have : FaithfulSMul (MvPolynomial (Fin (r + 1)) k) A := by
    rw [faithfulSMul_iff_algebraMap_injective, injective_iff_map_eq_zero]
    intro q hq
    exact hind q (Ideal.Quotient.eq_zero_iff_mem.mp hq)
  have : Algebra.IsIntegral (MvPolynomial (Fin (r + 1)) k) A := ⟨hint⟩
  have : Algebra.FiniteType (MvPolynomial (Fin (r + 1)) k) A :=
    Algebra.FiniteType.of_restrictScalars_finiteType k _ A
  have : Module.Finite (MvPolynomial (Fin (r + 1)) k) A := Algebra.IsIntegral.finite
  let θ : A ≃+* A := (scaleQuot P hhom).toRingEquiv
  have hθ : ∀ b : MvPolynomial (Fin (r + 1)) k, θ (algebraMap _ A b) =
      algebraMap _ A (scale (Fin (r + 1)) 2 b) := by
    intro b
    change scaleQuot P hhom (Ideal.Quotient.mk P (aeval ℓ b)) =
      Ideal.Quotient.mk P (aeval ℓ (scale (Fin (r + 1)) 2 b))
    rw [scaleQuot_mk, scale_aeval hℓ]
  obtain ⟨u, -, hu⟩ := exists_primitive (r := r) (Aν P 1) (adjoin_Aν_one P)
  refine ⟨r, Module.finrank (FractionRing (MvPolynomial (Fin (r + 1)) k)) (FractionRing A),
    ℓ, hind, fun ν => ?_⟩
  rw [← finrank_Aν]
  refine finrank_le_of_scale θ hθ hu (Aν P ν) ν fun a ha => ?_
  have h1 : scaleQuot P hhom a = (2 : k) ^ ν • a := scaleQuot_of_mem P hhom ha
  refine h1.trans ?_
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [← Ideal.Quotient.mk_algebraMap, ← map_mul, MvPolynomial.algebraMap_eq,
    ← smul_eq_C_mul]
  rfl

variable {σ : Type} [Fintype σ]

open PS

omit [Fintype σ] in
omit [Fintype σ] in
/-- Elements of `I(S)` vanish at all multiples of the representatives of points of `S`. -/
lemma eval_smul_eq_zero {S : Set (PS σ)} {p : MvPolynomial σ ℂ} (hp : p ∈ PS.vanishingIdeal S)
    {x : PS σ} (hx : x ∈ S) (c : ℂ) : eval (c • x.rep) p = 0 := by
  have : PS.vanishingIdeal S ≤ RingHom.ker (eval (c • x.rep)) :=
    Ideal.span_le.mpr fun q ⟨_, hq, hq0⟩ => by
      change eval (c • x.rep) q = 0
      rw [eval_smul_of_isHomogeneous hq, hq0 x hx, mul_zero]
  exact this hp

omit [Fintype σ] in
omit [Fintype σ] in
omit [Fintype σ] in
omit [Fintype σ] in
omit [Fintype σ] in
omit [Fintype σ] in
omit [Fintype σ] in
omit [Fintype σ] in
/-- `(ν + r).choose r ≤ (r + 1)^r (ν + 1)^r`. -/
lemma choose_le (ν r : ℕ) : (ν + r).choose r ≤ (r + 1) ^ r * (ν + 1) ^ r := by
  rw [← mul_pow]
  refine (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left ?_ r)
  nlinarith

/-- For irreducible `S`: `r + 1` forms algebraically independent modulo `I(S)`, with
`dim S ≤ r`. -/
theorem exists_independent_forms {S : Set (PS σ)} (hS : IsIrreducible S) :
    ∃ r : ℕ, dim S ≤ r ∧ ∃ ℓ : Fin (r + 1) → MvPolynomial σ ℂ,
      ∀ q : MvPolynomial (Fin (r + 1)) ℂ, aeval ℓ q ∈ PS.vanishingIdeal S → q = 0 := by
  obtain ⟨x, hx⟩ := hS.nonempty
  obtain ⟨i, hi⟩ := PS.exists_rep_ne_zero x
  obtain ⟨r, e, ℓ, hind, hup⟩ := noether_upper (PS.vanishingIdeal S) (PS.isPrime_vanishingIdeal hS)
    (PS.isHomogeneous_vanishingIdeal S) ⟨i, PS.X_notMem_vanishingIdeal hx hi⟩
  refine ⟨r, Nat.sInf_le ⟨e * (r + 1) ^ r, fun ν => ?_⟩, ℓ, hind⟩
  rw [PS.hilbertFn_eq_hf]
  have h := (hup ν).trans (Nat.mul_le_mul_left e (choose_le ν r))
  calc (hf (PS.vanishingIdeal S) ν : ℝ) ≤ ((e * ((r + 1) ^ r * (ν + 1) ^ r) : ℕ) : ℝ) := by
        exact_mod_cast h
    _ = e * (r + 1) ^ r * ((ν : ℝ) + 1) ^ r := by push_cast; ring

/-- The image of a linear form not vanishing on `S` is transcendental modulo `I(S)`. -/
theorem transcendental_mk {S : Set (PS σ)} (hS : IsIrreducible S) {p : MvPolynomial σ ℂ}
    (hp : p.IsHomogeneous 1) {x : PS σ} (hx : x ∈ S) (hpx : eval x.rep p ≠ 0) :
    Transcendental ℂ (Ideal.Quotient.mk (PS.vanishingIdeal S) p) := by
  have := PS.isPrime_vanishingIdeal hS
  set A := MvPolynomial σ ℂ ⧸ PS.vanishingIdeal S
  rintro ⟨f, hf0, hf⟩
  rw [(IsAlgClosed.splits f).eq_prod_roots, map_mul, Polynomial.aeval_C, map_multiset_prod,
    Multiset.map_map] at hf
  rcases mul_eq_zero.mp hf with h | h
  · exact hf0 (Polynomial.leadingCoeff_eq_zero.mp
      ((algebraMap ℂ A).injective (h.trans (map_zero _).symm)))
  · obtain ⟨c, -, hc⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h)
    simp only [Function.comp_apply, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at hc
    have hmem : p - C c ∈ PS.vanishingIdeal S := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
      exact hc
    have h0 := eval_smul_eq_zero hmem hx 0
    have h1 := eval_smul_eq_zero hmem hx 1
    rw [map_sub, eval_C, eval_smul_of_isHomogeneous hp, zero_pow one_ne_zero, zero_mul,
      zero_sub, neg_eq_zero] at h0
    rw [map_sub, eval_C, one_smul, h0, sub_zero] at h1
    exact hpx h1

end

end SectionConjecture.Masser.S5b
