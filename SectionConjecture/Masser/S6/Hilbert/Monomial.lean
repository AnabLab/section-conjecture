import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.Finsupp.MonomialOrder
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Order.Antidiag.Finsupp

/-!
# Hilbert functions of ideals of `k[X_σ]` via leading monomials

For an ideal `I` of `k[X_σ]`, `hf I ν` is the dimension of the forms of degree `ν` modulo
those lying in `I`. Fix a monomial order. The leading monomials of the nonzero forms of
`I` form a set `lmSet m I ⊆ ℕ^σ`, closed upwards, and the monomials of degree `ν`
outside this set map to a basis of the quotient (Macaulay). Hence
`hf I ν = #{β : |β| = ν, β ∉ lmSet m I}`.
-/

open MvPolynomial Finset
open scoped MonomialOrder

namespace SectionConjecture.Masser.Hilbert

universe u

noncomputable section

variable {σ k : Type*} [Field k]

/-- The degree-`ν` part of an ideal, as a subspace of the forms of degree `ν`. -/
def homogPart (I : Ideal (MvPolynomial σ k)) (ν : ℕ) :
    Submodule k (homogeneousSubmodule σ k ν) :=
  (I.restrictScalars k).comap (homogeneousSubmodule σ k ν).subtype

@[simp]
lemma mem_homogPart {I : Ideal (MvPolynomial σ k)} {ν : ℕ} {p : homogeneousSubmodule σ k ν} :
    p ∈ homogPart I ν ↔ (p : MvPolynomial σ k) ∈ I := Iff.rfl

lemma homogPart_mono {I J : Ideal (MvPolynomial σ k)} (h : I ≤ J) (ν : ℕ) :
    homogPart I ν ≤ homogPart J ν := fun _ hp => h hp

/-- The Hilbert function of an ideal: the dimension of the forms of degree `ν` modulo `I`. -/
def hf (I : Ideal (MvPolynomial σ k)) (ν : ℕ) : ℕ :=
  Module.finrank k (homogeneousSubmodule σ k ν ⧸ homogPart I ν)

/-- The leading monomials of the nonzero forms in `I`. -/
def lmSet (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ k)) : Set (σ →₀ ℕ) :=
  {β | ∃ p ∈ I, p ≠ 0 ∧ p.IsHomogeneous β.degree ∧ m.degree p = β}

lemma IsHomogeneous.degree_eq {p : MvPolynomial σ k} {n : ℕ} (hp : p.IsHomogeneous n)
    {d : σ →₀ ℕ} (hd : p.coeff d ≠ 0) : d.degree = n := by
  rw [Finsupp.degree_eq_weight_one]; exact hp hd

lemma isHomogeneous_degree_degree {m : MonomialOrder σ} {p : MvPolynomial σ k} {n : ℕ}
    (hp : p.IsHomogeneous n) (hp0 : p ≠ 0) : (m.degree p).degree = n :=
  IsHomogeneous.degree_eq hp (m.coeff_degree_ne_zero_iff.mpr hp0)

/-- The leading monomials form an upward closed set. -/
lemma lmSet_upward (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ k)) {a b : σ →₀ ℕ}
    (ha : a ∈ lmSet m I) (hab : a ≤ b) : b ∈ lmSet m I := by
  classical
  obtain ⟨p, hpI, hp0, hph, rfl⟩ := ha
  have hm0 : (monomial (b - m.degree p) (1 : k)) ≠ 0 := by simp
  refine ⟨monomial (b - m.degree p) 1 * p, I.mul_mem_left _ hpI, mul_ne_zero hm0 hp0, ?_, ?_⟩
  · have := (isHomogeneous_monomial (R := k) (1 : k) (rfl : (b - m.degree p).degree = _)).mul hph
    convert this using 1
    rw [← map_add, tsub_add_cancel_of_le hab]
  · rw [MonomialOrder.degree_mul hm0 hp0, MonomialOrder.degree_monomial, if_neg one_ne_zero,
      tsub_add_cancel_of_le hab]

lemma mem_univ_finsuppAntidiag [Fintype σ] [DecidableEq σ] {β : σ →₀ ℕ} {ν : ℕ} :
    β ∈ (univ : Finset σ).finsuppAntidiag ν ↔ β.degree = ν := by
  simp [Finsupp.degree_eq_sum]

section Basis

variable (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ k)) (ν : ℕ)

/-- Monomials of degree `ν` lie in the span of the standard monomials, modulo `I`. -/
lemma monomial_mem_span_sup (β : σ →₀ ℕ) (hβ : β.degree = ν) :
    monomial β (1 : k) ∈ Submodule.span k
      ((fun γ => monomial γ (1 : k)) '' {γ | γ.degree = ν ∧ γ ∉ lmSet m I}) ⊔
        I.restrictScalars k := by
  classical
  set N := Submodule.span k
      ((fun γ => monomial γ (1 : k)) '' {γ | γ.degree = ν ∧ γ ∉ lmSet m I}) ⊔
        I.restrictScalars k
  suffices H : ∀ a : m.syn, ∀ β : σ →₀ ℕ, β.degree = ν → m.toSyn β = a →
      monomial β (1 : k) ∈ N from H _ β hβ rfl
  intro a
  induction a using WellFoundedLT.induction with
  | _ a ih =>
  intro β hβ hβa
  by_cases hβE : β ∈ lmSet m I
  · obtain ⟨p, hpI, hp0, hph, hpd⟩ := hβE
    set c := m.leadingCoeff p
    have hc : c ≠ 0 := m.leadingCoeff_ne_zero_iff.mpr hp0
    set q := monomial β (1 : k) - C c⁻¹ * p
    have hq : q.IsHomogeneous ν := by
      have h1 := (isHomogeneous_monomial (R := k) (1 : k) hβ)
      have h2 := (isHomogeneous_C (σ := σ) c⁻¹).mul hph
      rw [zero_add, hβ] at h2
      exact h1.sub h2
    have hqβ : q.coeff β = 0 := by
      simp only [q, coeff_sub, coeff_monomial, if_true, coeff_C_mul]
      rw [← hpd]
      change 1 - c⁻¹ * c = 0
      rw [inv_mul_cancel₀ hc, sub_self]
    have hsupp : ∀ γ ∈ q.support, m.toSyn γ < a := by
      intro γ hγ
      have hγ' : γ ∈ (monomial β (1 : k)).support ∪ (C c⁻¹ * p).support :=
        support_sub σ _ _ hγ
      rcases Finset.mem_union.mp hγ' with h | h
      · rw [support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at h
        subst h; exact absurd hqβ (mem_support_iff.mp hγ)
      · have h1 : γ ∈ p.support := by
          rw [C_mul'] at h; exact support_smul h
        have hle := m.le_degree h1
        rw [hpd] at hle
        rcases hle.lt_or_eq with hlt | heq
        · rw [← hβa]; exact hlt
        · have : γ = β := m.toSyn.injective heq
          subst this; exact absurd hqβ (mem_support_iff.mp hγ)
    have hqN : q ∈ N := by
      rw [q.as_sum]
      refine Submodule.sum_mem _ fun γ hγ => ?_
      have : monomial γ (q.coeff γ) = q.coeff γ • monomial γ (1 : k) := by
        rw [smul_monomial, smul_eq_mul, mul_one]
      rw [this]
      exact N.smul_mem _ (ih _ (hsupp γ hγ) γ
        (IsHomogeneous.degree_eq hq (mem_support_iff.mp hγ)) rfl)
    have hpN : C c⁻¹ * p ∈ N :=
      Submodule.mem_sup_right (show C c⁻¹ * p ∈ I.restrictScalars k from I.mul_mem_left _ hpI)
    have : monomial β (1 : k) = q + C c⁻¹ * p := by simp [q]
    rw [this]; exact N.add_mem hqN hpN
  · exact Submodule.mem_sup_left (Submodule.subset_span ⟨β, ⟨hβ, hβE⟩, rfl⟩)

/-- Every form of degree `ν` lies in the span of the standard monomials, modulo `I`. -/
lemma mem_span_sup {q : MvPolynomial σ k} (hq : q.IsHomogeneous ν) :
    q ∈ Submodule.span k
      ((fun γ => monomial γ (1 : k)) '' {γ | γ.degree = ν ∧ γ ∉ lmSet m I}) ⊔
        I.restrictScalars k := by
  rw [q.as_sum]
  refine Submodule.sum_mem _ fun γ hγ => ?_
  have : monomial γ (q.coeff γ) = q.coeff γ • monomial γ (1 : k) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [this]
  exact Submodule.smul_mem _ _ (monomial_mem_span_sup m I ν γ
    (IsHomogeneous.degree_eq hq (mem_support_iff.mp hγ)))

variable [Fintype σ]

/-- The standard monomials of degree `ν`. -/
def stdMon : Finset (σ →₀ ℕ) :=
  open Classical in {β ∈ (univ : Finset σ).finsuppAntidiag ν | β ∉ lmSet m I}

lemma mem_stdMon {β : σ →₀ ℕ} : β ∈ stdMon m I ν ↔ β.degree = ν ∧ β ∉ lmSet m I := by
  classical
  simp only [stdMon, Finset.mem_filter]
  rw [mem_univ_finsuppAntidiag]

/-- The linear combination of standard monomials with given coefficients. -/
def stdComb : (stdMon m I ν → k) →ₗ[k] homogeneousSubmodule σ k ν :=
  LinearMap.codRestrict _
    (Fintype.linearCombination k (fun β : stdMon m I ν => monomial (β : σ →₀ ℕ) (1 : k)))
    (fun g => by
      rw [Fintype.linearCombination_apply]
      refine Submodule.sum_mem _ fun β _ => Submodule.smul_mem _ _ ?_
      exact isHomogeneous_monomial _ ((mem_stdMon m I ν).mp β.2).1)

lemma stdComb_coe (g : stdMon m I ν → k) :
    (stdComb m I ν g : MvPolynomial σ k) = ∑ β : stdMon m I ν, monomial (β : σ →₀ ℕ) (g β) := by
  simp only [stdComb, LinearMap.codRestrict_apply, Fintype.linearCombination_apply]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [smul_monomial, smul_eq_mul, mul_one]

lemma coeff_stdComb (g : stdMon m I ν → k) (β : stdMon m I ν) :
    (stdComb m I ν g : MvPolynomial σ k).coeff β = g β := by
  classical
  rw [stdComb_coe, coeff_sum]
  rw [Finset.sum_eq_single β]
  · rw [coeff_monomial, if_pos rfl]
  · intro γ _ hγ
    rw [coeff_monomial, if_neg]
    exact fun h => hγ (Subtype.ext h)
  · simp

lemma stdComb_eq_zero_of_mem (g : stdMon m I ν → k)
    (hg : (stdComb m I ν g : MvPolynomial σ k) ∈ I) : g = 0 := by
  classical
  obtain ⟨q, hq⟩ : ∃ q, q = (stdComb m I ν g : MvPolynomial σ k) := ⟨_, rfl⟩
  rw [← hq] at hg
  have hq0 : q = 0 := by
    by_contra hq0
    have hd : q.coeff (m.degree q) ≠ 0 := m.coeff_degree_ne_zero_iff.mpr hq0
    have hhom : q.IsHomogeneous ν := hq ▸ (stdComb m I ν g).2
    have hdeg : (m.degree q).degree = ν := isHomogeneous_degree_degree hhom hq0
    have hmem : m.degree q ∈ stdMon m I ν := by
      obtain ⟨d, hdd⟩ : ∃ d, d = m.degree q := ⟨_, rfl⟩
      rw [← hdd] at hd ⊢
      by_contra hn
      apply hd
      rw [hq, stdComb_coe, coeff_sum]
      refine Finset.sum_eq_zero fun β _ => ?_
      rw [coeff_monomial, if_neg]
      intro h
      apply hn
      rw [← h]
      exact β.2
    exact ((mem_stdMon m I ν).mp hmem).2 ⟨q, hg, hq0, by rw [hdeg]; exact hhom, rfl⟩
  funext β
  rw [← coeff_stdComb m I ν g β, ← hq, hq0]
  simp

lemma exists_stdComb (x : homogeneousSubmodule σ k ν) :
    ∃ g, (x : MvPolynomial σ k) - stdComb m I ν g ∈ I := by
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (mem_span_sup m I ν x.2)
  have ha' : a ∈ Submodule.span k (Set.range
      (fun β : stdMon m I ν => monomial (β : σ →₀ ℕ) (1 : k))) := by
    convert ha using 2
    ext p
    simp only [Set.mem_range, Set.mem_image, Set.mem_setOf_eq, Subtype.exists]
    constructor
    · rintro ⟨β, hβ, rfl⟩; exact ⟨β, (mem_stdMon m I ν).mp hβ, rfl⟩
    · rintro ⟨β, hβ, rfl⟩; exact ⟨β, (mem_stdMon m I ν).mpr hβ, rfl⟩
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp ha'
  refine ⟨g, ?_⟩
  have : (stdComb m I ν g : MvPolynomial σ k) = a := by
    rw [← hg]
    simp only [stdComb, LinearMap.codRestrict_apply, Fintype.linearCombination_apply]
  rw [this, ← hab, add_sub_cancel_left]
  exact hb

lemma stdComb_bijective : Function.Bijective ((homogPart I ν).mkQ ∘ₗ stdComb m I ν) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro g hg
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      mem_homogPart] at hg
    exact stdComb_eq_zero_of_mem m I ν g hg
  · intro x
    induction x using Submodule.Quotient.induction_on with
    | _ x =>
    obtain ⟨g, hg⟩ := exists_stdComb m I ν x
    refine ⟨g, ?_⟩
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, mem_homogPart,
      Submodule.coe_sub, ← neg_sub]
    exact I.neg_mem hg

/-- Macaulay: the standard monomials of degree `ν` give a basis of the quotient. -/
def stdEquiv : (stdMon m I ν → k) ≃ₗ[k] homogeneousSubmodule σ k ν ⧸ homogPart I ν :=
  LinearEquiv.ofBijective _ (stdComb_bijective m I ν)

/-- Macaulay's theorem: `hf I ν` counts the standard monomials of degree `ν`. -/
theorem hf_eq_card : hf I ν = #(stdMon m I ν) := by
  rw [hf, ← (stdEquiv m I ν).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

end Basis

/-- Every finite type of variables carries a monomial order. -/
lemma nonempty_monomialOrder (σ : Type u) [Finite σ] : Nonempty (MonomialOrder.{u, u} σ) := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  let : LinearOrder σ := LinearOrder.lift' e e.injective
  have : WellFoundedGT σ := Finite.to_wellFoundedGT
  exact ⟨MonomialOrder.lex⟩

end

end SectionConjecture.Masser.Hilbert
