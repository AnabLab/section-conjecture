import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Data.Finsupp.Fin
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Truncated polynomial rings

Let `J ⊆ k[t₁, …, t_r]` be the ideal of polynomials without constant term. In the ring
`T = k[t]/J^M` every element with zero constant term is nilpotent, and every other element is a
unit. The coefficients of degree `≤ ν < M` define a linear map `T → k^{Sν}`, where `Sν` is the
set of exponents of degree `≤ ν`; it has `(ν + r).choose r` elements, and its kernel is the
image of `J^(ν+1)`.
-/

open MvPolynomial Finset

namespace SectionConjecture.Masser.Hilbert

noncomputable section

variable {k : Type*} [Field k] {r : ℕ}

/-- The ideal of polynomials without constant term. -/
def augIdeal (k : Type*) [Field k] (r : ℕ) : Ideal (MvPolynomial (Fin r) k) :=
  RingHom.ker (constantCoeff : MvPolynomial (Fin r) k →+* k)

lemma mem_augIdeal {p : MvPolynomial (Fin r) k} : p ∈ augIdeal k r ↔ p.coeff 0 = 0 := by
  rw [augIdeal, RingHom.mem_ker, constantCoeff_eq]

lemma coeff_eq_zero_of_mem_pow {n : ℕ} {p : MvPolynomial (Fin r) k} (hp : p ∈ augIdeal k r ^ n)
    {α : Fin r →₀ ℕ} (hα : α.degree < n) : p.coeff α = 0 := by
  classical
  induction n generalizing p α with
  | zero => omega
  | succ n ih =>
    rw [pow_succ] at hp
    suffices H : ∀ α : Fin r →₀ ℕ, α.degree < n + 1 → p.coeff α = 0 from H α hα
    refine Submodule.mul_induction_on (C := fun q => ∀ α : Fin r →₀ ℕ, α.degree < n + 1 →
      q.coeff α = 0) hp ?_ ?_
    · intro x hx y hy α hα
      rw [coeff_mul]
      refine Finset.sum_eq_zero fun ⟨β, γ⟩ hβγ => ?_
      rw [Finset.mem_antidiagonal] at hβγ
      by_cases hγ : γ = 0
      · subst hγ
        rw [mem_augIdeal.mp hy, mul_zero]
      · have : β.degree < n := by
          have h1 : β.degree + γ.degree = α.degree := by
            rw [← hβγ, map_add]
          have h2 : γ.degree ≠ 0 := by
            rwa [Ne, Finsupp.degree_eq_zero_iff]
          omega
        rw [ih hx this, zero_mul]
    · intro x y hx hy α hα
      simp [hx α hα, hy α hα]

lemma mem_pow_of_coeff {n : ℕ} {p : MvPolynomial (Fin r) k}
    (hp : ∀ α : Fin r →₀ ℕ, α.degree < n → p.coeff α = 0) : p ∈ augIdeal k r ^ n := by
  classical
  rw [p.as_sum]
  refine Ideal.sum_mem _ fun α hα => ?_
  have hn : n ≤ α.degree := by
    by_contra h
    exact (mem_support_iff.mp hα) (hp α (not_le.mp h))
  rw [monomial_eq]
  refine Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right hn ?_)
  rw [Finsupp.prod, Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
  refine Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow ?_ _
  rw [mem_augIdeal, coeff_X', if_neg]
  intro h
  exact Finsupp.single_ne_zero.mpr one_ne_zero h

lemma eq_zero_of_mem_pow {M : ℕ} {p : MvPolynomial (Fin r) k} (hp : p ∈ augIdeal k r ^ M)
    (hdeg : p.totalDegree < M) : p = 0 := by
  ext α
  rw [MvPolynomial.coeff_zero]
  by_cases hα : α.degree < M
  · exact coeff_eq_zero_of_mem_pow hp hα
  · by_contra h
    have := le_totalDegree (mem_support_iff.mpr h)
    change α.degree ≤ _ at this
    omega

variable (k r) in
/-- The truncated polynomial ring `k[t₁, …, t_r]/J^M`. -/
abbrev Trunc (M : ℕ) := MvPolynomial (Fin r) k ⧸ augIdeal k r ^ M

variable {M : ℕ}

/-- The constant term on `k[t]/J^M`, for `M ≠ 0`. -/
def truncEps (hM : M ≠ 0) : Trunc k r M →ₐ[k] k :=
  Ideal.Quotient.liftₐ _ (aeval (0 : Fin r → k)) fun p hp => by
    have : p ∈ augIdeal k r := Ideal.pow_le_self hM hp
    rw [mem_augIdeal] at this
    rw [aeval_eq_eval, eval_zero, constantCoeff_eq, this]

lemma truncEps_mk (hM : M ≠ 0) (p : MvPolynomial (Fin r) k) :
    truncEps hM (Ideal.Quotient.mk _ p) = p.coeff 0 := by
  simp [truncEps, eval_zero, constantCoeff_eq]

lemma isNilpotent_of_truncEps (hM : M ≠ 0) {z : Trunc k r M} (hz : truncEps hM z = 0) :
    IsNilpotent z := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [truncEps_mk] at hz
  refine ⟨M, ?_⟩
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.pow_mem_pow (mem_augIdeal.mpr hz) M

lemma truncEps_of_isNilpotent (hM : M ≠ 0) {z : Trunc k r M} (hz : IsNilpotent z) :
    truncEps hM z = 0 :=
  (hz.map (truncEps hM)).eq_zero

lemma isUnit_of_truncEps (hM : M ≠ 0) {z : Trunc k r M} (hz : truncEps hM z ≠ 0) :
    IsUnit z := by
  have hn : IsNilpotent (z - algebraMap k _ (truncEps hM z)) :=
    isNilpotent_of_truncEps hM (by simp)
  have hu : IsUnit (algebraMap k (Trunc k r M) (truncEps hM z)) :=
    (IsUnit.mk0 _ hz).map _
  have := hn.isUnit_add_left_of_commute hu (Commute.all _ _)
  rwa [add_sub_cancel] at this

/-- Exponents of degree `≤ ν`. -/
def expSet (r ν : ℕ) : Finset (Fin r →₀ ℕ) :=
  ((univ : Finset (Fin (r + 1))).finsuppAntidiag ν).image Finsupp.tail

lemma mem_expSet {ν : ℕ} {α : Fin r →₀ ℕ} : α ∈ expSet r ν ↔ α.degree ≤ ν := by
  classical
  simp only [expSet, Finset.mem_image, Finset.mem_finsuppAntidiag, Finset.subset_univ, and_true]
  constructor
  · rintro ⟨β, hβ, rfl⟩
    rw [← hβ, ← Finsupp.cons_tail β, Fin.sum_univ_succ]
    simp only [Finsupp.cons_zero, Finsupp.cons_succ, Finsupp.tail_cons, Finsupp.degree_eq_sum]
    omega
  · intro h
    refine ⟨Finsupp.cons (ν - α.degree) α, ?_, Finsupp.tail_cons _ _⟩
    rw [Fin.sum_univ_succ]
    simp only [Finsupp.cons_zero, Finsupp.cons_succ]
    rw [← Finsupp.degree_eq_sum]
    omega

lemma card_expSet (r ν : ℕ) : #(expSet r ν) = (ν + r).choose r := by
  classical
  rw [expSet, Finset.card_image_of_injOn, Finset.card_finsuppAntidiag_nat_eq_choose,
    Finset.card_univ, Fintype.card_fin, show r + 1 + ν - 1 = ν + r by omega,
    Nat.choose_symm_add]
  intro β hβ γ hγ h
  rw [Finset.mem_coe, Finset.mem_finsuppAntidiag] at hβ hγ
  have hs : ∀ j : Fin r, β j.succ = γ j.succ := fun j => by
    have := DFunLike.congr_fun h j
    simpa [Finsupp.tail_apply] using this
  rw [← Finsupp.cons_tail β, ← Finsupp.cons_tail γ, h]
  congr 1
  have h1 := hβ.1
  have h2 := hγ.1
  rw [Fin.sum_univ_succ] at h1 h2
  simp_rw [hs] at h1
  omega

/-- The coefficients of degree `≤ ν` of an element of `k[t]/J^M`, for `ν < M`. -/
def truncCoeff (ν : ℕ) (hν : ν < M) : Trunc k r M →ₗ[k] (expSet r ν → k) :=
  ((augIdeal k r ^ M).restrictScalars k).liftQ
      (LinearMap.pi fun α : expSet r ν => lcoeff k α.1) (by
        intro p hp
        rw [LinearMap.mem_ker]
        funext α
        exact coeff_eq_zero_of_mem_pow hp (lt_of_le_of_lt (mem_expSet.mp α.2) hν))
    ∘ₗ (Submodule.Quotient.restrictScalarsEquiv k (augIdeal k r ^ M)).symm.toLinearMap

lemma truncCoeff_mk (ν : ℕ) (hν : ν < M) (p : MvPolynomial (Fin r) k) (α : expSet r ν) :
    truncCoeff ν hν (Ideal.Quotient.mk _ p) α = p.coeff α.1 :=
  rfl

lemma mem_map_of_truncCoeff (ν : ℕ) (hν : ν < M) {z : Trunc k r M}
    (hz : truncCoeff ν hν z = 0) :
    z ∈ (augIdeal k r ^ (ν + 1)).map (Ideal.Quotient.mk (augIdeal k r ^ M)) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  refine Ideal.mem_map_of_mem _ (mem_pow_of_coeff fun α hα => ?_)
  have := congrFun hz ⟨α, mem_expSet.mpr (Nat.lt_succ_iff.mp hα)⟩
  rwa [truncCoeff_mk] at this

lemma prod_mem_map_pow {ι : Type*} (s : Finset ι) (n : ℕ) (z : ι → Trunc k r M)
    (hz : ∀ i ∈ s, z i ∈ (augIdeal k r ^ n).map (Ideal.Quotient.mk (augIdeal k r ^ M))) :
    ∏ i ∈ s, z i ∈ (augIdeal k r ^ (n * #s)).map (Ideal.Quotient.mk (augIdeal k r ^ M)) := by
  classical
  rw [pow_mul, Ideal.map_pow, ← Finset.prod_const]
  exact Ideal.prod_mem_prod hz

lemma prod_eq_zero_of_mem {ι : Type*} (s : Finset ι) (n : ℕ) (hM : M ≤ n * #s)
    (z : ι → Trunc k r M)
    (hz : ∀ i ∈ s, z i ∈ (augIdeal k r ^ n).map (Ideal.Quotient.mk (augIdeal k r ^ M))) :
    ∏ i ∈ s, z i = 0 := by
  have := prod_mem_map_pow s n z hz
  have hle : (augIdeal k r ^ (n * #s)).map (Ideal.Quotient.mk (augIdeal k r ^ M)) = ⊥ := by
    rw [eq_bot_iff, ← Ideal.map_quotient_self (augIdeal k r ^ M)]
    exact Ideal.map_mono (Ideal.pow_le_pow_right hM)
  rw [hle] at this
  exact this

end

end SectionConjecture.Masser.Hilbert
