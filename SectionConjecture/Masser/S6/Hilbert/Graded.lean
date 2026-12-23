import SectionConjecture.Masser.S6.Hilbert.Monomial
import SectionConjecture.Masser.S6.Hilbert.Noether
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv

/-!
# The graded pieces of `k[X_σ]/P` and the scaling automorphism

For a homogeneous ideal `P`, `Aν P ν` is the image in `k[X_σ]/P` of the forms of degree
`ν`, of dimension `hf P ν`. Scaling all variables by `c ≠ 0` is an automorphism of
`k[X_σ]` acting on forms of degree `n` by `cⁿ`; it preserves `P` and so descends to
`k[X_σ]/P`. A polynomial `b` with `b(2X) = 2ᵐ b(X)` is homogeneous of degree `m` in
characteristic zero.
-/

open MvPolynomial

namespace SectionConjecture.Masser.Hilbert

noncomputable section

variable {k : Type*} [Field k]

section Scale

variable (ι : Type*)

/-- Scaling of the variables by `c`. -/
def scale (c : k) : MvPolynomial ι k →ₐ[k] MvPolynomial ι k :=
  aeval fun i => C c * X i

variable {ι}

lemma eval_scale (c : k) (x : ι → k) (q : MvPolynomial ι k) :
    eval x (scale ι c q) = eval (c • x) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [scale]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, map_mul]
    simp [scale]

lemma scale_of_isHomogeneous [Infinite k] (c : k) {q : MvPolynomial ι k} {n : ℕ}
    (hq : q.IsHomogeneous n) : scale ι c q = C (c ^ n) * q := by
  refine MvPolynomial.funext fun x => ?_
  rw [eval_scale, eval_smul_of_isHomogeneous hq, map_mul, eval_C]

lemma scale_scale (c d : k) (q : MvPolynomial ι k) :
    scale ι c (scale ι d q) = scale ι (c * d) q := by
  change ((scale ι c).comp (scale ι d)) q = _
  congr 1
  refine MvPolynomial.algHom_ext fun i => ?_
  simp only [scale, AlgHom.coe_comp, Function.comp_apply, aeval_X, map_mul, aeval_C,
    MvPolynomial.algebraMap_eq]
  ring

lemma scale_one (q : MvPolynomial ι k) : scale ι 1 q = q := by
  change scale ι 1 q = AlgHom.id k _ q
  congr 1
  refine MvPolynomial.algHom_ext fun i => ?_
  simp [scale]

/-- Scaling by a nonzero `c`, as an automorphism. -/
def scaleEquiv {c : k} (hc : c ≠ 0) : MvPolynomial ι k ≃ₐ[k] MvPolynomial ι k :=
  AlgEquiv.ofAlgHom (scale ι c) (scale ι c⁻¹)
    (by ext q; simp [scale_scale, mul_inv_cancel₀ hc, scale_one])
    (by ext q; simp [scale_scale, inv_mul_cancel₀ hc, scale_one])

@[simp]
lemma scaleEquiv_apply {c : k} (hc : c ≠ 0) (q : MvPolynomial ι k) :
    scaleEquiv hc q = scale ι c q := rfl

lemma coeff_scale [Infinite k] (c : k) (q : MvPolynomial ι k) (α : ι →₀ ℕ) :
    (scale ι c q).coeff α = c ^ α.degree * q.coeff α := by
  classical
  conv_lhs => rw [← sum_homogeneousComponent q]
  rw [map_sum, coeff_sum]
  simp_rw [scale_of_isHomogeneous c (homogeneousComponent_isHomogeneous _ q), coeff_C_mul,
    coeff_homogeneousComponent]
  rw [Finset.sum_eq_single α.degree]
  · simp
  · intro n _ hn
    simp [Ne.symm hn]
  · intro h
    simp only [Finset.mem_range, not_lt] at h
    have : q.coeff α = 0 := by
      by_contra hα
      have h' := le_totalDegree (mem_support_iff.mpr hα)
      change Finsupp.degree α ≤ _ at h'
      omega
    simp [this]

/-- A polynomial with `b(2X) = 2ᵐ b(X)` is homogeneous of degree `m`. -/
lemma isHomogeneous_of_scale_eq [CharZero k] {b : MvPolynomial ι k} {m : ℕ}
    (h : scale ι 2 b = C (2 ^ m) * b) : b.IsHomogeneous m := by
  have : Infinite k := Infinite.of_injective _ Nat.cast_injective
  intro α hα
  have := congrArg (fun p : MvPolynomial ι k => p.coeff α) h
  rw [coeff_scale, coeff_C_mul] at this
  have h2 : (2 : k) ^ α.degree = 2 ^ m := mul_right_cancel₀ hα this
  have h2' : ((2 ^ α.degree : ℕ) : k) = ((2 ^ m : ℕ) : k) := by push_cast; exact h2
  have := Nat.pow_right_injective le_rfl (Nat.cast_injective h2')
  rw [← this]
  exact (DFunLike.congr_fun (Finsupp.degree_eq_weight_one (R := ℕ)) α).symm

end Scale

variable {σ : Type*} (P : Ideal (MvPolynomial σ k))

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The image in `k[X_σ]/P` of the forms of degree `ν`. -/
def Aν (ν : ℕ) : Submodule k (MvPolynomial σ k ⧸ P) :=
  LinearMap.range ((Ideal.Quotient.mkₐ k P).toLinearMap ∘ₗ (homogeneousSubmodule σ k ν).subtype)

lemma mk_mem_Aν {ν : ℕ} {p : MvPolynomial σ k} (hp : p.IsHomogeneous ν) :
    Ideal.Quotient.mk P p ∈ Aν P ν :=
  ⟨⟨p, hp⟩, rfl⟩

lemma mem_Aν {ν : ℕ} {a : MvPolynomial σ k ⧸ P} :
    a ∈ Aν P ν ↔ ∃ p : MvPolynomial σ k, p.IsHomogeneous ν ∧ Ideal.Quotient.mk P p = a := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p, p.2, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact mk_mem_Aν P hp

lemma finrank_Aν (ν : ℕ) : Module.finrank k (Aν P ν) = hf P ν := by
  rw [hf, Aν, ← (LinearMap.quotKerEquivRange _).finrank_eq]
  congr 3
  all_goals
    ext p
    simp [mem_homogPart, Ideal.Quotient.eq_zero_iff_mem]

scoped instance [Finite σ] (ν : ℕ) : Module.Finite k (homogeneousSubmodule σ k ν) :=
  Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ ν)

scoped instance [Finite σ] (ν : ℕ) : FiniteDimensional k (Aν P ν) := by
  rw [Aν]
  infer_instance

lemma mul_mem_Aν {m n : ℕ} {a b : MvPolynomial σ k ⧸ P} (ha : a ∈ Aν P m)
    (hb : b ∈ Aν P n) : a * b ∈ Aν P (m + n) := by
  obtain ⟨p, hp, rfl⟩ := (mem_Aν P).mp ha
  obtain ⟨q, hq, rfl⟩ := (mem_Aν P).mp hb
  rw [← map_mul]
  exact mk_mem_Aν P (hp.mul hq)

lemma adjoin_Aν_one : Algebra.adjoin k (Aν P 1 : Set (MvPolynomial σ k ⧸ P)) = ⊤ := by
  refine eq_top_iff.mpr fun a _ => ?_
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  have hp : p ∈ Algebra.adjoin k (Set.range (X : σ → MvPolynomial σ k)) := by
    rw [MvPolynomial.adjoin_range_X]; trivial
  have : Ideal.Quotient.mkₐ k P p ∈ (Algebra.adjoin k (Set.range X)).map
      (Ideal.Quotient.mkₐ k P) := Subalgebra.mem_map.mpr ⟨p, hp, rfl⟩
  rw [AlgHom.map_adjoin] at this
  refine Algebra.adjoin_mono ?_ this
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  exact mk_mem_Aν P (isHomogeneous_X k i)

lemma nnMap_mem_Aν {m : ℕ} {ℓ : Fin m → MvPolynomial σ k} (hℓ : ∀ j, (ℓ j).IsHomogeneous 1)
    {n : ℕ} {q : MvPolynomial (Fin m) k} (hq : q.IsHomogeneous n) : nnMap P ℓ q ∈ Aν P n := by
  have := hq.aeval ℓ hℓ
  rw [one_mul] at this
  exact mk_mem_Aν P this

lemma finrank_homogeneousSubmodule (r ν : ℕ) :
    Module.finrank k (homogeneousSubmodule (Fin (r + 1)) k ν) = (ν + r).choose r := by
  classical
  obtain ⟨m⟩ := nonempty_monomialOrder (Fin (r + 1))
  have h := hf_eq_card m (⊥ : Ideal (MvPolynomial (Fin (r + 1)) k)) ν
  have h0 : homogPart (⊥ : Ideal (MvPolynomial (Fin (r + 1)) k)) ν = ⊥ := by
    ext p
    simp [Submodule.mem_bot]
  rw [hf, h0, (Submodule.quotEquivOfEqBot _ rfl).finrank_eq] at h
  rw [h]
  have hs : stdMon m (⊥ : Ideal (MvPolynomial (Fin (r + 1)) k)) ν =
      (Finset.univ : Finset (Fin (r + 1))).finsuppAntidiag ν := by
    ext β
    rw [mem_stdMon, mem_univ_finsuppAntidiag]
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    rintro ⟨p, hp, hp0, -⟩
    exact hp0 ((Submodule.mem_bot _).mp hp)
  rw [hs, Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ, Fintype.card_fin,
    show r + 1 + ν - 1 = ν + r by omega, Nat.choose_symm_add]

variable [Infinite k]

lemma scale_mem {c : k} (hP : P.IsHomogeneous (homogeneousSubmodule σ k)) {p : MvPolynomial σ k}
    (hp : p ∈ P) : scale σ c p ∈ P := by
  rw [← sum_homogeneousComponent p, map_sum]
  refine P.sum_mem fun n _ => ?_
  rw [scale_of_isHomogeneous c (homogeneousComponent_isHomogeneous n p)]
  exact P.mul_mem_left _ (homogeneousComponent_mem_of_mem hP hp n)

/-- The scaling automorphism of `k[X_σ]/P`, multiplication by `2ⁿ` in degree `n`. -/
def scaleQuot [CharZero k] (hP : P.IsHomogeneous (homogeneousSubmodule σ k)) :
    (MvPolynomial σ k ⧸ P) ≃ₐ[k] MvPolynomial σ k ⧸ P :=
  Ideal.quotientEquivAlg P P (scaleEquiv (ι := σ) (two_ne_zero : (2 : k) ≠ 0)) <| by
    refine le_antisymm ?_ ?_
    · intro p hp
      refine Ideal.mem_map_of_equiv _ p |>.mpr ⟨scale σ 2⁻¹ p, scale_mem P hP hp, ?_⟩
      simp [scale_scale, scale_one]
    · rw [Ideal.map_le_iff_le_comap]
      intro p hp
      exact scale_mem P hP hp

lemma scaleQuot_mk [CharZero k] (hP : P.IsHomogeneous (homogeneousSubmodule σ k))
    (p : MvPolynomial σ k) :
    scaleQuot P hP (Ideal.Quotient.mk P p) = Ideal.Quotient.mk P (scale σ 2 p) := by
  rfl

lemma scaleQuot_of_mem [CharZero k] (hP : P.IsHomogeneous (homogeneousSubmodule σ k)) {n : ℕ}
    {a : MvPolynomial σ k ⧸ P} (ha : a ∈ Aν P n) : scaleQuot P hP a = (2 : k) ^ n • a := by
  obtain ⟨p, hp, rfl⟩ := (mem_Aν P).mp ha
  rw [scaleQuot_mk, scale_of_isHomogeneous 2 hp, ← smul_eq_C_mul, ← Ideal.Quotient.mkₐ_eq_mk k,
    map_smul]

end

end SectionConjecture.Masser.Hilbert
