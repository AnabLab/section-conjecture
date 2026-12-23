import SectionConjecture.Masser.S6.Hilbert.Chardin
import SectionConjecture.Masser.S6.Hilbert.Lower

/-!
# Hilbert functions of homogeneous prime ideals

Let `P ⊆ k[X_σ]` be a homogeneous prime not containing all the variables, `k` algebraically
closed of characteristic zero. Graded Noether normalization gives linear forms `ℓ₀, …, ℓ_r`
with `A = k[X_σ]/P` finite over `𝔅 = k[ℓ₀, …, ℓ_r]`; there is at least one form since the
image of a variable is transcendental over `k`. With `e = [Frac A : Frac 𝔅]`,

`(ν + r).choose r ≤ hf P ν ≤ e · (ν + r).choose r` and `e · (ν + r - e).choose r ≤ hf P ν`
for `ν ≥ e`.
-/

open MvPolynomial

namespace SectionConjecture.Masser.Hilbert

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra FractionRing.liftAlgebra

variable {σ k : Type*} [Fintype σ] [Field k]

omit [Fintype σ] in
/-- Scaling commutes with substitution of linear forms. -/
lemma scale_aeval [Infinite k] {m : ℕ} {ℓ : Fin m → MvPolynomial σ k}
    (hℓ : ∀ j, (ℓ j).IsHomogeneous 1) (c : k) (b : MvPolynomial (Fin m) k) :
    scale σ c (aeval ℓ b) = aeval ℓ (scale (Fin m) c b) := by
  change ((scale σ c).comp (aeval ℓ)) b = ((aeval ℓ).comp (scale (Fin m) c)) b
  congr 1
  refine MvPolynomial.algHom_ext fun i => ?_
  simp only [AlgHom.comp_apply, aeval_X, scale, map_mul, aeval_C, MvPolynomial.algebraMap_eq]
  rw [← scale, scale_of_isHomogeneous c (hℓ i), pow_one]

omit [Fintype σ] in
/-- Without linear forms, `k[X_σ]/P` would be algebraic over `k`, hence equal to `k`. -/
lemma noether_pos [IsAlgClosed k] (P : Ideal (MvPolynomial σ k)) [P.IsPrime]
    (hhom : P.IsHomogeneous (homogeneousSubmodule σ k)) (hX : ∃ i, X i ∉ P)
    {ℓ : Fin 0 → MvPolynomial σ k} (hint : (nnMap P ℓ).toRingHom.IsIntegral) : False := by
  obtain ⟨i, hi⟩ := hX
  let e := MvPolynomial.isEmptyAlgEquiv k (Fin 0)
  have he : (nnMap P ℓ).toRingHom = (algebraMap k _).comp e.toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun j => j.elim0)
    simp [nnMap, e]
  have hint' : (algebraMap k (MvPolynomial σ k ⧸ P)).IsIntegral := by
    intro x
    obtain ⟨p, hpm, hp⟩ := hint x
    refine ⟨p.map e.toRingHom, hpm.map _, ?_⟩
    rw [Polynomial.eval₂_map, ← he]
    exact hp
  obtain ⟨c, hc⟩ := (IsAlgClosed.ringHom_bijective_of_isIntegral _ hint').2
    (Ideal.Quotient.mk P (X i))
  rw [← Ideal.Quotient.mk_algebraMap, MvPolynomial.algebraMap_eq, eq_comm,
    Ideal.Quotient.eq] at hc
  have := homogeneousComponent_mem_of_mem hhom hc 1
  rw [map_sub, homogeneousComponent_of_mem (m := 1) (isHomogeneous_X k i), if_pos rfl,
    homogeneousComponent_eq_zero 1 (C c) (by rw [totalDegree_C]; exact one_pos),
    sub_zero] at this
  exact hi this

theorem prime_bounds [IsAlgClosed k] [CharZero k]
    (P : Ideal (MvPolynomial σ k)) (hP : P.IsPrime)
    (hhom : P.IsHomogeneous (homogeneousSubmodule σ k)) (hX : ∃ i, X i ∉ P) :
    ∃ r e : ℕ, 0 < e ∧ (∀ ν, (ν + r).choose r ≤ hf P ν) ∧
      (∀ ν, hf P ν ≤ e * (ν + r).choose r) ∧
      (∀ ν ≥ e, e * (ν + r - e).choose r ≤ hf P ν) := by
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
  have hB : ∀ (m : ℕ) (b : MvPolynomial (Fin (r + 1)) k), b.IsHomogeneous m →
      algebraMap _ A b ∈ Aν P m := fun m b hb => nnMap_mem_Aν P hℓ hb
  have hmul : ∀ (m n : ℕ) (a b : A), a ∈ Aν P m → b ∈ Aν P n → a * b ∈ Aν P (m + n) :=
    fun m n a b ha hb => mul_mem_Aν P ha hb
  obtain ⟨u, hu1, hu⟩ := exists_primitive (r := r) (Aν P 1) (adjoin_Aν_one P)
  refine ⟨r, Module.finrank (FractionRing (MvPolynomial (Fin (r + 1)) k)) (FractionRing A),
    Module.finrank_pos, fun ν => ?_, fun ν => ?_, fun ν hν => ?_⟩
  · rw [← finrank_Aν]
    exact choose_le_finrank (Aν P) hB ν
  · rw [← finrank_Aν]
    refine finrank_le_of_scale θ hθ hu (Aν P ν) ν fun a ha => ?_
    have h1 : scaleQuot P hhom a = (2 : k) ^ ν • a := scaleQuot_of_mem P hhom ha
    refine h1.trans ?_
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [← Ideal.Quotient.mk_algebraMap, ← map_mul, MvPolynomial.algebraMap_eq,
      ← smul_eq_C_mul]
    rfl
  · rw [← finrank_Aν]
    exact le_finrank_of_primitive (Aν P) hB hmul hu1 hu hν

end

end SectionConjecture.Masser.Hilbert
