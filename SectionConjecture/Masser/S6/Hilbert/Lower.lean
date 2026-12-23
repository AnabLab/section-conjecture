import SectionConjecture.Masser.S6.Hilbert.Field

/-!
# Lower bounds for the graded pieces

Setting of `SectionConjecture.Masser.S6.Hilbert.Field`, with a grading `Aν` of `A` compatible
with the grading of `𝔅 = k[Y₀, …, Y_r]`. Since `𝔅 ⊆ A`, `dim Aν ν ≥ dim 𝔅_ν = (ν + r).choose r`.
If `u ∈ Aν 1` is a primitive element of `𝕃/𝕂` and
`e = [𝕃 : 𝕂] ≤ ν`, the sum `⊕_{j < e} 𝔅_{ν-j} u^j ⊆ Aν ν` is
direct, since `1, u, …, u^{e-1}` are linearly independent over `𝕂`; so
`dim Aν ν ≥ e · (ν + r - e).choose r`.
-/

open MvPolynomial Finset

set_option linter.unusedSectionVars false

namespace SectionConjecture.Masser.Hilbert

noncomputable section

variable {k : Type*} [Field k] {r : ℕ}

set_option hygiene false in
local notation "𝔅" => MvPolynomial (Fin (r + 1)) k

variable {A : Type*} [CommRing A] [IsDomain A] [Algebra k A] [Algebra 𝔅 A]
  [IsScalarTower k 𝔅 A] [FaithfulSMul 𝔅 A]

set_option hygiene false in
local notation "𝕂" => FractionRing 𝔅
set_option hygiene false in
local notation "𝕃" => FractionRing A

attribute [local instance] FractionRing.liftAlgebra

variable (Aν : ℕ → Submodule k A)
  (hB : ∀ (m : ℕ) (b : 𝔅), b.IsHomogeneous m → algebraMap 𝔅 A b ∈ Aν m)

include hB in
theorem choose_le_finrank (ν : ℕ) [FiniteDimensional k (Aν ν)] :
    (ν + r).choose r ≤ Module.finrank k (Aν ν) := by
  let f : homogeneousSubmodule (Fin (r + 1)) k ν →ₗ[k] Aν ν :=
    LinearMap.codRestrict (Aν ν)
      ((IsScalarTower.toAlgHom k 𝔅 A).toLinearMap ∘ₗ (homogeneousSubmodule _ k ν).subtype)
      fun b => hB ν b b.2
  have hf : Function.Injective f := by
    intro a b h
    have := congrArg Subtype.val h
    exact Subtype.ext (FaithfulSMul.algebraMap_injective 𝔅 A this)
  have := LinearMap.finrank_le_finrank_of_injective hf
  rwa [finrank_homogeneousSubmodule] at this

variable [Algebra.IsIntegral 𝔅 A] [Module.Finite 𝔅 A] [CharZero k]
  (hmul : ∀ (m n : ℕ) (a b : A), a ∈ Aν m → b ∈ Aν n → a * b ∈ Aν (m + n))

include hB hmul in
theorem le_finrank_of_primitive {u : A} (hu1 : u ∈ Aν 1)
    (hu : IntermediateField.adjoin 𝕂 {algebraMap A 𝕃 u} = ⊤) {ν : ℕ}
    (hν : Module.finrank 𝕂 𝕃 ≤ ν) [FiniteDimensional k (Aν ν)] :
    Module.finrank 𝕂 𝕃 * (ν + r - Module.finrank 𝕂 𝕃).choose r ≤ Module.finrank k (Aν ν) := by
  classical
  set pb := primBasis hu
  set e := pb.dim
  have he : Module.finrank 𝕂 𝕃 = e := (primBasis_dim hu).symm
  rw [he] at hν ⊢
  have hpow : ∀ j : ℕ, u ^ j ∈ Aν j := by
    intro j
    induction j with
    | zero =>
      rw [pow_zero, ← map_one (algebraMap 𝔅 A)]
      exact hB 0 1 (isHomogeneous_one _ _)
    | succ j ih =>
      rw [pow_succ]
      exact hmul j 1 _ _ ih hu1
  let D := ∀ j : Fin e, homogeneousSubmodule (Fin (r + 1)) k (ν - j)
  let Φ₀ : D →ₗ[k] A := ∑ j : Fin e, (LinearMap.mulRight k (u ^ (j : ℕ))) ∘ₗ
    (IsScalarTower.toAlgHom k 𝔅 A).toLinearMap ∘ₗ (homogeneousSubmodule _ k (ν - j)).subtype ∘ₗ
    LinearMap.proj j
  have hΦ₀ : ∀ x : D, Φ₀ x = ∑ j : Fin e, algebraMap 𝔅 A (x j) * u ^ (j : ℕ) := by
    intro x
    simp [Φ₀]
    rfl
  have hmem : ∀ x : D, Φ₀ x ∈ Aν ν := by
    intro x
    rw [hΦ₀]
    refine Submodule.sum_mem _ fun j _ => ?_
    have := hmul _ _ _ _ (hB (ν - j) (x j) (x j).2) (hpow j)
    rwa [Nat.sub_add_cancel (by omega)] at this
  let Φ : D →ₗ[k] Aν ν := LinearMap.codRestrict (Aν ν) Φ₀ hmem
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have h0 : Φ₀ x = 0 := congrArg Subtype.val hx
    rw [hΦ₀] at h0
    have h1 := congrArg (algebraMap A 𝕃) h0
    rw [map_sum, map_zero] at h1
    have h2 : ∑ j : Fin e, algebraMap 𝔅 𝕂 (x j) • pb.basis j = 0 := by
      rw [← h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [PowerBasis.coe_basis, primBasis_gen, map_mul, map_pow, Algebra.smul_def,
        ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply 𝔅 A 𝕃]
    have h3 := Fintype.linearIndependent_iff.mp pb.basis.linearIndependent _ h2
    funext j
    exact Subtype.ext (IsFractionRing.injective 𝔅 𝕂 (by rw [h3 j]; exact (map_zero _).symm))
  have := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi_fintype] at this
  simp only [finrank_homogeneousSubmodule] at this
  refine le_trans ?_ this
  calc e * (ν + r - e).choose r = ∑ _j : Fin e, (ν + r - e).choose r := by
        rw [Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    _ ≤ ∑ j : Fin e, (ν - j + r).choose r :=
        Finset.sum_le_sum fun j _ => Nat.choose_le_choose _ (by omega)

end

end SectionConjecture.Masser.Hilbert
