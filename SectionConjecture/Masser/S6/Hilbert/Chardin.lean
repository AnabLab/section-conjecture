import SectionConjecture.Masser.S6.Hilbert.Field
import SectionConjecture.Masser.S6.Hilbert.Vandermonde
import SectionConjecture.Masser.S6.Hilbert.Specialize

/-!
# Chardin's bound for a domain finite over a polynomial ring

Setting of `SectionConjecture.Masser.S6.Hilbert.Field`, with `k` algebraically closed, and an
automorphism `θ` of `A` extending `b(Y) ↦ b(2Y)` on `𝔅`. Let `W ⊆ A` be a finite-dimensional
subspace on which `θ = 2^ν`, and `e = [𝕃 : 𝕂]`. Then `dim W ≤ e · (ν + r).choose r` (Chardin 1989).

Proof. Take a primitive element `u ∈ A`, its minimal polynomial `F` over `𝔅`, the discriminant
`d` and a Bezout relation `U F + V F' = s`. Choose `y` with `y₀ d(y) s(y) ≠ 0`, put `M = eν + 1`
and lift the `e` simple roots of `F_y` to roots `ρ_i` of `φ(F)` in `T = k[t]/J^M`. For `a ∈ W`
write `d a = g(u)`, `deg g < e`, and `λ_i(a) = g^φ(ρ_i) ∈ T`. The norm `n = N(a) ∈ 𝔅` is a form of
degree `eν` (it is multiplied by `2^{eν}` under `θ`), and `φ(d)^e φ(n) = ∏ λ_i(a)`. If every
`λ_i(a)` lies in `J^{ν+1}`, the product lies in `J^{e(ν+1)} = 0`, so `φ(n) = 0`, `n = 0` and
`a = 0`. Hence `a ↦ (λ_i(a) mod J^{ν+1})_i` is injective, and the target has dimension
`e · (ν + r).choose r`.
-/

open MvPolynomial Finset

open scoped Polynomial

set_option linter.unusedSectionVars false

namespace SectionConjecture.Masser.Hilbert

noncomputable section

variable {k : Type*} [Field k] {r : ℕ}

set_option hygiene false in
local notation "𝔅" => MvPolynomial (Fin (r + 1)) k

variable {A : Type*} [CommRing A] [IsDomain A] [Algebra k A] [Algebra 𝔅 A]
  [IsScalarTower k 𝔅 A] [FaithfulSMul 𝔅 A] [Algebra.IsIntegral 𝔅 A] [Module.Finite 𝔅 A]

set_option hygiene false in
local notation "𝕂" => FractionRing 𝔅
set_option hygiene false in
local notation "𝕃" => FractionRing A

attribute [local instance] FractionRing.liftAlgebra

variable [CharZero k]

lemma exists_norm_eq (a : A) : ∃ n : 𝔅, algebraMap 𝔅 𝕂 n = Algebra.norm 𝕂 (algebraMap A 𝕃 a) :=
  IsIntegrallyClosed.isIntegral_iff.mp
    (Algebra.isIntegral_norm 𝕂 (isIntegral_algebraMap_fractionRing r a))

/-- The norm of an element on which `θ = 2^ν` is a form of degree `e ν`. -/
lemma isHomogeneous_of_norm (θ : A ≃+* A)
    (hθ : ∀ b : 𝔅, θ (algebraMap 𝔅 A b) = algebraMap 𝔅 A (scale (Fin (r + 1)) 2 b))
    {a : A} {ν : ℕ} (ha : θ a = algebraMap k A (2 ^ ν) * a) {n : 𝔅}
    (hn : algebraMap 𝔅 𝕂 n = Algebra.norm 𝕂 (algebraMap A 𝕃 a)) :
    n.IsHomogeneous (ν * Module.finrank 𝕂 𝕃) := by
  have h2 : (2 : k) ≠ 0 := two_ne_zero
  let θB : 𝔅 ≃+* 𝔅 := (scaleEquiv (ι := Fin (r + 1)) h2).toRingEquiv
  let θK : 𝕂 ≃+* 𝕂 := IsFractionRing.ringEquivOfRingEquiv θB
  let θL : 𝕃 ≃+* 𝕃 := IsFractionRing.ringEquivOfRingEquiv θ
  have hK : ∀ b : 𝔅, θK (algebraMap 𝔅 𝕂 b) = algebraMap 𝔅 𝕂 (scale _ 2 b) := fun b =>
    IsFractionRing.ringEquivOfRingEquiv_algebraMap θB b
  have hL : ∀ x : A, θL (algebraMap A 𝕃 x) = algebraMap A 𝕃 (θ x) := fun x =>
    IsFractionRing.ringEquivOfRingEquiv_algebraMap θ x
  have hcomp : (algebraMap 𝕂 𝕃).comp (θK : 𝕂 →+* 𝕂) = (θL : 𝕃 →+* 𝕃).comp (algebraMap 𝕂 𝕃) := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors 𝔅) (RingHom.ext fun b => ?_)
    simp only [RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply, hK]
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply 𝔅 A 𝕃, IsScalarTower.algebraMap_apply 𝔅 A 𝕃, hL, hθ]
  have hnorm := Algebra.norm_eq_of_equiv_equiv θK θL hcomp (algebraMap A 𝕃 a)
  set q : 𝕂 := algebraMap 𝔅 𝕂 (C (2 ^ ν))
  have hθa : θL (algebraMap A 𝕃 a) = algebraMap 𝕂 𝕃 q * algebraMap A 𝕃 a := by
    rw [hL, ha, map_mul, IsScalarTower.algebraMap_apply k 𝔅 A, MvPolynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply 𝔅 A 𝕃, IsScalarTower.algebraMap_apply 𝔅 𝕂 𝕃]
  rw [hθa, map_mul, Algebra.norm_algebraMap, ← hn] at hnorm
  have hfix : θK (algebraMap 𝔅 𝕂 n) = q ^ Module.finrank 𝕂 𝕃 * algebraMap 𝔅 𝕂 n := by
    conv_lhs => rw [hnorm]
    rw [RingEquiv.apply_symm_apply]
  rw [hK, ← map_pow, ← map_mul] at hfix
  have := IsFractionRing.injective 𝔅 𝕂 hfix
  rw [← C_pow, ← pow_mul] at this
  exact isHomogeneous_of_scale_eq this

variable [IsAlgClosed k]

lemma exists_good_point {d s : 𝔅} (hd : d ≠ 0) (hs : s ≠ 0) :
    ∃ y : Fin (r + 1) → k, y 0 ≠ 0 ∧ eval y d ≠ 0 ∧ eval y s ≠ 0 := by
  have : Infinite k := Infinite.of_injective _ Nat.cast_injective
  have h0 : X 0 * d * s ≠ 0 := mul_ne_zero (mul_ne_zero (X_ne_zero _) hd) hs
  obtain ⟨y, hy⟩ : ∃ y, eval y (X 0 * d * s) ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact h0 (MvPolynomial.funext fun y => by rw [h y, map_zero])
  simp only [map_mul, eval_X] at hy
  exact ⟨y, left_ne_zero_of_mul (left_ne_zero_of_mul hy),
    right_ne_zero_of_mul (left_ne_zero_of_mul hy), right_ne_zero_of_mul hy⟩

/-- **Chardin's bound** for a subspace on which `θ` acts by `2^ν`. -/
theorem finrank_le_of_scale (θ : A ≃+* A)
    (hθ : ∀ b : 𝔅, θ (algebraMap 𝔅 A b) = algebraMap 𝔅 A (scale (Fin (r + 1)) 2 b))
    {u : A} (hu : IntermediateField.adjoin 𝕂 {algebraMap A 𝕃 u} = ⊤)
    (W : Submodule k A) [FiniteDimensional k W] (ν : ℕ)
    (hW : ∀ a ∈ W, θ a = algebraMap k A (2 ^ ν) * a) :
    Module.finrank k W ≤ Module.finrank 𝕂 𝕃 * (ν + r).choose r := by
  classical
  have : Infinite k := Infinite.of_injective _ Nat.cast_injective
  set pb := primBasis hu
  set e := pb.dim
  have he : Module.finrank 𝕂 𝕃 = e := (primBasis_dim hu).symm
  have he0 : 0 < e := pb.dim_pos
  set F := primPoly hu
  have hF : F.Monic := primPoly_monic hu
  have hFe : F.natDegree = e := natDegree_primPoly hu
  set d := primDiscr hu
  obtain ⟨s, hs0, U, V, hUV⟩ := exists_bezout hu
  obtain ⟨y, hy0, hyd, hys⟩ := exists_good_point (primDiscr_ne_zero hu) hs0
  obtain ⟨c₀, hcinj₀, hc₀⟩ := exists_roots y hF hUV hys
  let c : Fin e → k := c₀ ∘ Fin.cast hFe.symm
  have hcinj : Function.Injective c := hcinj₀.comp (Fin.cast_injective _)
  set M := e * ν + 1
  have hM : M ≠ 0 := Nat.succ_ne_zero _
  have hνM : ν < M := by
    have : ν ≤ e * ν := Nat.le_mul_of_pos_left ν he0
    omega
  set φ := specMap y M
  have hlift : ∀ i, ∃ ρ : Trunc k r M, F.eval₂ φ.toRingHom ρ = 0 ∧ truncEps hM ρ = c i :=
    fun i => exists_lift y M hM (hc₀ _).1 (hc₀ _).2
  choose ρ hρ hρε using hlift
  have hρu : ∀ i j, i < j → IsUnit (ρ j - ρ i) := by
    intro i j hij
    refine isUnit_of_truncEps hM ?_
    rw [map_sub, hρε, hρε, sub_ne_zero]
    exact fun h => hij.ne (hcinj h.symm)
  have hφd : IsUnit (φ d) := isUnit_of_truncEps hM (by rw [truncEps_specMap]; exact hyd)
  -- the maps `λ_i`
  let lam : Fin e → A →ₗ[k] Trunc k r M := fun i =>
    { toFun := fun a => (repA hu a).eval₂ φ.toRingHom (ρ i)
      map_add' := fun a b => by rw [repA_add, Polynomial.eval₂_add]
      map_smul' := fun c a => by
        rw [repA_smul, Polynomial.eval₂_mul, Polynomial.eval₂_C, RingHom.id_apply]
        change φ (C c) * _ = _
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, ← Algebra.smul_def] }
  let Λ : W →ₗ[k] (Fin e → expSet r ν → k) :=
    LinearMap.pi fun i => truncCoeff ν hνM ∘ₗ lam i ∘ₗ W.subtype
  have hinj : Function.Injective Λ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro ⟨a, haW⟩ ha
    rw [LinearMap.mem_ker] at ha
    have hmem : ∀ i ∈ (univ : Finset (Fin e)), lam i a ∈
        (augIdeal k r ^ (ν + 1)).map (Ideal.Quotient.mk (augIdeal k r ^ M)) := fun i _ =>
      mem_map_of_truncCoeff ν hνM (congrFun ha i)
    have hprod : ∏ i, lam i a = 0 :=
      prod_eq_zero_of_mem univ (ν + 1) (by
        rw [card_univ, Fintype.card_fin]; show e * ν + 1 ≤ (ν + 1) * e; nlinarith) _ hmem
    obtain ⟨n, hn⟩ := exists_norm_eq (k := k) (r := r) a
    -- `det M_g = d^e n`
    have hdet : (mulMatrix F (repA hu a) e).det = d ^ e * n := by
      apply IsFractionRing.injective 𝔅 𝕂
      have h1 := algebraMap_det_mulMatrix pb hF (by rw [primBasis_gen]; exact aeval_primPoly hu)
        hFe (repA hu a)
      rw [primBasis_gen, aeval_repA, IsScalarTower.algebraMap_apply 𝔅 𝕂 𝕃, map_mul,
        Algebra.norm_algebraMap, ← hn, he] at h1
      rw [h1, map_mul, map_pow]
    have hφn : φ n = 0 := by
      have h2 := map_det_mulMatrix φ.toRingHom hF hFe he0 (repA hu a) ρ hρ hρu
      rw [hdet] at h2
      change φ (d ^ e * n) = ∏ i, lam i a at h2
      rw [hprod, map_mul, map_pow] at h2
      exact (hφd.pow e).mul_right_eq_zero.mp h2
    have hhom := isHomogeneous_of_norm θ hθ (hW a haW) hn
    rw [he] at hhom
    have hn0 : n = 0 := eq_zero_of_specMap y M hy0 hhom (by
      rw [mul_comm]
      exact Nat.lt_succ_self _) hφn
    rw [hn0, map_zero, eq_comm, Algebra.norm_eq_zero_iff] at hn
    have : a = 0 := IsFractionRing.injective A 𝕃 (by rw [hn, map_zero])
    simp [this]
  have := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi_fintype] at this
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, card_expSet,
    Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
  rw [he]
  exact this

end

end SectionConjecture.Masser.Hilbert
