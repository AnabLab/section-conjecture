/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SectionConjecture.Standard.CyclotomicClassNumber.ZetaFactorization
import SectionConjecture.Standard.CyclotomicClassNumber.ZetaAux
import SectionConjecture.Standard.CyclotomicClassNumber.LFunctionBounds
import SectionConjecture.Standard.CyclotomicClassNumber.CMClassNumber
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

/-!
# The zeta function of a cyclotomic field of prime power conductor

For the `p ^ (k + 1)`-th cyclotomic field `K` we write `(s - 1) ζ_K(s)` as
`cycPhi p k a s = ∏ᵢ (1 - aᵢ ^ (-s))⁻¹ · (s - 1) L(1, s) · ∏_{χ ≠ 1} L(χ, s)` (product over the
nontrivial Dirichlet characters modulo `p ^ (k + 1)`), which continues it holomorphically to
`Re s > 0`, and we collect its properties: value at `1`, bound on `|s - 2| = 3/2`, zeros.
We also bound the residue of the Dedekind zeta function of the maximal real subfield
(`residue_maximalRealSubfield_le`).
-/

open NumberField Complex Metric DirichletCharacter

namespace SectionConjecture.Standard.CyclotomicClassNumber

variable (p : ℕ) [hp : Fact p.Prime] (k : ℕ)

open Classical in
/-- The analytic continuation of `(s - 1) ζ_K(s)` for the `p ^ (k + 1)`-th cyclotomic field,
given the norms `a` of its ramified primes. -/
noncomputable def cycPhi {m : ℕ} (a : Fin m → ℕ) (s : ℂ) : ℂ :=
  eulerProd a s * LFunctionTrivChar₁ (p ^ (k + 1)) s *
    ∏ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (p ^ (k + 1))), LFunction χ s

variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p ^ (k + 1)} ℚ K]

include hp in
/-- The `p ^ (k + 1)`-th cyclotomic field has degree `> 1` when `k ≥ 1`. -/
lemma one_lt_finrank_cyc (hk : 1 ≤ k) : 1 < Module.finrank ℚ K := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rw [IsCyclotomicExtension.Rat.finrank (p ^ (k + 1)) K, Nat.totient_prime_pow hp.out k.succ_pos,
    Nat.succ_sub_one]
  have h1 : 2 ≤ p ^ k := (hp.out.two_le).trans (Nat.le_self_pow (by omega) p)
  have h2 : 1 ≤ p - 1 := by have := hp.out.two_le; omega
  nlinarith

/-- For the `p ^ (k + 1)`-th cyclotomic field `K`, `(s - 1) ζ_K(s) = cycPhi p k a s` for
`Re s > 1`, for suitable norms `a` of ramified primes. -/
lemma exists_cycPhi (hk : 1 ≤ k) :
    ∃ (m : ℕ) (a : Fin m → ℕ), m ≤ Module.finrank ℚ K ∧ (∀ i, 2 ≤ a i) ∧
      ∀ s : ℂ, 1 < s.re → cycPhi p k a s = (s - 1) * dedekindZeta K s := by
  classical
  have := IsCyclotomicExtension.isAbelianGalois {p ^ (k + 1)} ℚ K
  obtain ⟨m, a, hm, ha, heq⟩ := dedekindZeta_eq_prod p k K K (one_lt_finrank_cyc p k K hk)
  refine ⟨m, a, hm, ha, fun s hs => ?_⟩
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
  rw [heq s hs, Fintype.prod_bijective _ (dirichletOfGal_bijective_self p k K) _
    (fun χ => LFunction χ s) (fun _ => rfl), ← Finset.mul_prod_erase Finset.univ
      (fun χ : DirichletCharacter ℂ (p ^ (k + 1)) => LFunction χ s) (Finset.mem_univ 1),
    cycPhi, eulerProd, show LFunctionTrivChar₁ (p ^ (k + 1)) s =
      (s - 1) * LFunctionTrivChar (p ^ (k + 1)) s from Function.update_of_ne hs1 _ _]
  ring


omit [NumberField K] [IsCyclotomicExtension {p ^ (k + 1)} ℚ K] in
include hp in
/-- The function `(s - 1) L(1_{p ^ (k + 1)}, s)` does not depend on `k`. -/
lemma LFunctionTrivChar₁_prime_pow :
    LFunctionTrivChar₁ (p ^ (k + 1)) = LFunctionTrivChar₁ p := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hpf : (p ^ (k + 1)).primeFactors = p.primeFactors := by
    rw [Nat.primeFactors_prime_pow k.succ_ne_zero hp.out, hp.out.primeFactors]
  funext s
  rcases eq_or_ne s 1 with rfl | hs
  · simp only [Function.update_self, hpf]
  · simp only [LFunctionTrivChar₁, Function.update_of_ne hs]
    rw [LFunctionTrivChar_eq_mul_riemannZeta hs, LFunctionTrivChar_eq_mul_riemannZeta hs, hpf]


section Phi

variable {p k} {m : ℕ} {a : Fin m → ℕ}

open Classical in
include hp in
/-- `cycPhi p k a` is holomorphic on `Re s > 0`. -/
lemma differentiableOn_cycPhi (ha : ∀ i, 2 ≤ a i) :
    DifferentiableOn ℂ (cycPhi p k a) {s | 0 < s.re} := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  refine ((differentiableOn_eulerProd ha).mul
    (differentiable_LFunctionTrivChar₁ _).differentiableOn).mul ?_
  intro s _
  refine DifferentiableAt.differentiableWithinAt ?_
  refine (DifferentiableAt.finsetProd (u := Finset.univ.erase 1)
    (f := fun χ (s : ℂ) => LFunction χ s) fun χ hχ => ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => by simp only [Finset.prod_apply]; convert rfl)
  exact (differentiable_LFunction (Finset.ne_of_mem_erase hχ)).differentiableAt

omit [IsCyclotomicExtension {p ^ (k + 1)} ℚ K] in
include hp in
/-- The value of `cycPhi p k a` at `1` is the residue of `ζ_K`. -/
lemma cycPhi_one (ha : ∀ i, 2 ≤ a i)
    (heq : ∀ s : ℂ, 1 < s.re → cycPhi p k a s = (s - 1) * dedekindZeta K s) :
    cycPhi p k a 1 = dedekindZeta_residue K := by
  refine eq_residue_of_continuousAt K ?_ fun s hs => heq s (by simpa using hs)
  exact ((differentiableOn_cycPhi ha).differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp))).continuousAt

/-- Points of the circle `|s - 2| = 3/2` have real part at least `1/2`. -/
lemma re_ge_of_mem_sphere {s : ℂ} (hs : s ∈ sphere (2 : ℂ) (3 / 2)) : 1 / 2 ≤ s.re := by
  rw [mem_sphere, dist_eq] at hs
  have := Complex.abs_re_le_norm (s - 2)
  rw [hs, Complex.sub_re, abs_le] at this
  norm_num at this
  linarith [this.1]

/-- Points of the circle `|s - 2| = 3/2` have norm at most `7/2`. -/
lemma norm_le_of_mem_sphere {s : ℂ} (hs : s ∈ sphere (2 : ℂ) (3 / 2)) : ‖s‖ ≤ 7 / 2 := by
  rw [mem_sphere, dist_eq] at hs
  calc ‖s‖ = ‖(s - 2) + 2‖ := by ring_nf
    _ ≤ ‖s - 2‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
    _ = 7 / 2 := by rw [hs]; norm_num

include hp in
/-- The entire function `(s - 1) L(1_{p ^ (k + 1)}, s)` is bounded on the circle
`|s - 2| = 3/2`, uniformly in `k`. -/
lemma exists_bound_LFunctionTrivChar₁ : ∃ C : ℝ, 1 ≤ C ∧ ∀ k : ℕ, ∀ s ∈ sphere (2 : ℂ) (3 / 2),
    ‖LFunctionTrivChar₁ (p ^ (k + 1)) s‖ ≤ C := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨C, hC⟩ := (isCompact_sphere (2 : ℂ) (3 / 2)).exists_bound_of_continuousOn
    (differentiable_LFunctionTrivChar₁ p).continuous.continuousOn
  refine ⟨max C 1, le_max_right _ _, fun k s hs => ?_⟩
  rw [LFunctionTrivChar₁_prime_pow p k]
  exact (hC s hs).trans (le_max_left _ _)

open Classical in
include hp in
/-- A bound for `cycPhi p k a` on the circle `|s - 2| = 3/2`. -/
lemma norm_cycPhi_le (ha : ∀ i, 2 ≤ a i) {C : ℝ} (hC1 : 1 ≤ C)
    (hC : ∀ s ∈ sphere (2 : ℂ) (3 / 2), ‖LFunctionTrivChar₁ (p ^ (k + 1)) s‖ ≤ C)
    {s : ℂ} (hs : s ∈ sphere (2 : ℂ) (3 / 2)) :
    ‖cycPhi p k a s‖ ≤ 4 ^ m * C * (7 * (p ^ (k + 1) : ℕ)) ^ (p ^ (k + 1)).totient := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hre := re_ge_of_mem_sphere hs
  have hq : (1 : ℝ) ≤ (p ^ (k + 1) : ℕ) := by exact_mod_cast NeZero.one_le
  rw [cycPhi, norm_mul, norm_mul, norm_prod]
  have hL : ∏ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (p ^ (k + 1))),
      ‖LFunction χ s‖ ≤ (7 * (p ^ (k + 1) : ℕ)) ^ (p ^ (k + 1)).totient := by
    calc ∏ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (p ^ (k + 1))), ‖LFunction χ s‖
        ≤ ∏ _χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (p ^ (k + 1))),
            (7 * (p ^ (k + 1) : ℕ) : ℝ) := by
          refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun χ hχ => ?_
          refine (norm_LFunction_le χ (Finset.ne_of_mem_erase hχ) (by linarith)).trans ?_
          rw [div_le_iff₀ (by linarith)]
          have := norm_le_of_mem_sphere hs
          nlinarith
      _ = (7 * (p ^ (k + 1) : ℕ)) ^ (Finset.univ.erase
            (1 : DirichletCharacter ℂ (p ^ (k + 1)))).card := Finset.prod_const _
      _ ≤ (7 * (p ^ (k + 1) : ℕ)) ^ (p ^ (k + 1)).totient := by
          refine pow_le_pow_right₀ (by linarith) ?_
          refine (Finset.card_erase_le).trans (le_of_eq ?_)
          rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
            DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have hE := norm_eulerProd_le_four_pow ha hre
  have h0 : 0 ≤ ∏ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (p ^ (k + 1))),
      ‖LFunction χ s‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  calc ‖eulerProd a s‖ * ‖LFunctionTrivChar₁ (p ^ (k + 1)) s‖ * _
      ≤ 4 ^ m * C * (7 * (p ^ (k + 1) : ℕ)) ^ (p ^ (k + 1)).totient := by
        gcongr
        exact hC s hs

include hp in
open Classical in
/-- The zeros of `cycPhi p k a` in `Re s > 0`. -/
lemma cycPhi_eq_zero_iff (ha : ∀ i, 2 ≤ a i) {s : ℂ} (hs : 0 < s.re) :
    cycPhi p k a s = 0 ↔ LFunctionTrivChar₁ p s = 0 ∨
      ∃ χ : DirichletCharacter ℂ (p ^ (k + 1)), χ ≠ 1 ∧ LFunction χ s = 0 := by
  rw [cycPhi, mul_eq_zero, mul_eq_zero, LFunctionTrivChar₁_prime_pow p k, Finset.prod_eq_zero_iff]
  simp only [eulerProd_ne_zero ha hs, false_or, Finset.mem_erase, Finset.mem_univ, and_true]

include hp in
/-- A zero of `cycPhi p k a` in `Re s > 0` is a zero of `cycPhi p k' a'` for every `k' ≥ k`. -/
lemma cycPhi_eq_zero_of_le {k' : ℕ} (hkk : k ≤ k') {m' : ℕ} {a' : Fin m' → ℕ}
    (ha : ∀ i, 2 ≤ a i) (ha' : ∀ i, 2 ≤ a' i) {s : ℂ} (hs : 0 < s.re)
    (h : cycPhi p k a s = 0) : cycPhi p k' a' s = 0 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rw [cycPhi_eq_zero_iff ha hs] at h
  rw [cycPhi_eq_zero_iff ha' hs]
  rcases h with h | ⟨χ, hχ, hL⟩
  · exact Or.inl h
  · have hdvd : p ^ (k + 1) ∣ p ^ (k' + 1) := Nat.pow_dvd_pow p (by omega)
    refine Or.inr ⟨changeLevel hdvd χ, fun h1 => hχ ((changeLevel_eq_one_iff hdvd).mp h1), ?_⟩
    rw [LFunction_changeLevel hdvd χ (Or.inl hχ), hL, zero_mul]

end Phi


section RealSubfield

variable [IsCMField K]

local notation3 "K⁺" => maximalRealSubfield K

omit [NumberField K] [IsCMField K] in
include hp in
/-- `φ(p ^ (k + 1)) ≥ 4` for `k ≥ 2`. -/
lemma four_le_totient (hk : 2 ≤ k) : 4 ≤ (p ^ (k + 1)).totient := by
  rw [Nat.totient_prime_pow hp.out k.succ_pos, Nat.succ_sub_one]
  have h1 : 4 ≤ p ^ k := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      _ ≤ p ^ k := Nat.pow_le_pow_left hp.out.two_le k
  have h2 : 1 ≤ p - 1 := by have := hp.out.two_le; omega
  nlinarith

omit [IsCyclotomicExtension {p ^ (k + 1)} ℚ K] in
/-- A CM field has twice the degree of its maximal real subfield. -/
lemma finrank_eq_two_mul_finrank_maximalRealSubfield :
    Module.finrank ℚ K = 2 * Module.finrank ℚ K⁺ := by
  rw [← Module.finrank_mul_finrank ℚ K⁺ K, Algebra.IsQuadraticExtension.finrank_eq_two K⁺ K,
    mul_comm]

include hp in
/-- The maximal real subfield of the `p ^ (k + 1)`-th cyclotomic field is not `ℚ` for `k ≥ 2`. -/
lemma one_lt_finrank_maximalRealSubfield (hk : 2 ≤ k) : 1 < Module.finrank ℚ K⁺ := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have h := finrank_eq_two_mul_finrank_maximalRealSubfield K
  rw [IsCyclotomicExtension.Rat.finrank (p ^ (k + 1)) K] at h
  have := four_le_totient p k hk
  omega

include hp in
/-- **Upper bound for the residue of `ζ_{K⁺}`.** -/
theorem residue_maximalRealSubfield_le (hk : 2 ≤ k) :
    dedekindZeta_residue K⁺ ≤
      (2 * (1 + Real.log (p ^ (k + 1) : ℕ))) ^ Module.finrank ℚ K⁺ := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have := IsCyclotomicExtension.isAbelianGalois {p ^ (k + 1)} ℚ K
  have : IsAbelianGalois ℚ K⁺ := IsAbelianGalois.tower_bot ℚ K⁺ K
  have hF := one_lt_finrank_maximalRealSubfield p k K hk
  obtain ⟨m, a, hm, ha, heq⟩ := dedekindZeta_eq_prod p k K K⁺ hF
  set ψ := dirichletOfGal p k K K⁺
  set Φ : ℂ → ℂ := fun s => eulerProd a s * LFunctionTrivChar₁ (p ^ (k + 1)) s *
    ∏ χ ∈ Finset.univ.erase (1 : Gal(K⁺/ℚ) →* ℂˣ), LFunction (ψ χ) s with hΦ
  have hψ : ∀ χ ∈ Finset.univ.erase (1 : Gal(K⁺/ℚ) →* ℂˣ), ψ χ ≠ 1 := fun χ hχ h =>
    Finset.ne_of_mem_erase hχ (dirichletOfGal_injective p k K K⁺
      (h.trans (dirichletOfGal_one p k K K⁺).symm))
  have hcont : ContinuousAt Φ 1 := by
    refine ContinuousAt.mul (ContinuousAt.mul ?_
      (differentiable_LFunctionTrivChar₁ _).continuous.continuousAt) ?_
    · exact ((differentiableOn_eulerProd ha).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp))).continuousAt
    · exact (continuous_finsetProd (Finset.univ.erase 1) fun χ hχ =>
        (differentiable_LFunction (hψ χ hχ)).continuous).continuousAt
  have h1 := eq_residue_of_continuousAt K⁺ hcont fun s hs => by
    have hs1 : (s : ℂ) ≠ 1 := by exact_mod_cast hs.ne'
    rw [heq s (by simpa using hs), ← Finset.mul_prod_erase Finset.univ
      (fun χ : Gal(K⁺/ℚ) →* ℂˣ => LFunction (ψ χ) s) (Finset.mem_univ 1), hΦ]
    dsimp only
    rw [show LFunctionTrivChar₁ (p ^ (k + 1)) s = (s - 1) * LFunctionTrivChar (p ^ (k + 1)) s
        from Function.update_of_ne hs1 _ _, eulerProd]
    simp only [ψ, dirichletOfGal_one]
    ring
  set N := Module.finrank ℚ K⁺
  have hq : (1 : ℝ) ≤ (p ^ (k + 1) : ℕ) := by exact_mod_cast NeZero.one_le
  have hlog : 0 ≤ Real.log (p ^ (k + 1) : ℕ) := Real.log_nonneg hq
  have hE : ‖LFunctionTrivChar₁ (p ^ (k + 1)) 1‖ ≤ 1 := by
    simp only [LFunctionTrivChar₁, Function.update_self]
    rw [norm_prod]
    refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun ℓ hℓ => ?_
    have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast (Nat.prime_of_mem_primeFactors hℓ).one_le
    rw [show (1 : ℂ) - (ℓ : ℂ)⁻¹ = ((1 - (ℓ : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hℓ1))]
    linarith [inv_nonneg.mpr (zero_le_one.trans hℓ1)]
  have hL : ∏ χ ∈ Finset.univ.erase (1 : Gal(K⁺/ℚ) →* ℂˣ), ‖LFunction (ψ χ) 1‖ ≤
      (1 + Real.log (p ^ (k + 1) : ℕ)) ^ N := by
    calc ∏ χ ∈ Finset.univ.erase (1 : Gal(K⁺/ℚ) →* ℂˣ), ‖LFunction (ψ χ) 1‖
        ≤ ∏ _χ ∈ Finset.univ.erase (1 : Gal(K⁺/ℚ) →* ℂˣ), (1 + Real.log (p ^ (k + 1) : ℕ)) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun χ hχ =>
            norm_LFunction_one_le _ (hψ χ hχ)
      _ = (1 + Real.log (p ^ (k + 1) : ℕ)) ^ (Finset.univ.erase
            (1 : Gal(K⁺/ℚ) →* ℂˣ)).card := Finset.prod_const _
      _ ≤ (1 + Real.log (p ^ (k + 1) : ℕ)) ^ N := by
          refine pow_le_pow_right₀ (by linarith) ((Finset.card_erase_le).trans (le_of_eq ?_))
          rw [Finset.card_univ, ← Nat.card_eq_fintype_card, card_galoisCharacter]
  have hR : ‖eulerProd a 1‖ ≤ 2 ^ N :=
    (norm_eulerProd_one_le ha).trans (pow_le_pow_right₀ (by norm_num) hm)
  have hpos := dedekindZeta_residue_pos K⁺
  calc dedekindZeta_residue K⁺ = ‖Φ 1‖ := by
        rw [h1, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    _ = ‖eulerProd a 1‖ * ‖LFunctionTrivChar₁ (p ^ (k + 1)) 1‖ *
          ∏ χ ∈ Finset.univ.erase (1 : Gal(K⁺/ℚ) →* ℂˣ), ‖LFunction (ψ χ) 1‖ := by
        rw [hΦ]
        simp only [norm_mul, norm_prod]
    _ ≤ 2 ^ N * 1 * (1 + Real.log (p ^ (k + 1) : ℕ)) ^ N := by
        gcongr
    _ = (2 * (1 + Real.log (p ^ (k + 1) : ℕ))) ^ N := by rw [mul_one, mul_pow]

end RealSubfield

end SectionConjecture.Standard.CyclotomicClassNumber
