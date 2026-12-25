import SectionConjecture.Standard.LocalTateH1Finite
import SectionConjecture.Standard.TateLevelSequence

/-!
# The rank of `H¹(G_L, T_pA)` over a finite extension of `ℚ_p`

For an abelian variety `A` of dimension `g` and a finite extension `L` of `ℚ_p`,
`H¹(G_L, T_pA)` has rank `2g [L : ℚ_p]` over `ℤ_p` (`finrank_tateRep_H1_eq`). This is Tate's
local Euler characteristic formula for `V_pA`, whose `H⁰` and `H²` vanish.
-/

open TauCeti SAV Module

namespace SectionConjecture.Standard

noncomputable section

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [CharZero k] (A : AbVar k) (L : Type)
  [Field L] [Algebra k L] [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L]

/-- **Standard result.** `H¹(G_L, T_pA)` has rank `2g [L : ℚ_p]` over `ℤ_p`, for `L` finite over
`ℚ_p` and `g = dim A`. This is Tate's local Euler characteristic formula
`dim H⁰ - dim H¹ + dim H² = -[L : ℚ_p] dim V` for `V = V_pA`, of dimension `2g`, whose `H⁰` and
`H²` vanish (`subsingleton_tateRep_H0`, `exists_nsmul_eq_zero_tateRep_H2`); it follows from the
formula for the finite modules `A[p^n]` (J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed.,
I.2.8; J.-P. Serre, *Galois Cohomology*, II.5.7, Theorem 5) by passing to the limit over `n`
(J. Tate, *Relations between K₂ and Galois cohomology*, Invent. Math. 36 (1976), §2). In Lean:
`#H¹(A[p^n]) = #H⁰(A[p^n]) · #H²(A[p^n]) · p^{2gn [L : ℚ_p]}` by
`card_continuousCohomology_one_padic`, with bounded `H⁰` and `H²` (`TateLevels.exists_card_H0_le`,
`TateLevels.exists_card_H2_le`); the sequence `0 → T_pA → T_pA → A[p^n] → 0` gives
`H¹(T_pA)/p^n ↪ H¹(A[p^n])` with cokernel in `H²(G_L, T_pA)`, which is finite, being a limit of
the bounded `H²(A[p^n])`. Searched Mathlib, TauCeti and openai/math: none has the Euler
characteristic formula for `ℓ`-adic coefficients.
Proof: from `card_continuousCohomology_one_padic` and `TateLevels.exists_connecting_proj`. -/
theorem finrank_tateRep_H1_eq :
    finrank ℤ_[p] (continuousCohomology 1 (tateRep A L p)) = 2 * A.dimNat * finrank ℚ_[p] L := by
  let := TauCeti.finiteExtensionValuativeRel ℚ_[p] L
  let := TauCeti.finiteExtensionNormedFieldTopology ℚ_[p] L
  have := TauCeti.finiteExtension_isNonarchimedeanLocalField ℚ_[p] L
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ_[p] L).injective
  have := finite_tateRep_H1 A L p
  set r := finrank ℤ_[p] (continuousCohomology 1 (tateRep A L p))
  set e := 2 * A.dimNat * finrank ℚ_[p] L with he
  let E := ContCohomology.restrictScalarsIntEquiv (tateRep A L p) 1
  obtain ⟨C, hC⟩ := exists_card_range_le_of_ker_eq_pow_nsmul (p := p)
    (continuousCohomology 1 (tateRep A L p))
  obtain ⟨B₀, hB₀⟩ := TateLevels.exists_card_H0_le A L p
  obtain ⟨B₂, hB₂⟩ := TateLevels.exists_card_H2_le A L p
  have hM (n : ℕ) : IsFiniteDiscrete L (TateLevels.levelZ A L p n) := by
    have h := TateLevels.isFiniteDiscreteRep_levelZ A L p n
    exact ⟨h.finite, h.discrete, h.continuous_action⟩
  have hfin (i n : ℕ) : Finite (continuousCohomology i (TateLevels.levelZ A L p n)) :=
    finite_continuousCohomology_padic p L _ (hM n) i
  obtain ⟨hT2, hT2B⟩ := TateLevels.finite_tateZ_H2_of_forall_card_le A L p (hfin 2) B₂ hB₂
  -- `p^{nr} ≍ #(H¹(T_pA)/p^n) ≍ #H¹(A[p^n]) ≍ p^{ne}`, up to factors independent of `n`
  have key (n : ℕ) :
      p ^ (n * r) ≤ B₀ * B₂ * p ^ (n * e) ∧ p ^ (n * e) ≤ C * B₂ * p ^ (n * r) := by
    have := hfin 0 n
    have := hfin 1 n
    have := hfin 2 n
    have heuler : Nat.card (continuousCohomology 1 (TateLevels.levelZ A L p n)) =
        Nat.card (continuousCohomology 0 (TateLevels.levelZ A L p n)) *
          Nat.card (continuousCohomology 2 (TateLevels.levelZ A L p n)) * p ^ (n * e) := by
      rw [card_continuousCohomology_one_padic p L _ (hM n),
        show Nat.card (TateLevels.levelZ A L p n) = _ from
          card_tateModuleLevel_eq A (AlgebraicClosure L) p n, ← pow_mul,
        padicValNat.prime_pow, show finrank ℚ_[p] L * (n * (2 * A.dimNat)) = n * e by
          rw [he]; ring]
    let π : continuousCohomology 1 (tateRep A L p) →+
        continuousCohomology 1 (TateLevels.levelZ A L p n) :=
      AddMonoidHom.mk' (fun x ↦ ContinuousCohomology.coeffMap (TateLevels.proj A L p n) 1
        (E.symm x)) fun x y ↦ by simp [map_add]
    have hker (x : continuousCohomology 1 (tateRep A L p)) : π x = 0 ↔ ∃ y, p ^ n • y = x := by
      constructor
      · intro hx
        obtain ⟨y, hy⟩ :=
          TateLevels.exists_pow_nsmul_eq_of_coeffMap_proj_eq_zero A L p n 1 (E.symm x) hx
        exact ⟨E y, by rw [← map_nsmul, hy, AddEquiv.apply_symm_apply]⟩
      · rintro ⟨y, rfl⟩
        change ContinuousCohomology.coeffMap (TateLevels.proj A L p n) 1 (E.symm (p ^ n • y)) = 0
        rw [map_nsmul]
        exact TateLevels.coeffMap_proj_pow_nsmul A L p n 1 _
    obtain ⟨-, hlow, hup⟩ := hC n π hker
    obtain ⟨δ, hδ⟩ := TateLevels.exists_connecting_proj A L p n 1
    have : Finite (continuousCohomology (1 + 1) (TateLevels.tateZ A L p)) := hT2
    have h1 : Nat.card (continuousCohomology 1 (TateLevels.levelZ A L p n)) ≤
        Nat.card π.range * Nat.card (continuousCohomology 2 (TateLevels.tateZ A L p)) :=
      natCard_le_natCard_mul_of_ker_le π.range δ fun w hw ↦ by
        obtain ⟨y, hy⟩ := hδ w hw
        refine ⟨E y, ?_⟩
        change ContinuousCohomology.coeffMap (TateLevels.proj A L p n) 1 (E.symm (E y)) = w
        rw [AddEquiv.symm_apply_apply, hy]
    have h2 : Nat.card π.range ≤ Nat.card (continuousCohomology 1 (TateLevels.levelZ A L p n)) :=
      Nat.card_le_card_of_injective _ Subtype.val_injective
    have h0pos : 0 < Nat.card (continuousCohomology 0 (TateLevels.levelZ A L p n)) := Nat.card_pos
    have h2pos : 0 < Nat.card (continuousCohomology 2 (TateLevels.levelZ A L p n)) := Nat.card_pos
    constructor
    · calc p ^ (n * r) ≤ Nat.card π.range := hlow
        _ ≤ _ := h2
        _ = _ := heuler
        _ ≤ B₀ * B₂ * p ^ (n * e) := Nat.mul_le_mul (Nat.mul_le_mul (hB₀ n) (hB₂ n)) le_rfl
    · calc p ^ (n * e) ≤ Nat.card (continuousCohomology 0 (TateLevels.levelZ A L p n)) *
            Nat.card (continuousCohomology 2 (TateLevels.levelZ A L p n)) * p ^ (n * e) :=
          Nat.le_mul_of_pos_left _ (Nat.mul_pos h0pos h2pos)
        _ = _ := heuler.symm
        _ ≤ _ := h1
        _ ≤ C * p ^ (n * r) * B₂ := Nat.mul_le_mul hup hT2B
        _ = C * B₂ * p ^ (n * r) := by ring
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  exact le_antisymm (le_of_forall_pow_mul_le hp fun n ↦ (key n).1)
    (le_of_forall_pow_mul_le hp fun n ↦ (key n).2)

end

end SectionConjecture.Standard
