/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.NumberField.Discriminant.Different

/-!
# A lower bound for the class number of a CM field

Let `K` be a CM field with maximal real subfield `K⁺`. Comparing the analytic class number
formulas of `K` and `K⁺` (Mathlib's `NumberField.dedekindZeta_residue`) by means of the regulator
relation `R_K / R_{K⁺} = 2 ^ (r - 1) / Q` for CM fields gives

`h_K ≥ κ_K √|d_K| / ((2π) ^ r κ_{K⁺} √|d_{K⁺}|)`,

where `κ` denotes the residue of the Dedekind zeta function at `s = 1` and `r` is the number of
complex places of `K`. See L. C. Washington, *Introduction to Cyclotomic Fields*, §4.3.
-/

open NumberField NumberField.InfinitePlace NumberField.Units

namespace SectionConjecture.Standard.CyclotomicClassNumber

variable (K : Type*) [Field K] [NumberField K] [IsCMField K]

local notation3 "K⁺" => maximalRealSubfield K

/-- A totally real number field has at most two roots of unity. -/
theorem torsionOrder_le_two_of_isTotallyReal (F : Type*) [Field F] [NumberField F]
    [IsTotallyReal F] : torsionOrder F ≤ 2 := by
  by_contra! h
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := torsion F)
  have hprim : IsPrimitiveRoot ((g : (𝓞 F)ˣ) : F) (torsionOrder F) := by
    have h1 : IsPrimitiveRoot g (torsionOrder F) := by
      rw [torsionOrder, ← hg]; exact IsPrimitiveRoot.orderOf g
    have h2 := h1.map_of_injective (f := (torsion F).subtype) Subtype.val_injective
    have h3 := h2.map_of_injective (f := Units.coeHom (𝓞 F)) Units.val_injective
    exact h3.map_of_injective (f := algebraMap (𝓞 F) F) (RingOfIntegers.coe_injective)
  have h0 := IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt h hprim
  have hpos : 0 < nrRealPlaces F := by
    rw [← IsTotallyReal.finrank]; exact Module.finrank_pos
  omega

/-- **Class number lower bound for CM fields.** -/
theorem div_le_classNumber :
    dedekindZeta_residue K * Real.sqrt |(discr K : ℝ)| /
        ((2 * Real.pi) ^ nrComplexPlaces K * dedekindZeta_residue K⁺ *
          Real.sqrt |(discr K⁺ : ℝ)|) ≤ classNumber K := by
  set r := nrComplexPlaces K with hr
  have hcardK : Fintype.card (InfinitePlace K) = r := by
    rw [card_eq_nrRealPlaces_add_nrComplexPlaces, IsTotallyComplex.nrRealPlaces_eq_zero K,
      zero_add]
  have hcardKp : Fintype.card (InfinitePlace K⁺) = nrRealPlaces K⁺ := by
    rw [card_eq_nrRealPlaces_add_nrComplexPlaces, IsTotallyReal.nrComplexPlaces_eq_zero,
      add_zero]
  have hrKp : nrRealPlaces K⁺ = r := by
    rw [← hcardKp, IsCMField.card_infinitePlace_eq_card_infinitePlace K, hcardK]
  have hr1 : 1 ≤ r := by
    have : 0 < Module.finrank ℚ K := Module.finrank_pos
    rw [IsTotallyComplex.finrank K] at this
    omega
  have hrank : rank K + 1 = r := by
    rw [rank, hcardK]; omega
  have hreg := IsCMField.regulator_div_regulator_eq_two_pow_mul_indexRealUnits_inv K
  set Q := IsCMField.indexRealUnits K
  have hQ : (1 : ℝ) ≤ Q := by
    rcases IsCMField.indexRealUnits_eq_one_or_two K with h | h <;> simp [Q, h]
  have hRp := regulator_pos K⁺
  have hRK : regulator K = regulator K⁺ * 2 ^ rank K / Q := by
    rw [div_eq_iff hRp.ne'] at hreg; rw [hreg]; field_simp
  have hwp : (torsionOrder K⁺ : ℝ) ≤ 2 := by
    exact_mod_cast torsionOrder_le_two_of_isTotallyReal K⁺
  have hw : (1 : ℝ) ≤ torsionOrder K := by exact_mod_cast torsionOrder_pos K
  have hhp : (1 : ℝ) ≤ classNumber K⁺ := by exact_mod_cast classNumber_pos K⁺
  have hwp0 : (0 : ℝ) < torsionOrder K⁺ := by exact_mod_cast torsionOrder_pos K⁺
  have hdK : 0 < Real.sqrt |(discr K : ℝ)| :=
    Real.sqrt_pos.mpr (abs_pos.mpr (by exact_mod_cast discr_ne_zero K))
  have hdKp : 0 < Real.sqrt |(discr K⁺ : ℝ)| :=
    Real.sqrt_pos.mpr (abs_pos.mpr (by exact_mod_cast discr_ne_zero K⁺))
  rw [dedekindZeta_residue_def, dedekindZeta_residue_def, IsTotallyComplex.nrRealPlaces_eq_zero K,
    IsTotallyReal.nrComplexPlaces_eq_zero (K := K⁺), hrKp, ← hr, hRK]
  have h2 : (2 : ℝ) ^ r = 2 ^ rank K * 2 := by rw [← hrank, pow_succ]
  rw [h2]
  have hP : 0 < (2 * Real.pi) ^ r := by positivity
  have hT : (0 : ℝ) < 2 ^ rank K := by positivity
  have hh : (0 : ℝ) ≤ classNumber K := by positivity
  generalize (2 * Real.pi) ^ r = P at *
  generalize regulator K⁺ = R at *
  generalize (2 : ℝ) ^ rank K = T at *
  generalize Real.sqrt |(discr K : ℝ)| = D at *
  generalize Real.sqrt |(discr K⁺ : ℝ)| = Dp at *
  generalize (classNumber K : ℝ) = h at *
  generalize (classNumber K⁺ : ℝ) = hp at *
  generalize (torsionOrder K : ℝ) = w at *
  generalize (torsionOrder K⁺ : ℝ) = wp at *
  generalize (Q : ℝ) = q at *
  have e : 2 ^ 0 * P * (R * T / q) * h / (w * D) * D /
      (P * (T * 2 * (2 * Real.pi) ^ 0 * R * hp / (wp * Dp)) * Dp) =
      h * (wp / (2 * (q * w * hp))) := by
    field_simp
  rw [e]
  refine mul_le_of_le_one_right hh ((div_le_one (by positivity)).mpr ?_)
  have : 1 ≤ q * w * hp := by
    have := mul_le_mul hQ hw zero_le_one (by linarith)
    nlinarith
  linarith

/-- The discriminant of the maximal real subfield of a CM field `K` satisfies
`|d_{K⁺}| ^ 2 ≤ |d_K|` (tower formula for discriminants). -/
theorem natAbs_discr_maximalRealSubfield_sq_le :
    (discr K⁺).natAbs ^ 2 ≤ (discr K).natAbs := by
  have := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K⁺ (𝓞 K⁺) K (𝓞 K)
  rw [Algebra.IsQuadraticExtension.finrank_eq_two K⁺ K] at this
  rw [this]
  apply Nat.le_mul_of_pos_left
  rw [Nat.pos_iff_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]
  exact differentIdeal_ne_bot

end SectionConjecture.Standard.CyclotomicClassNumber
