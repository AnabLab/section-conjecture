import SectionConjecture.LogBound.JointPlan.Centres.Minors
import SectionConjecture.LogBound.JointPlan.Centres.UniformOutputs

/-!
# Bounded right inverses of the rescaled effects of the restrictions

Lemma 17.1, the upper rows `I`, `P_c`, `C` and `CX` (trrank 200–207). At every active step,
`Extension.outputSections'` takes a right inverse of the rescaled effect `weff₀ ∘ keep` of the
restriction on its range, bounded by the conversion bound. This file supplies it for the four
restrictions on which it is used.

* `.constant` (`P_c`) and `.scalar` with `C` only: the range is the line of the constant column,
  and reading the constant coefficient gives a right inverse with bound one. Every conversion
  bound is at least one (`Conversion.one_le`).
-/

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open Equations.Jet MvPolynomial
open OAI.NumberTheory.Transcendence PeriodBounds Groups

variable {S : MarkedWires.Shape} {h d R : ℕ} {H : Ranks.Hodge h d R}

/-- A conversion bound is at least one, since it bounds the time centre and its inverse. -/
theorem Conversion.one_le {A : HodgeData S H} {b : Location A false} {E : Extension b} {B : ℝ}
    (hconv : Conversion E B) : 1 ≤ B := by
  have h0 : 0 ≤ B := (norm_nonneg _).trans hconv.time.1
  have h1 : ‖b.theta‖ * ‖b.theta⁻¹‖ = 1 := by
    rw [← norm_mul, mul_inv_cancel₀ b.theta_ne, norm_one]
  have h2 := mul_le_mul hconv.time.1 hconv.time.2 (norm_nonneg _) h0
  nlinarith

namespace Outputs

/-! ### The constant coefficient -/

/-- The constant coefficient of the point part of a joint jet. -/
def constCoeff (σ : Type) [Finite σ] (n : ℕ) : Ambient.Joint σ n →ₗ[ℂ] ℂ :=
  LinearMap.proj (⟨0, by simp⟩ : Low σ (n + 1)) ∘ₗ LinearMap.fst ℂ _ _ ∘ₗ jointCoeff σ n

theorem constCoeff_constantColumn (σ : Type) [Finite σ] (n : ℕ) (t : ℂ) :
    constCoeff σ n (JetArc.constantColumn σ n t) = t := by
  change jetCoeff σ (n + 1) (algebraMap ℂ (Ambient.Space ℂ σ (n + 1)) t) ⟨0, by simp⟩ = t
  rw [← (Ambient.proj ℂ σ (n + 1)).commutes t, jetCoeff_proj]
  simp

theorem norm_constCoeff_le {σ : Type} [Finite σ] {n : ℕ} (y : Ambient.Joint σ n) :
    ‖constCoeff σ n y‖ ≤ ‖jointCoeff σ n y‖ :=
  (norm_le_pi_norm (jointCoeff σ n y).1 _).trans (norm_fst_le _)

/-! ### The rescaled effect of a restriction -/

/-- The rescaled effect of a restriction, block by block. -/
theorem weff₀_keep_eq (A : HodgeData S H) (i : Fin R) (mode : Preliminary)
    (keepI keepC keepX : Bool) (q : Param S h d R → ℂ) :
    weff₀ A i (keep mode keepI keepC keepX q) =
      (keepP mode * Param.P q (DigitBlocks.origin h d) + flag keepC * Param.c q) •
        JetArc.constantColumn A.jets.pointVariables.α i.val 1 +
      ∑ j, (keepE mode keepI * Param.I q j) •
        JetArc.polynomialColumn A.jets.common (A.jets.equationColumn j) +
      ∑ j, (flag keepX * Param.x q j) • col₀ A i j := by
  change (Param.P (keep mode keepI keepC keepX q) (DigitBlocks.origin h d) +
      Param.c (keep mode keepI keepC keepX q)) •
        JetArc.constantColumn A.jets.pointVariables.α i.val 1 +
    ∑ j, Param.I (keep mode keepI keepC keepX q) j •
      JetArc.polynomialColumn A.jets.common (A.jets.equationColumn j) +
    ∑ j, Param.x (keep mode keepI keepC keepX q) j • col₀ A i j = _
  rw [P_keep, I_keep, c_keep, x_keep, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
  rfl

/-- A restriction whose rescaled effect is a multiple of the constant column has a right
inverse with bound one: read the constant coefficient. -/
theorem exists_inverse_of_constantColumn (A : HodgeData S H) (i : Fin R) {mode : Preliminary}
    {keepI keepC keepX : Bool}
    (hW : ∀ q, ∃ s : ℂ, weff₀ A i (keep mode keepI keepC keepX q) =
      s • JetArc.constantColumn A.jets.pointVariables.α i.val 1)
    (u : Param S h d R → ℂ) (hu : weff₀ A i (keep mode keepI keepC keepX u) =
      JetArc.constantColumn A.jets.pointVariables.α i.val 1) (hu1 : ‖u‖ ≤ 1)
    {B : ℝ} (hB : 1 ≤ B) :
    ∃ G : Ambient.Joint A.jets.pointVariables.α i.val →ₗ[ℂ] (Param S h d R → ℂ),
      (∀ y ∈ LinearMap.range (weff₀ A i ∘ₗ keep mode keepI keepC keepX),
        weff₀ A i (keep mode keepI keepC keepX (G y)) = y) ∧
      ∀ y, ‖G y‖ ≤ B * ‖jointCoeff A.jets.pointVariables.α i.val y‖ := by
  refine ⟨(constCoeff _ _).smulRight u, ?_, fun y => ?_⟩
  · rintro _ ⟨q, rfl⟩
    obtain ⟨s, hs⟩ := hW q
    rw [LinearMap.comp_apply, hs, LinearMap.smulRight_apply, map_smul, map_smul, map_smul, hu,
      constCoeff_constantColumn, smul_eq_mul, mul_one]
  · rw [LinearMap.smulRight_apply, norm_smul]
    calc ‖constCoeff _ _ y‖ * ‖u‖ ≤ ‖jointCoeff A.jets.pointVariables.α i.val y‖ * 1 :=
          mul_le_mul (norm_constCoeff_le y) hu1 (norm_nonneg _) (norm_nonneg _)
      _ ≤ B * ‖jointCoeff A.jets.pointVariables.α i.val y‖ := by
          rw [mul_one]
          exact le_mul_of_one_le_left (norm_nonneg _) hB

/-- The restriction `P_c` (`.constant`, nothing else kept): its rescaled effect is the constant
column times `P(0)`, and the right inverse reads the constant coefficient. -/
theorem exists_inverse_constant (A : HodgeData S H) (i : Fin R) {B : ℝ} (hB : 1 ≤ B) :
    ∃ G : Ambient.Joint A.jets.pointVariables.α i.val →ₗ[ℂ] (Param S h d R → ℂ),
      (∀ y ∈ LinearMap.range (weff₀ A i ∘ₗ keep .constant false false false),
        weff₀ A i (keep .constant false false false (G y)) = y) ∧
      ∀ y, ‖G y‖ ≤ B * ‖jointCoeff A.jets.pointVariables.α i.val y‖ := by
  classical
  refine exists_inverse_of_constantColumn A i (fun q => ⟨Param.P q (DigitBlocks.origin h d), ?_⟩)
    (Pi.single (.inl (DigitBlocks.origin h d)) 1) ?_ (by rw [Pi.norm_single, norm_one]) hB
  · simp [weff₀_keep_eq, keepP, keepE, flag]
  · simp [weff₀_keep_eq, keepP, keepE, flag, Param.P]

/-- The restriction `C` (`.scalar`, only the extra constant kept): its rescaled effect is the
constant column times `c`, and the right inverse reads the constant coefficient. -/
theorem exists_inverse_c (A : HodgeData S H) (i : Fin R) {B : ℝ} (hB : 1 ≤ B) :
    ∃ G : Ambient.Joint A.jets.pointVariables.α i.val →ₗ[ℂ] (Param S h d R → ℂ),
      (∀ y ∈ LinearMap.range (weff₀ A i ∘ₗ keep .scalar false true false),
        weff₀ A i (keep .scalar false true false (G y)) = y) ∧
      ∀ y, ‖G y‖ ≤ B * ‖jointCoeff A.jets.pointVariables.α i.val y‖ := by
  classical
  refine exists_inverse_of_constantColumn A i (fun q => ⟨Param.c q, ?_⟩)
    (Pi.single (.inr (.inr (.inr (.inl ())))) 1) ?_ (by rw [Pi.norm_single, norm_one]) hB
  · simp [weff₀_keep_eq, keepP, keepE, flag]
  · simp [weff₀_keep_eq, keepP, keepE, flag, Param.c]

end Outputs

end
end SectionConjecture.LogBound.JointPlan.Centres
