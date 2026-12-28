import SectionConjecture.LogBound.PeriodFlags.HolomorphicDrape
import SectionConjecture.LogBound.PeriodFlags.IntegralTranslationRead

/-!
# Comparing two polynomial powers by a period translation

The two panels can come from different calibrations. The comparison
uses only the period matrices and the common first Hodge indices at
the point, with no equality of points on the original Hall required.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PeriodFlags

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink.FlagGeneration
open Matrix MvPolynomial ProductRelations JointPlan.Centres
open FlagInterpolation (std)

variable {H : Hall} {h d : ℕ} {A A' : Panel 2 H (Unit ⊕ Fin h)}
    {U U' : Panel 2 H (Request h d)}

private theorem left_translation (M : Matrix (Unit ⊕ Fin h) (Unit ⊕ Fin h) ℂ)
    (z : Fin h → ℤ) (i : Unit ⊕ Fin h) :
    expandColumns (Matrix.fromBlocks 1
      (Matrix.of fun (_ : Unit) j => -(z j : ℂ)) 0 1 * M) (letter ℂ h) i =
    aeval (fun j => X j + C (z j : ℂ)) (expandColumns M (letter ℂ h) i) := by
  let T : Matrix (Unit ⊕ Fin h) (Unit ⊕ Fin h) ℂ :=
    Matrix.fromBlocks 1 (Matrix.of fun _ j => -(z j : ℂ)) 0 1
  let ρ : Fin h → MvPolynomial (Fin h) ℂ := fun j => X j + C (z j : ℂ)
  have act : expandColumns T (letter ℂ h) = fun j => aeval ρ (letter ℂ h j) := by
    funext j
    rcases j with ⟨⟩ | j
    · simp [T, expandColumns, Fintype.sum_sum_type, letter]
    · simp [T, ρ, expandColumns, Fintype.sum_sum_type, letter, Matrix.one_apply, apply_ite,
        ite_mul, add_comm]
  have mul : expandColumns (T * M) (letter ℂ h) i =
      expandColumns M (expandColumns T (letter ℂ h)) i := by
    simp only [expandColumns, Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [mul_comm (C (T b a)), mul_assoc]
  change expandColumns (T * M) (letter ℂ h) i = aeval ρ (expandColumns M (letter ℂ h) i)
  rw [mul, act]
  simp only [expandColumns, map_sum, map_mul, aeval_C, algebraMap_eq]

set_option maxHeartbeats 400000 in
/-- The minus sign on the first row induces positive translation of the
polynomial. Both sides use the prescribed signed multiplication matrices. -/
theorem PolynomialPower.reframed_period (pow : PolynomialPower A d U)
    (pow' : PolynomialPower A' d U') (s t : H.Mark) (z : Fin h → ℤ)
    (fixed : ∀ j, (A.P s).val j (.inl ()) = if j = .inl () then 1 else 0)
    (row : (A'.P t).val = Matrix.fromBlocks 1
      (Matrix.of fun (_ : Unit) j => -(z j : ℂ)) 0 1 * (A.P s).val) :
    U'.P t = GeneralLinearGroup.map (Int.castRingHom ℂ) (translateGL d z) * U.P s := by
  let M := (A.P s).val
  let φ := ShortTranslations.affine (M.submatrix Sum.inr Sum.inr)ᵀ (fun j => -M (.inl ()) (.inr j))
  let ρ : Fin h → MvPolynomial (Fin h) ℂ := fun j => X j + C (z j : ℂ)
  have letters : ∀ i, expandColumns M (letter ℂ h) i = aeval φ (letter ℂ h i) :=
    expand_letter M fixed
  have next (i) : expandColumns (A'.P t).val (letter ℂ h) i =
      aeval (fun j => aeval ρ (φ j)) (letter ℂ h i) := by
    rw [row, left_translation]
    change aeval ρ (expandColumns M (letter ℂ h) i) = _
    rw [letters, comp_aeval_apply]
  apply Units.ext
  refine Matrix.ext_iff_mulVec.mpr fun x => ?_
  rw [Units.val_mul, ← Matrix.mulVec_mulVec]
  change (U'.P t).val *ᵥ x =
    (translateGL d z).val.map (Int.cast : ℤ → ℂ) *ᵥ ((U.P s).val *ᵥ x)
  funext ν
  rw [← coeff_polynomial ((U'.P t).val *ᵥ x) ν,
    ← coeff_polynomial ((translateGL d z).val.map (Int.cast : ℤ → ℂ) *ᵥ
      ((U.P s).val *ᵥ x)) ν, polynomial_translateGL, pow.period_polynomial s φ letters,
    comp_aeval_apply, pow'.period_polynomial t _ next]

set_option maxHeartbeats 400000 in
/-- The same integer substitution identifies the Hodge filtration and
the periods. This is precisely the pointwise input for jet_reframe. -/
theorem PolynomialPower.reframed (pow : PolynomialPower A d U)
    (pow' : PolynomialPower A' d U') (s t : H.Mark) (z : Fin h → ℤ)
    (fixed : ∀ j, (A.P s).val j (.inl ()) = if j = .inl () then 1 else 0)
    (row : (A'.P t).val = Matrix.fromBlocks 1
      (Matrix.of fun (_ : Unit) j => -(z j : ℂ)) 0 1 * (A.P s).val)
    (base : ∀ k, A.drape s k = std (holomorphicGrade h) k)
    (base' : ∀ k, A'.drape t k = std (holomorphicGrade h) k) :
    let B := GeneralLinearGroup.map (Int.castRingHom ℂ) (translateGL d z)
    U'.P t = B * U.P s ∧ ∀ k (x : Request h d → ℂ),
      B.val *ᵥ x ∈ (U'.fiber t).F k ↔ x ∈ (U.fiber s).F k := by
  intro B
  have period : U'.P t = B * U.P s := pow.reframed_period pow' s t z fixed row
  refine ⟨period, ?_⟩
  intro k x
  have eq := (pow'.holomorphic_drape t base' k).trans (pow.holomorphic_drape s base k).symm
  rw [Panel.drape, Panel.drape, period, _root_.mul_inv_rev, glSub_mul] at eq
  have step := (glSub (U.P s)⁻¹).injective eq
  rw [glSub_inv, OrderIso.symm_apply_eq] at step
  rw [step, gl_mem_glSub]

end SectionConjecture.LogBound.PeriodFlags
