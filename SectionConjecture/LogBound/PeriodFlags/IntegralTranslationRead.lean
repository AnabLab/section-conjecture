import SectionConjecture.LogBound.PeriodFlags.IntegralTranslation
import SectionConjecture.LogBound.JointPlan.Centres.Effects
import SectionConjecture.LogBound.PathCoordinates.Twist

/-!
# Reading the integral translation on geometric and nominated coordinates

Use the same integer vector to rebase the complex polynomial and to
remove the finite displacement. The change of cycle basis and the
Tate factor can be arbitrary.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PeriodFlags

open MvPolynomial Matrix ShortTranslations
open JointPlan.Centres (polynomial)

variable {h b : ℕ}

theorem polynomial_translateGL (d : ℕ) (z : Fin h → ℤ) (x : Request h d → ℂ) :
    polynomial ((translateGL d z).val.map (Int.cast : ℤ → ℂ) *ᵥ x) =
      aeval (fun j => X j + C (z j : ℂ)) (polynomial x) := by
  simpa only [polynomial, ordinary_apply, smul_monomial, smul_eq_mul, mul_one] using
    ordinary_translateGL d z x

/-- Absorb the finite translation into the geometric columns before
performing the remaining change of basis and Tate scaling. -/
theorem frame_translateGL (d : ℕ) (z : Fin h → ℤ) (F : Frame h b)
    (hc : F.c = Marking.reduce (2 ^ b) z) (x : Request h d → ZMod (2 ^ b)) :
    ({F with c := 0} : Frame h b).act d
        (fromMonomial (ZMod (2 ^ b)) h d
          ((translateGL d z).val.map (Int.cast : ℤ → ZMod (2 ^ b)) *ᵥ x)) =
      F.act d (fromMonomial (ZMod (2 ^ b)) h d x) := by
  have eq : (fun j => aeval (affine F.U.val 0)
      (X j + C (z j : ZMod (2 ^ b)))) = affine F.U.val F.c := by
    rw [hc]
    funext j
    simp [aeval_C, algebraMap_eq, affine, Marking.reduce]
  apply PathCoordinates.write_injective
  rw [Frame.identity, Frame.identity, write_fromMonomial, write_fromMonomial,
    ← ordinary_apply, ← ordinary_apply, ordinary_translateGL, comp_aeval_apply]
  change F.χ.val ^ F.weight • aeval (fun j => aeval (affine F.U.val 0)
    (X j + C (z j : ZMod (2 ^ b)))) (ordinary (ZMod (2 ^ b)) h d x :
      MvPolynomial (Fin h) (ZMod (2 ^ b))) = _
  rw [eq]

end SectionConjecture.LogBound.PeriodFlags
