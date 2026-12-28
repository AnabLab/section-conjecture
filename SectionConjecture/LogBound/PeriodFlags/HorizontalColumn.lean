import SectionConjecture.LogBound.PeriodFlags.ConnectionBlocks
import SectionConjecture.LogBound.PeriodFlags.RelativeDerivatives
import SectionConjecture.LogBound.PeriodFlags.TorusLogDerivative

/-!
# Horizontality of the ordinary relative column

Lift the two coefficient identities to the common differential algebra.
For the torus coordinate the logarithm series itself supplies the
velocity. On the abelian side use the differential of the given logarithm.
The chosen additive constants are unrestricted by this calculation.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PeriodFlags

open MvPowerSeries Matrix JointPlan.Centres

variable {K B : Type} [Field K] [CharZero K] [CommRing B] [Algebra ℚ B]
    {h d R : ℕ} (S : FlagData K h) (σ : K →+* B)
    (ι : MvPowerSeries (Fin h) ℂ →+* B) (y : Fin h → ℂˣ)
    (hy : ∀ l, σ (S.y l) = ι (C (y l).val + X l))

include hy

omit [Algebra ℚ B] in
/-- Multiply first by the nonzero coordinate in the function field.
In particular the identity holds off the diagonal as well. -/
theorem torus_velocity (τ : ℂˣ) (L : Fin h → ℂ) (j l : Fin h) :
    ι (jetPartial j (rawTorusLog τ (y l) (L l) l)) = σ (S.δ j (S.y l) / S.y l) := by
  apply ((isUnit_iff_ne_zero.mpr (S.y_ne l)).map σ).mul_left_inj.mp
  rw [← map_mul, div_mul_cancel₀ _ (S.y_ne l), S.δ_y, hy, ← map_mul,
    jetPartial_rawTorusLog]
  split <;> simp

set_option maxHeartbeats 400000 in
/-- Both parts of the lifted relative column satisfy the given
connection with respect to every coordinate derivation. -/
theorem relativeColumn_horizontal
    (Δ : Fin h → Derivation ℚ B B) (compat : ∀ j x, Δ j (ι x) = ι (jetPartial j x))
    (Z : Fin h → MvPowerSeries (Fin h) ℂ)
    (hZ : ∀ j l, ι (jetPartial j (Z l)) = σ (S.dlog (S.δ j) l))
    (M : Matrix (Fin h) (Fin h) ℂ) (τ : ℂˣ) (L : Fin h → ℂ)
    (P : Request h d → ℂ) (D : JointPlan.Centres.Coeff h d R → ℂ) :
    let U := fun l => rawTorusLog τ (y l) (L l) l
    let f := relativeColumn M τ Z U P D
    ∀ j, Δ j ∘ (ι ∘ f) + (conn S d R (S.δ j)).map σ *ᵥ (ι ∘ f) = 0 := by
  intro U f j
  exact horizontal_blocks S σ ι (jetPartial j) (Δ j) j (compat j)
    (jetPartial j ∘ Z) (jetPartial j ∘ U) (hZ j) (torus_velocity S σ ι y hy τ L j)
    f (relativeColumn_lie_deriv M τ Z U P D j) (relativeColumn_torus_deriv M τ Z U P D j)

end SectionConjecture.LogBound.PeriodFlags
