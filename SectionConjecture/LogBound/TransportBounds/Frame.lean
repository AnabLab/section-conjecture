import SectionConjecture.LogBound.TransportBounds.Factors
import SectionConjecture.LogBound.TransportBounds.Fourier

/-!
# Bounds on the direct and inverse frames

Section 23. The logarithm factor contributes a single
offset. The bound is uniform over all permutation actions.
-/

namespace SectionConjecture.LogBound.TransportBounds

noncomputable section
open OAI.NumberTheory.Transcendence PadicSchanuel
open Polylogarithm FourierFrames PolyAction HeightBounds.RadicalBounds
open PowerSeries IntegralGerms


open Matrix
open OAI.Analysis.Fourier
open LocalWeights LocalWeights.UltrametricAbsoluteValue
open scoped Classical
variable [UltrametricAbsoluteValue ℂ]
    {L : Type} [Fintype L] [DecidableEq L]
    {N : ℕ} [NeZero N] {s : Shape} {c : s.Code} {i : s.Q}
    {ζ : ℂ} {a : EndpointRoots s c i N} {B : ℝ}
    (hN : ν (N : ℂ) = 1) (hζ : IsPrimitiveRoot ζ N) (ha : a.Settled ν ζ)
    (hB : 1 ≤ B) (hr : ν (a.r i ^ N) ≤ B) (hi : ν ((a.r i ^ N)⁻¹) ≤ B)
    (p : GL s.Wire (ZMod N) →* Equiv.Perm L)

include hN hζ ha hB hr hi

/-- The direct frame at a marked endpoint. -/
theorem direct : Rate B 1
    (frameMatrix p ζ ((a.expand ζ).v i).val (fun j => ((a.expand ζ).w j).val)) := by
  have h := zero_le_one.trans hB
  apply Rate.mul (r := 0) (t := 1) _ _ h
  · intro k
    apply fourier hN hζ _ _ _ (pow_nonneg h _)
    intro j
    simpa only [Nat.add_zero, zpow_natCast, Units.val_pow_eq_pow_val] using
      letters ultrametric hN ha hi hζ (fun e => ((j e).val : ℤ)) k
  · intro k
    apply fourier hN hζ _ _ _ (pow_nonneg h _)
    intro j
    simpa only [Fintype.prod_unique, zpow_natCast, Units.val_pow_eq_pow_val] using
      line ultrametric hN ha hB hr hi (j ()) (e := ((j ()).val : ℤ)) (.inl rfl) k

/-- Inversion exchanges the factors and reverses their
exponents. It has the very same bound. -/
theorem reverse : Rate B 1
    (frameMatrixInv p ζ ((a.expand ζ).v i).val (fun j => ((a.expand ζ).w j).val)) := by
  have h := zero_le_one.trans hB
  have hu (u : ℂ⟦X⟧ˣ) : u.val⁻¹ = (u⁻¹).val :=
    left_inv_eq_right_inv
      (PowerSeries.inv_mul_cancel _ (u.isUnit.map constantCoeff).ne_zero) u.val_inv
  apply Rate.mul (r := 1) (t := 0) _ _ h
  · intro k
    apply fourier hN hζ _ _ _ (pow_nonneg h _)
    intro j
    simpa only [Fintype.prod_unique, hu, _root_.zpow_neg, zpow_natCast, ← inv_pow,
      Units.val_pow_eq_pow_val] using
      line ultrametric hN ha hB hr hi (j ()) (e := -((j ()).val : ℤ)) (.inr rfl) k
  · intro k
    apply fourier hN hζ _ _ _ (pow_nonneg h _)
    intro j
    simpa only [Nat.add_zero, Pi.inv_def, hu, _root_.zpow_neg, zpow_natCast, ← inv_pow,
      Units.val_pow_eq_pow_val] using
      letters ultrametric hN ha hi hζ (fun e => -((j e).val : ℤ)) k

end
end SectionConjecture.LogBound.TransportBounds
