import SectionConjecture.LogBound.MarkedCharts.LevelTorsors

/-!
# Level loss for a change of lattice in a geometric transport

For #2721 and #3672 doubt 5. The integral comparisons at the two
ends need not be equal. Only the denominator at the target enters.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.LevelTorsors

open Matrix

/-- Compare two geometric transports in the same endpoint frames. If their
original reductions agree with the prescribed extra depth, so do the
transported reductions on the adjusted lattice at the requested depth. -/
theorem change_level {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (b : ℕ) (d : ℤ_[2]) (hd : d ≠ 0)
    (P₀ P₁ : Matrix I J ℤ_[2]) (Q₁ : Matrix J I ℤ_[2])
    (clear : Q₁ * P₁ = d • (1 : Matrix J J ℤ_[2]))
    (A B : GL I ℤ_[2]) (A' B' : GL J ℤ_[2])
    (ha : A.val * P₀ = P₁ * A'.val) (hb : B.val * P₀ = P₁ * B'.val)
    (eq : GeneralLinearGroup.map (PadicInt.toZModPow (b + d.valuation)) A =
      GeneralLinearGroup.map (PadicInt.toZModPow (b + d.valuation)) B) :
    GeneralLinearGroup.map (PadicInt.toZModPow b) A' =
      GeneralLinearGroup.map (PadicInt.toZModPow b) B' := by
  -- Agreement modulo `2 ^ n` is divisibility of the difference by `2 ^ n`.
  have hdvd (n : ℕ) (x y : ℤ_[2]) :
      PadicInt.toZModPow n x = PadicInt.toZModPow n y ↔ ((2 : ℕ) : ℤ_[2]) ^ n ∣ x - y := by
    rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
      Ideal.mem_span_singleton]
  have hq : ((2 : ℕ) : ℤ_[2]) ≠ 0 := Nat.cast_ne_zero.mpr two_ne_zero
  -- Multiply both intertwining identities by `Q₁` and clear the denominator.
  have hkey : Q₁ * (A.val - B.val) * P₀ = d • (A'.val - B'.val) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, ha, hb,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, clear, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.one_mul, Matrix.one_mul, smul_sub]
  have hR (j k : J) :
      ((2 : ℕ) : ℤ_[2]) ^ (b + d.valuation) ∣ (Q₁ * (A.val - B.val) * P₀) j k := by
    simp only [Matrix.mul_apply, Matrix.sub_apply]
    exact Finset.dvd_sum fun i' _ => Dvd.dvd.mul_right (Finset.dvd_sum fun i _ =>
      Dvd.dvd.mul_left ((hdvd _ (A.val i i') (B.val i i')).mp
        (congrArg (fun g : GL I (ZMod (2 ^ (b + d.valuation))) => g.val i i') eq)) _) _
  ext j k
  change PadicInt.toZModPow b (A'.val j k) = PadicInt.toZModPow b (B'.val j k)
  rw [hdvd]
  have hx := hR j k
  rw [hkey, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul] at hx
  -- Write `d` as a unit times `2 ^ d.valuation` and cancel the power of two.
  have hdx : d * (A'.val j k - B'.val j k) = ((2 : ℕ) : ℤ_[2]) ^ d.valuation *
      (↑(PadicInt.unitCoeff hd) * (A'.val j k - B'.val j k)) := by
    calc d * (A'.val j k - B'.val j k)
        = ↑(PadicInt.unitCoeff hd) * ((2 : ℕ) : ℤ_[2]) ^ d.valuation *
            (A'.val j k - B'.val j k) := by
          rw [← PadicInt.unitCoeff_spec hd]
      _ = _ := by ring
  rw [hdx, pow_add, mul_comm (((2 : ℕ) : ℤ_[2]) ^ b),
    mul_dvd_mul_iff_left (pow_ne_zero _ hq), Units.dvd_mul_left] at hx
  exact hx

end SectionConjecture.LogBound.MarkedCharts.LevelTorsors
