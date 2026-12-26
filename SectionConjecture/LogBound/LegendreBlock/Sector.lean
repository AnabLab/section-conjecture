import SectionConjecture.LogBound.LegendreBlock.Logarithmic
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreLogSolution
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Setting

/-!
# Integral Legendre monodromy at a chosen sector

The argument for OAI's IsLegendre.hasTransvection applies to every
lift of the cusp coordinate on the upper tail. Keep the supplied lift,
the direction z to z + 1 and the integral change of frame.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LegendreBlock

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix Filter

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]

theorem disk_eq : Puiseux.q = Coefficients.q := by
  rw [Puiseux.q_eq]
  funext z
  simp only [Coefficients.q, IteratedPeriods.BoundaryDisk.diskParameter,
    IteratedPeriods.Monodromy.qCover, Nat.cast_one]

/-- Conjugation to the logarithmic basis detects the transvection
over the integral lattice itself. -/
private theorem square {T : GL Ix ℤ} {A N : Sq} (u : IsUnit A)
    (n : N ≠ 0) (s : N * N = 0)
    (h : A * T.val.map (algebraMap ℤ ℂ) = (1 + N) * A) :
    T.val - 1 ≠ 0 ∧ (T.val - 1)^2 = 0 := by
  let f : Square ℤ →+* Sq := (algebraMap ℤ ℂ).mapMatrix
  have inj : Function.Injective f := Matrix.map_injective (algebraMap ℤ ℂ).injective_int
  have d : A * f (T.val - 1) = N * A := by
    rw [map_sub, map_one, mul_sub, mul_one]
    change A * T.val.map (algebraMap ℤ ℂ) - A = _
    rw [h, add_mul, one_mul, add_sub_cancel_left]
  constructor
  · intro e
    rw [e, map_zero, mul_zero] at d
    exact n (u.mul_left_inj.mp (by rw [← d, zero_mul]))
  · apply inj
    apply u.mul_right_inj.mp
    rw [map_pow, sq, ← mul_assoc, d, mul_assoc, d, ← mul_assoc, s, zero_mul, map_zero, mul_zero]

/-- The positive change of logarithm is one fixed nontrivial
integral transvection on the supplied cusp sector. -/
theorem Model.turn (m : Model E) (a : ℂ → (line E).H.Mark)
    (cont : ∀ᶠ z in high, ContinuousAt a z)
    (at_zero : ∀ᶠ z in high, coord (a z) = Puiseux.q z) :
    ∃ T : GL Ix ℤ, T.val - 1 ≠ 0 ∧ (T.val - 1)^2 = 0 ∧
      ∀ᶠ z in high, ∃ e, m.X.shift (a z) (a (z+1)) e =
        GeneralLinearGroup.map (algebraMap ℤ ℚ) T := by
  rw [disk_eq] at at_zero
  obtain ⟨N,C,G,ns,nz,_,f⟩ := (m.leg.equation cont).log analyticAt_id at_zero
  let A := (C⁻¹).val
  have v : ∀ᶠ z in high, A * (m.X.P (a z)).val = (1 + z • N) * G (q z) := by
    simp only [Function.comp_apply] at f
    filter_upwards [f] with z fz
    rw [fz, ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul]
  have conj : ∀ᶠ z in high, ∃ e, A * (m.X.shift (a z) (a (z+1)) e).val.map
      (algebraMap ℚ ℂ) = (1 + N) * A := by
    filter_upwards [v, high_step.eventually v, at_zero, high_step.eventually at_zero]
      with z v₀ v₁ h₀ h₁
    have e := loc_of_eq (h₀.trans ((q_step z).symm.trans h₁.symm))
    refine ⟨e, ?_⟩
    apply (m.X.P (a z)).mul_left_inj.mp
    have p := congrArg Units.val (m.X.P_eq _ _ e)
    change _ = ((m.X.shift _ _ e).val.map (algebraMap ℚ ℂ)) * _ at p
    rw [mul_assoc, ← p, v₁, show q (z+1) = q z from q_step z, mul_assoc, v₀, ← mul_assoc (1 + N)]
    congr 1
    rw [add_smul, one_smul, add_mul, one_mul, mul_add, mul_one, Matrix.mul_smul,
      ns, smul_zero, add_zero, add_assoc]
  obtain ⟨z,e,he⟩ := conj.exists
  obtain ⟨T,ht⟩ := m.leg.betti _ _ e
  have mat : T.val.map (algebraMap ℤ ℂ) =
      (m.X.shift _ _ e).val.map (algebraMap ℚ ℂ) := by
    rw [← ht]
    ext i j
    change algebraMap ℤ ℂ _ = algebraMap ℚ ℂ (algebraMap ℤ ℚ _)
    simp
  have t := square (T := T) (C⁻¹).isUnit (nz.mpr (by simp [den])) ns (by rw [mat]; exact he)
  refine ⟨T,t.1,t.2,?_⟩
  filter_upwards [conj] with w hw
  obtain ⟨d, hd⟩ := hw
  refine ⟨d, ?_⟩
  rw [ht]
  exact Units.ext (Matrix.map_injective (algebraMap ℚ ℂ).injective
    ((C⁻¹).mul_right_inj.mp (hd.trans he.symm)))

/-- No change of lattice is needed in passing to the dyadic frame. -/
theorem dyadic (T : GL Ix ℤ) (n : T.val - 1 ≠ 0) (s : (T.val - 1)^2 = 0) :
    let U := GeneralLinearGroup.map (algebraMap ℤ ℤ_[2]) T
    U.val - 1 ≠ 0 ∧ (U.val - 1)^2 = 0 ∧
      GeneralLinearGroup.map (algebraMap ℤ_[2] ℚ_[2]) U =
        GeneralLinearGroup.map (algebraMap ℚ ℚ_[2])
          (GeneralLinearGroup.map (algebraMap ℤ ℚ) T) := by
  intro U
  let f : Square ℤ →+* Square ℤ_[2] := (algebraMap ℤ ℤ_[2]).mapMatrix
  have inj : Function.Injective f := Matrix.map_injective (algebraMap ℤ ℤ_[2]).injective_int
  have eq : U.val - 1 = f (T.val - 1) := by rw [map_sub, map_one]; rfl
  rw [eq, ← map_pow, s, map_zero]
  refine ⟨fun h => n (inj (h.trans (map_zero f).symm)), rfl, ?_⟩
  apply Units.ext
  ext i j
  change algebraMap ℤ_[2] ℚ_[2] (algebraMap ℤ ℤ_[2] _) =
    algebraMap ℚ ℚ_[2] (algebraMap ℤ ℚ _)
  simp

end
end SectionConjecture.LogBound.LegendreBlock
