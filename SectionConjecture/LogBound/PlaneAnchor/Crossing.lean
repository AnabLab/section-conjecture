import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integrating a logarithmic node crossing

The logarithmic interpolation stays in the original coordinate box and integrates a relative
form as its logarithmic term plus a difference of primitive values. This is the scalar crossing
calculation in C2 step 4(ii) of the plan on issue #2721, requested in issue #3098 (C2.6).
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open MeasureTheory

/-- Logarithmic interpolation. On the unit interval both coordinates
stay inside the original box when the real part of L is nonpositive. -/
def traverse (a b L : ℂ) (t : ℝ) : ℂ × ℂ :=
  (a * Complex.exp (t * L), b * Complex.exp ((1 - (t : ℂ)) * L))

/-- The interpolation preserves the coordinate product and does not increase either norm. -/
theorem traverse_bounds (a b L : ℂ) (h : L.re ≤ 0)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    let z := traverse a b L t
    z.1 * z.2 = a * b * Complex.exp L ∧ ‖z.1‖ ≤ ‖a‖ ∧ ‖z.2‖ ≤ ‖b‖ := by
  dsimp [traverse]
  constructor
  · calc
      a * Complex.exp (↑t * L) * (b * Complex.exp ((1 - ↑t) * L)) =
          a * b * (Complex.exp (↑t * L) * Complex.exp ((1 - ↑t) * L)) := by ring
      _ = a * b * Complex.exp L := by rw [← Complex.exp_add]; congr 2; ring
  constructor
  · rw [norm_mul, Complex.norm_exp]
    calc
      ‖a‖ * Real.exp ((↑t * L).re) ≤ ‖a‖ * 1 :=
        mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by
          simpa using mul_nonpos_of_nonneg_of_nonpos ht.1 h)) (norm_nonneg _)
      _ = ‖a‖ := mul_one _
  · rw [norm_mul, Complex.norm_exp]
    calc
      ‖b‖ * Real.exp (((1 - ↑t) * L).re) ≤ ‖b‖ * 1 :=
        mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by
          simpa using mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) h)) (norm_nonneg _)
      _ = ‖b‖ := mul_one _

/-- Integrate the decomposition of a relative form on a crossing,
also valid for a turn (exp L = 1). -/
theorem crossing {ι : Type} [Fintype ι] (p : ι → ℂ) (a b L A : ℂ)
    (f Q : (ι → ℂ) × ℂ × ℂ → ℂ)
    (hf : ContinuousOn (fun t => f (p, traverse a b L t)) (Set.Icc 0 1))
    (hq : ∀ t ∈ Set.Icc (0:ℝ) 1, DifferentiableAt ℂ Q (p, traverse a b L t))
    (split : ∀ t ∈ Set.Icc (0:ℝ) 1, let z := traverse a b L t
      f (p, z) = A + fderiv ℂ Q (p, z) (0, z.1, -z.2)) :
    (∫ t in (0:ℝ)..1, L * f (p, traverse a b L t)) =
      L * A + Q (p, a * Complex.exp L, b) - Q (p, a, b * Complex.exp L) := by
  have hderiv (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt (fun s : ℝ ↦ (s : ℂ) * (L * A) + Q (p, traverse a b L s))
        (L * f (p, traverse a b L t)) t := by
    have hu : HasDerivAt (fun s : ℂ ↦ a * Complex.exp (s * L))
        (L * (traverse a b L t).1) (t : ℂ) := by
      convert (((hasDerivAt_id (t : ℂ)).mul_const L).cexp.const_mul a) using 1 <;>
        dsimp [traverse]
      ring
    have hv : HasDerivAt (fun s : ℂ ↦ b * Complex.exp ((1 - s) * L))
        (L * -(traverse a b L t).2) (t : ℂ) := by
      convert ((((hasDerivAt_const (t : ℂ) (1 : ℂ)).sub
        (hasDerivAt_id (t : ℂ))).mul_const L).cexp.const_mul b) using 1 <;>
        dsimp [traverse]
      ring
    have hpath : HasDerivAt
        (fun s : ℂ ↦ (p, a * Complex.exp (s * L), b * Complex.exp ((1 - s) * L)))
        (L • (0, (traverse a b L t).1, -(traverse a b L t).2)) (t : ℂ) := by
      simpa only [Prod.smul_mk, smul_zero, smul_eq_mul] using
        (hasDerivAt_const (t : ℂ) p).prodMk (hu.prodMk hv)
    have hQ := ((hq t ht).hasFDerivAt.comp_hasDerivAt (t : ℂ) hpath).comp_ofReal
    have hlin :
        fderiv ℂ Q (p, traverse a b L t)
            (L • (0, (traverse a b L t).1, -(traverse a b L t).2)) =
          L * (f (p, traverse a b L t) - A) := by
      rw [map_smul, split t ht]
      simp only [smul_eq_mul, add_sub_cancel_left]
    rw [hlin] at hQ
    convert (((hasDerivAt_id t).ofReal_comp.mul_const (L * A)).add hQ) using 1
    · rfl
    · simp only [Complex.ofReal_one, one_mul]
      ring
  have hint : IntervalIntegrable (fun t ↦ L * f (p, traverse a b L t)) volume 0 1 :=
    (continuousOn_const.mul hf).intervalIntegrable_of_Icc (by norm_num)
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hderiv t (by simpa using ht)) hint
  simpa [traverse] using heq

end SectionConjecture.LogBound.PlaneAnchor.Node
