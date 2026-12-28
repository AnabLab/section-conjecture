import SectionConjecture.LogBound.Coding.PhysicalPolylogTail
import SectionConjecture.LogBound.Coding.OutputTape
import SectionConjecture.LogBound.JointPlan.Centres.LogChange

/-!
# Truncated physical lifts in the ordinary jet algebra

Only the physical letters acquire independent displacements. We first
project the finite logarithmic series, then pass back to ordinary jets.
The factor τ⁻ʳ must be retained in addition to the factorial in the read.

This specializes the calculation in openai/math at
`25d68c071b4859f800ddbe07a3d51f37830104d2`, in
`OAI/NumberTheory/Transcendence/PadicSchanuel/Encoding/PolylogTruncation.lean`.
The physical slots have a different index type from `ThetaLimit`, and the
projection is to the quotient by the displacement ideal raised to order r.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.Coding.OutputJets

open OAI.NumberTheory.Transcendence MvPolynomial PolyAction
open PadicSchanuel Encoding Polylogarithm Groups
open Equations.Jet JointPlan.Centres

local notation "τ" => tatePeriod

variable {Q : Type} (r : ℕ)

/-- Exponential coordinates in the truncated jet algebra. -/
def physicalWave (q : Q → ℂ) (i : Q) : Ambient.Space ℂ Q r :=
  q i • IsNilpotent.exp (τ • Ambient.delta ℂ Q r i)

private theorem dot_nil (m : Q →₀ ℕ) :
    dot m (Ambient.delta ℂ Q r) ^ r = 0 := by
  have hm : dot m (Ambient.delta ℂ Q r) ∈ Ambient.origin ℂ Q r := by
    rw [dot_sum_support]
    exact (Ambient.origin ℂ Q r).sum_mem fun i _ =>
      Ideal.mul_mem_left _ _ (Ambient.member ℂ Q r i)
  have h := Ideal.pow_mem_pow hm r
  rwa [Ambient.nilpotent, Ideal.mem_bot] at h

private theorem mono_physicalWave (q : Q → ℂ) (m : Q →₀ ℕ) :
    monoEval m (physicalWave r q) =
      monoEval m q • IsNilpotent.exp (τ • dot m (Ambient.delta ℂ Q r)) := by
  induction m using Finsupp.induction_single_one with
  | zero => rw [monoEval_zero, monoEval_zero, one_smul, zero_dot, smul_zero, IsNilpotent.exp_zero]
  | step m i ih =>
    rw [monoEval_add, ih, monoEval_single, pow_one, physicalWave, smul_mul_smul_comm,
      monoEval_add, monoEval_single, pow_one, add_dot, single_dot, Nat.cast_one, one_mul,
      smul_add, IsNilpotent.exp_add_of_commute (Commute.all _ _)]
    · exact ⟨r, by rw [smul_pow, dot_nil, smul_zero]⟩
    · exact ⟨r, by rw [smul_pow, JetUnit.nil, smul_zero]⟩

private theorem mono_power {A : Type} [CommMonoid A] (x : Q → A) (m : Q →₀ ℕ) (d : ℕ) :
    monoEval (d • m) x = monoEval m x ^ d := by
  induction d with
  | zero => rw [zero_smul, monoEval_zero, pow_zero]
  | succ d ih => rw [succ_nsmul, monoEval_add, ih, pow_succ]

private theorem mono_physicalWave_pow (q : Q → ℂ) (m : Q →₀ ℕ) (d : ℕ) :
    monoEval m (physicalWave r q) ^ d =
      monoEval m q ^ d • IsNilpotent.exp ((τ * d) • dot m (Ambient.delta ℂ Q r)) := by
  rw [← mono_power, mono_physicalWave, mono_power]
  rw [mul_smul, Nat.cast_smul_eq_nsmul]
  simp only [dot, map_nsmul]

private theorem physical_rat_smul (c : ℚ) (z : Ambient.Space ℂ Q r) :
    c • z = (c : ℂ) • z := (Rat.cast_smul_eq_qsmul ℂ c z).symm

private theorem physical_tone {d : ℕ} (hd : 0 < d) (m : Q →₀ ℕ) (q : Q → ℂ) :
    prefactor r • (((d : ℚ) ^ r)⁻¹ • monoEval m (physicalWave r q) ^ d) =
      ∑ j ∈ Finset.range r, tone r j d (monoEval m q) • dot m (Ambient.delta ℂ Q r) ^ j := by
  have ez : ((τ * d) • dot m (Ambient.delta ℂ Q r)) ^ r = 0 := by
    rw [smul_pow, dot_nil, smul_zero]
  rw [mono_physicalWave_pow, IsNilpotent.exp_eq_sum ez]
  rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [tone_mul (Finset.mem_range.mp hj) hd, physical_rat_smul,
    Rat.cast_inv, Rat.cast_pow, Rat.cast_natCast, smul_pow, mul_pow, mul_smul]

private theorem project_series (u : Q) (K : ℕ) (m : Q →₀ ℕ) (q : Q → ℂ) :
    Ambient.proj ℂ Q r (physicalSeries u r K m q) =
      prefactor r • ∑ d ∈ Finset.Icc 1 (K / m u),
        ((d : ℚ) ^ r)⁻¹ • monoEval m (physicalWave r q) ^ d := by
  have hc (z : ℂ) : Ambient.proj ℂ Q r (C z) = algebraMap ℂ (Ambient.Space ℂ Q r) z := rfl
  simp only [physicalSeries, map_sum, map_mul, hc, map_pow, map_dot,
    ← Algebra.smul_def, factorCut_eq, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  exact (physical_tone r (Finset.mem_Icc.mp hd).1 m q).symm

variable {V : FI}

/-- Read the finite response after projection to the jet algebra. -/
theorem project_physicalCut (K : ℕ) (w : MonomialWeights (output V)) (q : output V → ℂ) :
    Ambient.proj ℂ (output V) r (physicalCut (.inr 2) r K w q) =
      prefactor r • finiteValue (V := V) (physicalWave r q) r K w := by
  have hc (z : ℂ) : Ambient.proj ℂ (output V) r (C z) =
      algebraMap ℂ (Ambient.Space ℂ (output V) r) z := rfl
  rw [physicalCut, map_sum, finiteValue, Finset.smul_sum]
  exact Finset.sum_congr rfl fun m _ => by
    rw [map_mul, hc, map_intCast, project_series, mul_smul_comm]

-- As in LogSeries.jetExp_eq_exp_sub_one, with the rational algebra of the jet space.
private theorem jetExp_nil {A : Type} [CommRing A] [Algebra ℂ A] [Algebra ℚ A]
    {n : ℕ} {x : A} (hx : x ^ (n + 1) = 0) :
    jetExp n x = IsNilpotent.exp x - 1 := by
  rw [jetExp, PowerSeries.trunc_sub, PowerSeries.trunc_one, map_sub, map_one,
    Polynomial.aeval_def, PowerSeries.eval₂_trunc_eq_sum_range, IsNilpotent.exp_eq_sum hx]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [PowerSeries.coeff_exp, RingHom.map_rat_algebraMap, Algebra.smul_def, one_div]

/-- The inverse change of logarithmic coordinates gives the exponential coordinate. -/
theorem inverse_coord (n : ℕ) (y : Q → ℂˣ) (i : Q) :
    (logChange n tatePeriodUnit (fun j => some (y j))).symm
      (Ambient.coord (n + 1) (fun j => (y j).val) i) =
      physicalWave (n + 1) (fun j => (y j).val) i := by
  have nil : (τ • Ambient.delta ℂ Q (n + 1) i) ^ (n + 1) = 0 := by
    rw [smul_pow, JetUnit.nil, smul_zero]
  rw [Ambient.coord, map_add, logChange_symm_delta, AlgEquiv.commutes, expShift,
    val_tatePeriodUnit, jetExp_nil nil, smul_sub, Algebra.smul_def _ (1 : Ambient.Space ℂ Q (n + 1)),
    mul_one, sub_add_cancel, physicalWave]

/-- Only the pre-existing finite response is read in the ordinary chart.
All higher powers of a polynomial argument are taken before truncation. -/
theorem physicalCut_normalized (n K : ℕ) (w : MonomialWeights (output V)) (y : output V → ℂˣ) :
    let q := fun j => (y j).val
    Ambient.proj ℂ (output V) (n + 1) (physicalCut (.inr 2) (n + 1) K w q) =
      τ⁻¹ ^ (n + 1) • (logChange n tatePeriodUnit (fun j => some (y j))).symm
        ((n.factorial : Ambient.Space ℂ (output V) (n + 1)) *
          finiteValue (V := V) (Ambient.coord (n + 1) q) (n + 1) K w) := by
  intro q
  let g := (logChange n tatePeriodUnit (fun j => some (y j))).symm
  have wave : (fun i => g (Ambient.coord (n + 1) q i)) = physicalWave (n + 1) q :=
    funext (inverse_coord n y)
  have val : g (finiteValue (V := V) (Ambient.coord (n + 1) q) (n + 1) K w) =
      finiteValue (V := V) (physicalWave (n + 1) q) (n + 1) K w := by
    simp only [finiteValue, map_sum, map_mul, map_intCast, map_rat_smul,
      map_pow, map_monoEval, wave]
  rw [project_physicalCut, map_mul, map_natCast, val, prefactor,
    Nat.add_sub_cancel, mul_smul, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]

end SectionConjecture.LogBound.Coding.OutputJets
