import SectionConjecture.LogBound.Coding.PhysicalPolylogCut
import SectionConjecture.LogBound.JointPlan.Centres.Outputs

/-!
# From one ordinary prescription to the physical lift

The hypotheses on the coefficients apply after collecting the tape
on its physical slots. The same estimate applies to shared rows
and both shutter changes. It includes the exact constant on the output.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.Coding.OutputJets

open OAI.NumberTheory.Transcendence MvPolynomial PolyAction Groups
open PadicSchanuel Encoding Polylogarithm
open Equations.Jet JointPlan.Centres
open scoped MvPolynomialNorm

/-- The common clearing integer and the Tate period are separate
from the variable ramp and factorial slots. -/
def playbackScale (r L : ℕ) : ℂ := tatePeriod⁻¹ ^ r * L

/-- The normalization for a positive clearing integer is nonzero. -/
theorem playbackScale_ne (r : ℕ) {L : ℕ} (hL : 0 < L) : playbackScale r L ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (inv_ne_zero tatePeriod_ne_zero)) (Nat.cast_ne_zero.mpr hL.ne')

private theorem decay_power {k s : ℝ} (hk : 0 ≤ k) {l : ℕ} (hl : 0 < l)
    {z : ℂ} (hz : ‖z‖ ≤ Real.exp (-(k ^ s / 2 * l))) (K : ℕ) :
    ‖z‖ ^ (K / l + 1) ≤ decay k s K := by
  apply (pow_le_pow_left₀ (norm_nonneg _) hz _).trans
  rw [← Real.exp_nat_mul, decay, Real.exp_le_exp, mul_neg, neg_le_neg_iff,
    mul_comm (↑(K / l + 1) : ℝ), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact_mod_cast Nat.lt_mul_div_succ K hl

variable {V : FI} (n K L : ℕ) (w : MonomialWeights (output V)) (y : output V → ℂˣ)

local notation "q₀" => (fun i => Units.val (y i))
local notation "J" => Ambient.Space ℂ (output V) (n + 1)

/-- Convert a read in the ordinary displacement algebra into a prescription
for the logarithmic Taylor coefficients, with their exact common scale. -/
theorem physicalCut_prescribed (x : J) (P : MvPolynomial (output V) ℂ)
    (read : (n.factorial : J) * finiteValue (V := V) (Ambient.coord (n + 1) q₀) (n + 1) K w =
      (L : J) * x)
    (jet : Ambient.proj ℂ (output V) (n + 1) P =
      (logChange n tatePeriodUnit (fun i => some (y i))).symm x) :
    Ambient.proj ℂ (output V) (n + 1) (physicalCut (.inr 2) (n + 1) K w q₀) =
      Ambient.proj ℂ (output V) (n + 1) (playbackScale (n + 1) L • P) := by
  rw [physicalCut_normalized n K w y, read, map_mul, map_natCast, map_smul, jet,
    playbackScale, mul_smul, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]

set_option maxHeartbeats 400000 in
/-- Compare each coefficient with the prescribed jet, including degrees above the cutoff. -/
theorem physicalLift_prescribed (Y : output V → ℂ) (hy : spin ∘ Y = q₀)
    (x : J) (P : MvPolynomial (output V) ℂ) (low : P.totalDegree < n + 1)
    (read : (n.factorial : J) * finiteValue (V := V) (Ambient.coord (n + 1) q₀) (n + 1) K w =
      (L : J) * x)
    (jet : Ambient.proj ℂ (output V) (n + 1) P =
      (logChange n tatePeriodUnit (fun i => some (y i))).symm x)
    {k s W : ℝ} (hk : 0 ≤ k) (hW : 0 ≤ W) (half : decay k s 0 ≤ 1/2)
    (degree : ∀ m ∈ w.support, (m.degree : ℝ) ≤ W)
    (dec : ∀ m ∈ w.support, 0 < m (.inr 2) ∧
      ‖monoEval m q₀‖ ≤ Real.exp (-(k ^ s / 2 * m (.inr 2)))) (l : output V →₀ ℕ) :
    dist (coeff l (lift (n + 1) w Y)) (coeff l (playbackScale (n + 1) L • P)) ≤
      ‖w‖ * (physicalTailCost (n + 1) W * decay k s K) := by
  rw [dist_eq_norm]
  have hδ : 0 ≤ decay k s K := (Real.exp_pos _).le
  by_cases hl : l.degree < n + 1
  · have eq := congrArg (fun z => jetCoeff (output V) (n + 1) z ⟨l, hl⟩)
      (physicalCut_prescribed n K L w y x P read jet)
    simp only [jetCoeff_proj] at eq
    change coeff l (physicalCut (.inr 2) (n + 1) K w q₀) =
      coeff l (playbackScale (n + 1) L • P) at eq
    rw [← eq]
    refine physicalCut_coeff (.inr 2) (n + 1) K w q₀ Y hy hW hδ degree ?_ ?_ l
    · intro m hm
      have h := decay_power hk (dec m hm).1 (dec m hm).2 0
      simpa using h.trans half
    · exact fun m hm => decay_power hk (dec m hm).1 (dec m hm).2 K
  · have h1 : (lift (n + 1) w Y).totalDegree < n + 1 :=
      (Nat.le_sub_one_iff_lt (Nat.succ_pos n)).mp (totalDegree_qLift (n + 1) w (spin ∘ Y))
    have h2 := (totalDegree_smul_le (playbackScale (n + 1) L) P).trans_lt low
    have zero₁ : coeff l (lift (n + 1) w Y) = 0 :=
      coeff_eq_zero_of_totalDegree_lt (h1.trans_le (le_of_not_gt hl))
    have zero₂ : coeff l (playbackScale (n + 1) L • P) = 0 :=
      coeff_eq_zero_of_totalDegree_lt (h2.trans_le (le_of_not_gt hl))
    rw [zero₁, zero₂, sub_zero, norm_zero]
    unfold physicalTailCost
    positivity

end SectionConjecture.LogBound.Coding.OutputJets
