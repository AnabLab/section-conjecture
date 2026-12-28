import SectionConjecture.LogBound.JointPlan.Centres.TaylorPlayback

/-!
# An ordinary response with a time truncation error

At an arc endpoint, the two shutter changes prescribe truncated
one-variable jets. Pay for the ordinary error once, before the
centred coefficients are compared with the polylogarithmic tape.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.WireSide

open OAI.NumberTheory.Transcendence Groups PeriodBounds DigitWindows PolyAction
open PadicSchanuel.Polylogarithm MvPolynomial Equations.Jet
open Coding.OutputJets
open FactorialColumns (onColumns torusAt)
open scoped MvPolynomialNorm Alphabet

variable {h d R : ℕ} {H : Ranks.Hodge h d R} {arc : Bool}

/-- A unit-ball bound on the inverse change controls all centred coefficients.
At the last jet order, the coefficients above the cutoff vanish. -/
theorem centredSection_dist {W I X O : FI}
    {A : HodgeData (Restriction.systems W h d R I X O).shape H}
    {p : Location A arc} (E : Extension p) (j : Fin R) (last : j.val + 1 = R)
    {B η : ℝ} (hB : 0 ≤ B) (hη : 0 ≤ η)
    (change : ∀ x, JetBound 1 x → JetBound B ((E.outputChange j).symm x))
    {x x' : Ambient.Space ℂ A.outputVariables.α (j.val + 1)}
    (err : JetBound η (x' - x)) (c : ℂ) (l : A.outputVariables.α →₀ ℕ) :
    dist (coeff l (c • centredSection E j x')) (coeff l (c • centredSection E j x)) ≤
      ‖c‖ * (B * η) := by
  rw [dist_eq_norm, ← coeff_sub, ← smul_sub, ← map_sub, coeff_smul, norm_smul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  by_cases hl : l.degree < j.val + 1
  · have bound : JetBound (B * η) ((E.outputChange j).symm (x' - x)) :=
      jetBound_of_norm_le ((norm_jetCoeff_map_le hB (E.outputChange j).symm.toLinearMap change
        (x' - x)).trans (mul_le_mul_of_nonneg_left (norm_jetCoeff_le_of_jetBound hη err) hB))
    rw [← centredSection_proj E j] at bound
    simpa only [jetCoeff_proj] using (jetBound_iff _).mp bound ⟨l, hl⟩
  · have hd := (centredSection_low E j (x' - x)).trans_le (last.ge.trans (le_of_not_gt hl))
    rw [coeff_eq_zero_of_totalDegree_lt hd, norm_zero]
    exact mul_nonneg hB hη

variable {S : MarkedWires.Shape} {T W : FI} {A : HodgeData S H}
    {ι : A.jets.equationGenerators.α ↪ T.α}
    (p : Location (onColumns T W A ι) arc) (j : Fin R)

local notation "Q₀" => output (JetData.pointVariables (HodgeData.jets A))

set_option maxHeartbeats 400000 in
/-- Combine the polylogarithm tail with the error in the ordinary jet before scaling. -/
theorem centredSection_playback_near (last : j.val + 1 = R) (K L : ℕ) (w : MonomialWeights Q₀)
    (y : Q₀ → ℂˣ) (Y : Q₀ → ℂ) (hy : spin ∘ Y = fun i => (y i).val)
    (x x' : Ambient.Space ℂ Q₀ (j.val + 1))
    (read : ((R - 1).factorial : Ambient.Space ℂ Q₀ (j.val + 1)) *
      finiteValue (V := A.jets.pointVariables)
        (Ambient.coord (j.val + 1) (fun i => (y i).val)) R K w =
      (L : Ambient.Space ℂ Q₀ (j.val + 1)) * x')
    {B η : ℝ} (hB : 0 ≤ B) (hη : 0 ≤ η)
    (change : ∀ z, JetBound 1 z → JetBound B
      ((logChange j.val tatePeriodUnit (fun i => some (y i))).symm z))
    (err : JetBound η (x' - x))
    {k s D : ℝ} (hk : 0 ≤ k) (hD : 0 ≤ D) (half : PadicSchanuel.Encoding.decay k s 0 ≤ 1/2)
    (degree : ∀ m ∈ w.support, (m.degree : ℝ) ≤ D)
    (dec : ∀ m ∈ w.support, 0 < m (.inr 2) ∧
      ‖monoEval m (fun i => (y i).val)‖ ≤ Real.exp (-(k ^ s / 2 * m (.inr 2)))) (l : Q₀ →₀ ℕ) :
    let E := torusAt p tatePeriodUnit y Y (.inr 2) (.inr 5)
    dist (coeff l (lift R w Y)) (coeff l (playbackScale R L • centredSection E j x)) ≤
      ‖w‖ * (physicalTailCost R D * PadicSchanuel.Encoding.decay k s K) +
        ‖playbackScale R L‖ * (B * η) := by
  intro E
  refine (dist_triangle _ (coeff l (playbackScale R L • centredSection E j x')) _).trans ?_
  exact add_le_add (centredSection_playback p j last K L w y Y hy x' read hk hD half degree dec l)
    (centredSection_dist E j last hB hη change err _ l)

end SectionConjecture.LogBound.JointPlan.Centres.WireSide
