import SectionConjecture.LogBound.JointPlan.Centres.ScaledTaylorPair
import SectionConjecture.LogBound.Coding.PhysicalPlayback
import SectionConjecture.LogBound.PolynomialCopies.ColumnPlayback

/-!
# Ordinary physical columns supply the centred Taylor approximation

At the full order, every hypothesis is on a single finite response
in the ordinary displacement algebra, or on the collected monomials.
No comparison of polynomial coefficients is required as an input.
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

/-- Projecting the centred representative recovers the jet in logarithmic coordinates. -/
theorem centredSection_proj {W I X O : FI}
    {A : HodgeData (Restriction.systems W h d R I X O).shape H}
    {p : Location A arc} (E : Extension p) (j : Fin R)
    (x : Ambient.Space ℂ A.outputVariables.α (j.val + 1)) :
    Ambient.proj ℂ A.outputVariables.α (j.val + 1) (centredSection E j x) =
      (E.outputChange j).symm x := by
  change Ambient.proj ℂ _ _ (Extension.out A (centredOut A E.output (outJetSection E j x))) = _
  rw [out_centredOut]
  change Ambient.proj ℂ _ _ (JetHeight.shift E.output (Extension.out A (outJetSection E j x))) = _
  rw [JetHeight.proj_shift]
  apply (E.outputChange j).injective
  rw [AlgEquiv.apply_symm_apply]
  exact outJet_outJetSection E j x

variable {S : MarkedWires.Shape} {T W : FI} {A : HodgeData S H}
    {ι : A.jets.equationGenerators.α ↪ T.α}
    (p : Location (onColumns T W A ι) arc) (j : Fin R)

local notation "Q₀" => output (JetData.pointVariables (HodgeData.jets A))

set_option maxHeartbeats 400000 in
/-- At the last jet order, only the polylogarithm tail contributes to the coefficient error. -/
theorem centredSection_playback (last : j.val + 1 = R) (K L : ℕ) (w : MonomialWeights Q₀)
    (y : Q₀ → ℂˣ) (Y : Q₀ → ℂ) (hy : spin ∘ Y = fun i => (y i).val)
    (x : Ambient.Space ℂ Q₀ (j.val + 1))
    (read : ((R - 1).factorial : Ambient.Space ℂ Q₀ (j.val + 1)) *
      finiteValue (V := A.jets.pointVariables)
        (Ambient.coord (j.val + 1) (fun i => (y i).val)) R K w =
      (L : Ambient.Space ℂ Q₀ (j.val + 1)) * x)
    {k s D : ℝ} (hk : 0 ≤ k) (hD : 0 ≤ D) (half : PadicSchanuel.Encoding.decay k s 0 ≤ 1/2)
    (degree : ∀ m ∈ w.support, (m.degree : ℝ) ≤ D)
    (dec : ∀ m ∈ w.support, 0 < m (.inr 2) ∧
      ‖monoEval m (fun i => (y i).val)‖ ≤ Real.exp (-(k ^ s / 2 * m (.inr 2)))) (l : Q₀ →₀ ℕ) :
    let E := torusAt p tatePeriodUnit y Y (.inr 2) (.inr 5)
    dist (coeff l (lift R w Y)) (coeff l (playbackScale R L • centredSection E j x)) ≤
      ‖w‖ * (physicalTailCost R D * PadicSchanuel.Encoding.decay k s K) := by
  intro E
  have low : (centredSection E j x).totalDegree < j.val + 1 :=
    (centredSection_low E j x).trans_le last.ge
  have raw : (j.val.factorial : Ambient.Space ℂ Q₀ (j.val + 1)) *
      finiteValue (V := A.jets.pointVariables)
        (Ambient.coord (j.val + 1) (fun i => (y i).val)) (j.val + 1) K w =
      (L : Ambient.Space ℂ Q₀ (j.val + 1)) * x := by
    rw [show j.val.factorial = (R - 1).factorial from congrArg Nat.factorial (by omega)]
    exact (congrArg (fun r => ((R - 1).factorial : Ambient.Space ℂ Q₀ (j.val + 1)) *
      finiteValue (V := A.jets.pointVariables)
        (Ambient.coord (j.val + 1) (fun i => (y i).val)) r K w) last).trans read
  have bound := physicalLift_prescribed (V := A.jets.pointVariables) j.val K L w y Y hy x
    (centredSection E j x) low raw (centredSection_proj E j x) hk hD half degree dec l
  exact (show ∀ r : ℕ, r = j.val + 1 →
      dist (coeff l (lift r w Y)) (coeff l (playbackScale r L • centredSection E j x)) ≤
        ‖w‖ * (physicalTailCost r D * PadicSchanuel.Encoding.decay k s K) from
    fun r hr => by subst r; exact bound) R last.symm

end SectionConjecture.LogBound.JointPlan.Centres.WireSide
