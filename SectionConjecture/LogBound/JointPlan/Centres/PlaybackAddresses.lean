import SectionConjecture.LogBound.JointPlan.Centres.TaylorGerms
import SectionConjecture.LogBound.CorrectionSlots.PlaybackReadout

/-!
# Five families of ordinary reads suffice for the paired code

The two blocks of shared inputs use identical physical weights.
Each vanishes at the opposite register. The duplicate and equations
occur only in the first output.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.WireSide

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows PolyAction
open PadicSchanuel.Polylogarithm Equations.Jet MarkedWindows RegisterMatch
open FactorialColumns (onColumns torusAt rampAt pointValues)
open Coding.OutputJets
open scoped Alphabet

section Reads

variable {V : FI} {j R K L : ℕ} {z : output V → ℂˣ} {η : ℝ}
    {w : MonomialWeights (output V)} {x : Ambient.Space ℂ (output V) (j + 1)}

/-- An exact response satisfies every nonnegative jet bound. -/
theorem ReadsJet.exact_read (hη : 0 ≤ η)
    (h : slotRead (V := V) (j + 1) (fun i => (z i).val) R K w = L * x) :
    ReadsJet (V := V) j R K L z η w x := by
  refine ⟨x, h, (jetBound_iff _).mpr fun i => ?_⟩
  simp [hη]

theorem ReadsJet.zero (hη : 0 ≤ η) : ReadsJet (V := V) j R K L z η 0 0 :=
  ReadsJet.exact_read hη (by rw [slotRead_zero, mul_zero])

end Reads

section Single

variable (W I X O : FI) (h d R : ℕ)

private def sharedAddress : Unit ⊕ X.α ⊕ X.α → LongScalar (Restriction.systems W h d R I X O)
  | .inl i => .inr (.inl i)
  | .inr (.inl i) => .inr (.inr (.inl i))
  | .inr (.inr i) => .inr (.inr (.inr (.inl i)))

private theorem sideInputs_apply (b : Bool) (v : twinInputs I X → ℂ) :
    sideInputs W I X O h d R b v =
      scalarVector (W := W) (O := O) 0 (if b then 0 else fun j => v (.inl j))
        (v (.inr (b, .inl ()))) (fun j => v (.inr (b, .inr (.inl j))))
        (fun j => v (.inr (b, .inr (.inr j)))) 0 := rfl

private theorem single_one {J : Type} [DecidableEq J] (i : J) :
    (Pi.single i 1 : J → ℂ) = fun j => if j = i then 1 else 0 := by
  funext j
  by_cases h : j = i
  · subst j
    simp
  · rw [Pi.single_eq_of_ne h, ite_eq_right h]

private theorem sideInputs_equation (b : Bool) (i : I.α) :
    sideInputs W I X O h d R b (Pi.single (.inl i) 1 : twinInputs I X → ℂ) =
      if b then 0 else
        (Pi.single (.inl (.inr i)) 1 : LongScalar (Restriction.systems W h d R I X O) → ℂ) := by
  simp only [sideInputs_apply, single_one]
  funext l
  change (Coeff h d R ⊕ I.α) ⊕ Unit ⊕ X.α ⊕ X.α ⊕ O.α at l
  rcases l with ((l | l) | ⟨⟩ | l | l | l) <;> cases b <;>
    simp [scalarVector, LongScalar, twinInputs,
      MarkedWires.Shape.shared, MarkedWires.Systems.shape, Restriction.systems, FI.of] <;>
    first | rfl | (split_ifs <;> grind)

set_option maxHeartbeats 400000 in
private theorem sideInputs_shared (b b' : Bool) (r : Unit ⊕ X.α ⊕ X.α) :
    sideInputs W I X O h d R b (Pi.single (.inr (b', r)) 1 : twinInputs I X → ℂ) =
      if b' = b then
        (Pi.single (sharedAddress W I X O h d R r) 1 :
          LongScalar (Restriction.systems W h d R I X O) → ℂ)
      else 0 := by
  simp only [sideInputs_apply, single_one]
  funext l
  change (Coeff h d R ⊕ I.α) ⊕ Unit ⊕ X.α ⊕ X.α ⊕ O.α at l
  rcases l with ((l | l) | ⟨⟩ | l | l | l) <;> rcases r with ⟨⟩ | i | i <;>
    cases b <;> cases b' <;>
    simp [scalarVector, LongScalar, twinInputs, sharedAddress,
      MarkedWires.Shape.shared, MarkedWires.Systems.shape, Restriction.systems, FI.of] <;>
    first | rfl | (split_ifs <;> grind)

end Single

variable {h d R K L : ℕ} {η : ℝ} {H : Ranks.Hodge h d R} {S : MarkedWires.Shape} {T W : FI}
    {A : HodgeData S H} {ι : A.jets.equationGenerators.α ↪ T.α}
    {arc : Bool} (p : Location (onColumns T W A ι) arc) (i : Fin R)
    (y : output A.jets.pointVariables → ℂˣ) (Y : output A.jets.pointVariables → ℂ)
    (hR : 1 < R) (a : Fin h)

/-- The output variables of an installed jet are the physical table variables. -/
abbrev tableInclusion (A : HodgeData S H) (T W : FI) (ι : A.jets.equationGenerators.α ↪ T.α)
    (j : Fin R) (x : Ambient.Joint A.jets.pointVariables.α j.val) :
    Ambient.Space ℂ (output A.jets.pointVariables) (j.val + 1) :=
  (onColumns T W A ι).includeJet j x

local notation "V₀" => JetData.pointVariables (HodgeData.jets A)
local notation "A₀" => onColumns T W A ι
local notation "z₀" => scalarParameters (onColumns T W A ι) hR a
local notation "rd" => ReadsJet (V := V₀) (Fin.val i) R K L y η
local notation "ramp₀" => Units.val (rampAt y (Sum.inr 2) (Sum.inr 5) R (Fin.val i + 1))
local notation "incl₀" => tableInclusion A T W ι i
local notation "pt₀" => pointValues A₀ y

set_option maxHeartbeats 400000 in
/-- Extend the five families of physical reads to all scalar and copy addresses. -/
theorem playback_addresses (U : PhysicalTape V₀ z₀ (Request h d)) (step : Bool) (hη : 0 ≤ η)
    (eqn : ∀ l, rd (U.step step false (.inl (.inl l)))
      (ramp₀ * incl₀ (p.displacedEquation i l pt₀)))
    (constant : rd (U.weight (U.shared (.inr (.inr none))))
      (ramp₀ * incl₀ (JetArc.constantColumn (V₀).α i.val 1)))
    (pos : ∀ l, rd (U.weight (U.shared (.inr (.inr (some l)))))
      (ramp₀ * incl₀ (p.displacedInput i l pt₀)))
    (neg : ∀ l, rd (U.r l) (ramp₀ * incl₀ (p.negative i l)))
    (copy : ∀ μ, rd (U.weight (U.shared (.inr (.inl μ))))
      (displacedMultiplier p i tatePeriodUnit y Y (.inr 2) (.inr 5) μ)) :
    (∀ b l, rd (U.step step b (.inl l)) (scalarGerm p i y Y (.inr 2) (.inr 5) b l)) ∧
    (∀ b μ, rd (U.w b μ) (copyGerm p i y Y (.inr 2) (.inr 5) b μ)) := by
  have hz : (A₀).includeJet i 0 = 0 := map_zero ((A₀).includeJetL i)
  constructor
  · rintro b (l | ⟨b', r⟩)
    · unfold scalarGerm
      erw [sideInputs_equation]
      cases b
      · erw [ite_eq_right (by decide : false ≠ true), physicalJoint_single]
        exact eqn l
      · rw [ite_eq_left rfl, map_zero, hz, mul_zero]
        have no : U.step step true (.inl (.inl l)) = 0 := by
          change U.base step true (.inl l) + 0 = 0
          cases step <;> simp [PhysicalTape.base, PhysicalTape.q, PhysicalTape.address,
            PhysicalTape.added]
        rw [no]
        exact ReadsJet.zero hη
    · rw [U.row]
      unfold scalarGerm
      erw [sideInputs_shared]
      by_cases same : b' = b
      · erw [ite_eq_left same, ite_eq_left same, physicalJoint_single]
        rcases r with ⟨⟩ | l | l
        · exact constant
        · exact pos l
        · exact neg l
      · rw [ite_eq_right same, ite_eq_right same, map_zero, hz, mul_zero]
        exact ReadsJet.zero hη
  · intro b μ
    cases b
    · exact copy μ
    · exact ReadsJet.zero hη

end SectionConjecture.LogBound.JointPlan.Centres.WireSide
