import SectionConjecture.LogBound.ScalarSteps.TaylorEndpoint
import SectionConjecture.LogBound.PriceChange.OuterRoom
import SectionConjecture.LogBound.PriceChange.CalendarShutter

/-!
# Measured Taylor representatives in the two markings

Trwindow 316–352 and trcal 449–475. The starting representative stays
on the split flag. At the final vertex one can use the exact full Taylor
model and then make the finite changes of marking for both schedules.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PriceChange

open Filter OAI.NumberTheory.Transcendence
open Schanuel MovingFlags Growth PeriodBounds Circuit CAT Matrix
open PadicSchanuel Polylogarithm Polylogarithm.Shape FourierFrames
open ScalarSteps HodgeBounds HodgeBounds.DiagramBounds Construction BoundaryCosts ProductDisks
open OAI.AlgebraicGeometry.ZilberPink.Grid

attribute [local instance] binaryDigit registerAlphabet

variable {s : Shape} {C E : ℕ} {ε δ : ℝ} [Schanuel.StateSpace.Facts] {ι : Type}
    {B : ScaledFamily ι} {K S : LogScale B.U} {N R : ℕ} {η : ℝ}
    (F : Measurement B K S N R η) (control : CalendarControl s C E δ)
    (fit : MatrixModels.Fits B K N R) (room : 10 * E + 10 * s.R ≤ N)
    (j : s.Q) (hε : 0 < ε)
    {c : ι → s.Code} {v : ι → s.Q → ℂ} {G : ι → s.Lifts ℂ}
    (code : ∀ᶠ i in B.U, s.CodeBounds (c i) (K.height i ^ C))
    (letters : ∀ᶠ i in B.U, ∀ d ∈ s.support (c i), ‖spin (dot d (v i))‖ ≤ 1 / 2)
    (endpoint : ∀ᶠ i in B.U, TaylorEndpoint s (K.height i) ε (c i) (v i) (G i))

include control fit room j hε code letters endpoint

/-- At the original exponent, identify the two representatives with the
split and Taylor models. The same endpoint works for all markings. -/
theorem CalendarControl.taylor_endpoints :
    let split := F.x (s.series (10 * E) B.U (fun _ => 1))
    let final := F.x (s.series (10 * E) B.U (fun i => s.model (v i) (G i)))
    calendarFlag F E c v = calendarPoint final ∧
      (calendarFlag (s := s) F E 0 0).Represents split ∧
      (calendarFlag F E c v).Represents final := by
  intro split final
  obtain ⟨ρ, hρ, step⟩ := control
  have hk (i : ι) : 0 < K.height i := zero_lt_two.trans_le (fit.two_le i)
  have size : ∀ᶠ i in B.U, ∀ _ : Bool, ∀ q, ‖v i q‖ ≤ 1 * K.height i ^ 4 := by
    filter_upwards [endpoint] with i hi _ q
    refine (norm_le_pi_norm (v i) q).trans (hi.size.trans ?_)
    rw [one_mul]
    have two := fit.two_le i
    have le : 2 ≤ K.height i ^ 2 := by nlinarith
    nlinarith [sq_nonneg (K.height i ^ 2 - 2)]
  have out := step F fit room le_rfl (M := 0) c (fun _ => j) (fun i _ => v i) code size
    (letters.mono fun _ h _ => h) (.of_forall fun _ _ _ => EqOutside.rfl _ _)
  have start := step F fit room le_rfl (M := 0) (L := 0) 0 (fun _ => j) (fun _ _ => 0)
    (.of_forall fun i => by
      have pos := pow_nonneg (hk i).le C
      exact ⟨by simp [pos], by simp, by simp [pos]⟩)
    (.of_forall fun _ _ _ => by simp) (.of_forall fun _ _ => by simp)
    (.of_forall fun _ _ _ => EqOutside.rfl _ _)
  have bounds := out.mono fun _ h => h.2 false
  have eq := measured_flag_eq_taylor F fit room hρ hε bounds endpoint
  refine ⟨congrArg calendarPoint eq, ?_, ?_⟩
  · have zero := calendar_tame hρ hk F.midscale K.dial room (start.mono fun _ h => h.2 false)
    simpa [calendarFlag, split] using calendarPoint_represents (F.bandDial zero)
  · have valid := F.bandDial (calendar_tame hρ hk F.midscale K.dial room bounds)
    have represented := calendarPoint_represents valid
    unfold calendarFlag
    unfold final
    rw [← eq]
    exact represented

/-- Arbitrary finite changes of marking can be applied *after* the Taylor
comparison. The two measured representatives in the scalar walk then work
on both marked schedules, with any strictly positive error allowance. -/
theorem CalendarControl.marked_taylor_endpoints {budget : ℝ} (hb : 0 < budget)
    (e : Bool → Bool → ∀ i, GL s.Wire (Bits (screen K R i)))
    {y : Bool → Bool → StateFamily B (fun i => ComplexDigits (screen K R i) s.Wire)}
    (hy : ∀ arc t, (y arc t).Represents
      (LimitState.relabel (fun i => ComplexDigits.dual (e arc t i))
        (legEnds (F.x (s.series (10 * E) B.U (fun _ => 1)))
          (F.x (s.series (10 * E) B.U (fun i => s.model (v i) (G i)))) t))) :
    let x := legEnds (calendarFlag (s := s) F E 0 0) (calendarFlag F E c v)
    ∀ᶠ i in B.U, ∀ arc,
      (∀ t u v, ComplexDigits.dual (e arc t i) (u + v) =
        ComplexDigits.dual (e arc t i) u + ComplexDigits.dual (e arc t i) v) ∧
      (dist (y arc false i) (run (ComplexDigits.dual (e arc false i)) (x false i)) +
        dist (run (ComplexDigits.dual (e arc true i)) (x true i)) (y arc true i)) /
          (ScaleCap.width * √(Real.log (K.height i))) < budget := by
  intro x
  obtain ⟨_, start, finish⟩ :=
    CalendarControl.taylor_endpoints F control fit room j hε code letters endpoint
  refine eventually_marked_endpoint_room (s := s) fit hb (x := x) ?_ e hy
  intro t
  cases t
  · exact start
  · exact finish

end SectionConjecture.LogBound.PriceChange
