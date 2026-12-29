import SectionConjecture.LogBound.PriceChange.TaylorRepresentatives

/-!
# Taylor substitution across a change of scalar code

Trwindow 316–352. At the ordinary endpoint the path uses only the
shared rows. The comparison with the Taylor model uses the first
shutter code evaluated at that same point. Use the full flag equality
there before restricting any of the inputs.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PriceChange

open Filter OAI.NumberTheory.Transcendence
open Schanuel MovingFlags Growth PeriodBounds
open PadicSchanuel Polylogarithm Polylogarithm.Shape FourierFrames
open ScalarSteps

attribute [local instance] binaryDigit registerAlphabet

variable {s : Shape} {C E : ℕ} {ε δ : ℝ} [Schanuel.StateSpace.Facts] {ι : Type}
    {B : ScaledFamily ι} {K S : LogScale B.U} {N R : ℕ} {η L : ℝ}
    (F : Measurement B K S N R η)

/-- Use the representative already chosen for the incoming code. The exact
model and its coefficient estimates refer only to the outgoing code. -/
theorem CalendarControl.taylor_of_switch (control : CalendarControl s C E δ)
    (fit : MatrixModels.Fits B K N R) (room : 10 * E + 10 * s.R ≤ N)
    (j : s.Q) (hε : 0 < ε)
    {c d : ι → s.Code} {v : ι → s.Q → ℂ} {G : ι → s.Lifts ℂ}
    (old : ∀ᶠ i in B.U, s.CodeBounds (c i) (K.height i ^ C))
    (fresh : ∀ᶠ i in B.U, s.CodeBounds (d i) (K.height i ^ C))
    (size : ∀ᶠ i in B.U, ∀ q, ‖v i q‖ ≤ L * K.height i ^ 4)
    (first : ∀ᶠ i in B.U, ∀ m ∈ s.support (c i), ‖spin (dot m (v i))‖ ≤ 1 / 2)
    (last : ∀ᶠ i in B.U, ∀ m ∈ s.support (d i), ‖spin (dot m (v i))‖ ≤ 1 / 2)
    {H : ι → ℝ} (grow : Tendsto (fun i => H i / K.height i) B.U atTop)
    (close : ∀ᶠ i in B.U, s.Close (H i) (s.flag (c i) (v i)) (s.flag (d i) (v i)))
    (endpoint : ∀ᶠ i in B.U, TaylorEndpoint s (K.height i) ε (d i) (v i) (G i)) :
    let split := F.x (s.series (10 * E) B.U (fun _ => 1))
    let final := F.x (s.series (10 * E) B.U (fun i => s.model (v i) (G i)))
    calendarFlag F E c v = calendarPoint final ∧
      (calendarFlag (s := s) F E 0 0).Represents split ∧
      (calendarFlag F E c v).Represents final := by
  intro split final
  have measured := CalendarControl.taylor_endpoints F control fit room j hε fresh last endpoint
  obtain ⟨ρ, hr, step⟩ := control
  have both := step F fit room (M := 0) (L := L) le_rfl
  have bound := size.mono (q := fun i => ∀ _ : Bool, ∀ q, ‖v i q‖ ≤ L * K.height i ^ 4)
    fun _ h _ => h
  have x := both c (fun _ => j) (fun i _ => v i) old bound (first.mono fun _ h _ => h)
    (.of_forall fun _ _ _ => EqOutside.rfl _ _)
  have y := both d (fun _ => j) (fun i _ => v i) fresh bound (last.mono fun _ h _ => h)
    (.of_forall fun _ _ _ => EqOutside.rfl _ _)
  have eq := calendar_junction F hr (fun i => zero_lt_two.trans_le (fit.two_le i)) room
    (c := c) (d := d) (u := v) (x.mono fun _ h => h.2 false)
    (y.mono fun _ h => h.2 false) grow close
  rw [eq]
  exact measured

end SectionConjecture.LogBound.PriceChange
