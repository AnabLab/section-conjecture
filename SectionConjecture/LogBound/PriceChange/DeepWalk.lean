import SectionConjecture.LogBound.Flags.Amplitude
import SectionConjecture.LogBound.PriceChange.CalendarWalk
import SectionConjecture.LogBound.PriceChange.DeepFlags

/-!
# A fixed depth for the ordinary scalar walk

Fxgrid 73–75, pojunction 178–179 and the addendum after (E4).
The initial comparison has precision exponential in a fixed multiple
of the base height. We can choose that multiple by diagonalizing the
bad deep points. The end representatives are independent of these points.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PriceChange

open Filter OAI.NumberTheory.Transcendence
open Schanuel MovingFlags Growth PeriodBounds
open PadicSchanuel Polylogarithm Polylogarithm.Shape FourierFrames
open ScalarSteps InitialMotions
open scoped Classical

attribute [local instance] binaryDigit registerAlphabet

/-- If every sequence with increasing precision works, one fixed
precision works for all choices at almost every index. -/
theorem fixed_precision {ι X : Type} [Nonempty X] {U : Ultrafilter ι} {k : ι → ℝ}
    (grow : Tendsto k U atTop) {P : ι → ℕ → X → Prop} {Q : ι → X → Prop}
    (run : ∀ (m : ι → ℕ), Tendsto m U atTop → ∀ x : ι → X,
      (∀ᶠ i in U, P i (m i) (x i)) → ∀ᶠ i in U, Q i (x i)) :
    ∃ c : ℕ, ∀ᶠ i in U, ∀ x, P i c x → Q i x := by
  by_contra! h
  obtain ⟨m, _, hm, hbad⟩ := Flags.Amplitude.diagonal
    (tendsto_nat_floor_atTop.comp grow) (P := fun i c => ∃ x, P i c x ∧ ¬ Q i x) h
  let x (i : ι) := if h : ∃ t, P i (m i) t ∧ ¬ Q i t then h.choose else Classical.arbitrary X
  have fail : ∀ᶠ i in U, P i (m i) (x i) ∧ ¬ Q i (x i) := by
    filter_upwards [hbad] with i hi
    simpa only [x, dite_eq_left hi] using hi.choose_spec
  obtain ⟨i, hi, hq⟩ := (fail.and (run m hm x (fail.mono fun _ h => h.1))).exists
  exact hi.2 hq

section

variable {s : Shape} {n : ℕ} (order : Fin n ≃ s.Q)
  [Schanuel.StateSpace.Facts] {ι : Type} {B : ScaledFamily ι}
  {K S : LogScale B.U} {N R : ℕ} {η : ℝ} (F : Measurement B K S N R η)

/-- Keep the measured target and the split origin exactly, using the
same capped representative on both sides of each interior vertex. -/
def MeasuredWalk (E : ℕ) (ε M : ℝ) (c : ι → s.Code) (j : ι → s.Q)
    (u : ι → s.Q → ℂ) (i : ι) (d : s.Q → ℂ) : Prop :=
  let w := Fin.cons (α := fun _ => s.Code) (c i) (fun _ : Fin n => 0)
  let axis := Fin.cons (α := fun _ => s.Q) (j i) order
  ∃ x : Fin (n + 2) → (B.arena i).S (ComplexDigits (screen K R i) s.Wire),
    x 0 = calendarFlag F E c u i ∧
    x (Fin.last (n + 1)) = calendarFlag (s := s) F E 0 0 i ∧
    (∀ a, Arena.Caps (A := binaryArena (B.arena i)) 0 1 (x a)) ∧
    PaidCalendarPath (A := B.arena i) (K.height i) ε M w axis (walkLog order d (u i)) x ∧
    CalendarSteps (A := B.arena i) (K.height i) (ε / ((n + 1 : ℕ) : ℝ)) M w axis
      (walkLog order d (u i)) x

private theorem measuredWalk_of_calendar {E : ℕ} {ε M : ℝ} (c : ι → s.Code) (j : ι → s.Q)
    (u d : ι → s.Q → ℂ) (i : ι)
    (pay :
      let w := fun i => Fin.cons (α := fun _ => s.Code) (c i) (fun _ : Fin n => 0)
      let axis := fun i => Fin.cons (α := fun _ => s.Q) (j i) order
      let v := fun i => walkLog order (d i) (u i)
      CalendarSteps (K.height i) (ε / ((n + 1 : ℕ) : ℝ)) M (w i) (axis i) (v i)
        (calendarVertices F E w v i)) :
    MeasuredWalk order F E ε M c j u i (d i) := by
  let w := fun i => Fin.cons (α := fun _ => s.Code) (c i) (fun _ : Fin n => 0)
  let v := fun i => walkLog order (d i) (u i)
  refine ⟨calendarVertices F E w v i, ?_, ?_, calendarVertices_caps F E w v i,
    paid_path_of_steps pay, pay⟩
  · simp only [calendarVertices, pathVertices, Fin.cons_zero, stepVertex, ite_true,
      Fin.castSucc_zero, w, v, walkLog]
  · have empty : (fun a => w a (Fin.last n)) = 0 := by
      funext a
      cases n with
      | zero => exact Fin.elim0 (order.symm (j i))
      | succ n =>
        rw [show Fin.last (n + 1) = (Fin.last n).succ from rfl]
        simp only [w, Fin.cons_succ, Pi.zero_apply]
    have origin : (fun a => v a (stepVertex (Fin.last n) false)) = 0 := by
      funext a q
      simp [v, stepVertex, walkLog, visited_last]
    rw [show Fin.last (n + 1) = (Fin.last n).succ from rfl, calendarVertices,
      pathVertices, Fin.cons_succ]
    exact congrArg₂ (fun p t => calendarFlag (s := s) F E p t i) empty origin

end

/-- The measured choices at the two outside vertices can be fixed before
choosing the deep point. One finite multiplier of the height suffices
for every admissible deep point on a common set of indices. -/
theorem calendar_walk_fixed_depth {s : Shape} {n : ℕ} (order : Fin n ≃ s.Q)
    (C : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ E : ℕ, CalendarControl s C E (ε / ((n + 1 : ℕ) : ℝ)) ∧
      ∀ [Schanuel.StateSpace.Facts] {ι : Type} {B : ScaledFamily ι}
      {K S : LogScale B.U} {N R : ℕ} {η M L : ℝ} (F : Measurement B K S N R η),
      MatrixModels.Fits B K N R → 10 * E + 10 * s.R ≤ N → 0 ≤ M →
      ∀ (c : ι → s.Code) (j : ι → s.Q) (u : ι → s.Q → ℂ),
      (∀ᶠ i in B.U, s.CodeBounds (c i) (K.height i ^ C)) →
      (∀ᶠ i in B.U, ∀ q, ‖u i q‖ ≤ L * K.height i ^ 4) →
      (∀ᶠ i in B.U, ∀ a ∈ s.support (c i), ‖spin (dot a (u i))‖ ≤ 1 / 2) →
      ∃ D : ℕ, ∀ᶠ i in B.U, ∀ d : s.Q → ℂ,
        (∀ q, ‖d q‖ ≤ L * K.height i ^ 4) →
        (∀ a ∈ s.support (c i), ‖spin (dot a d)‖ ≤ 1 / 2) →
        EqOutside (j i) d (u i) →
        s.Close (D * K.height i) (s.flag 0 d) (s.flag (c i) d) →
        MeasuredWalk order F E ε M c j u i d := by
  obtain ⟨E, control, walk⟩ := calendar_walk_of_rate order C he
  refine ⟨E, control, ?_⟩
  intro _ ι B K S N R η M L F fit room hm c j u code size letters
  let valid (i : ι) (D : ℕ) (d : s.Q → ℂ) :=
    (∀ q, ‖d q‖ ≤ L * K.height i ^ 4) ∧
    (∀ a ∈ s.support (c i), ‖spin (dot a d)‖ ≤ 1 / 2) ∧
    EqOutside (j i) d (u i) ∧ s.Close (D * K.height i) (s.flag 0 d) (s.flag (c i) d)
  suffices ∃ D : ℕ, ∀ᶠ i in B.U, ∀ d, valid i D d →
      MeasuredWalk order F E ε M c j u i d by
    obtain ⟨D, good⟩ := this
    exact ⟨D, good.mono fun i h d bound radius off close => h d ⟨bound, radius, off, close⟩⟩
  apply fixed_precision K.grows
  intro m grow d good
  let v (i : ι) (t : Bool) := if t then u i else d i
  have rate : Tendsto (fun i => (m i : ℝ) * K.height i / K.height i) B.U atTop := by
    refine (tendsto_natCast_atTop_atTop.comp grow).congr' (.of_forall fun i => ?_)
    exact (mul_div_cancel_right₀ _ (zero_lt_two.trans_le (fit.two_le i)).ne').symm
  have height : ∀ᶠ i in B.U, ∀ t q, ‖v i t q‖ ≤ L * K.height i ^ 4 := by
    filter_upwards [good, size] with i hi hu t
    cases t
    · exact hi.1
    · exact hu
  have zone : ∀ᶠ i in B.U, ∀ t, ∀ a ∈ s.support (c i), ‖spin (dot a (v i t))‖ ≤ 1 / 2 := by
    filter_upwards [good, letters] with i hi hu t
    cases t
    · exact hi.2.1
    · exact hu
  have paid := walk F fit room hm c j v code height zone
    (good.mono fun i hi => hi.2.2.1) (H := fun i => m i * K.height i) rate
    (good.mono fun i hi => hi.2.2.2)
  exact paid.mono fun i hi => measuredWalk_of_calendar order F c j u d i hi

/-- The depth criterion of fxgrid 73–75 on the actual monomials suffices
for the measured walk. A single positive depth threshold works before
choosing the deep logarithms, even if the ramp depth is increased. -/
theorem calendar_walk_of_depth {s : Shape} {n : ℕ} (order : Fin n ≃ s.Q)
    (C : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ E : ℕ, CalendarControl s C E (ε / ((n + 1 : ℕ) : ℝ)) ∧
      ∀ [Schanuel.StateSpace.Facts] {ι : Type} {B : ScaledFamily ι}
      {K S : LogScale B.U} {N R : ℕ} {η M L : ℝ} (F : Measurement B K S N R η),
      MatrixModels.Fits B K N R → 10 * E + 10 * s.R ≤ N → 0 ≤ M →
      ∀ (c : ι → s.Code) (j : ι → s.Q) (u : ι → s.Q → ℂ),
      (∀ᶠ i in B.U, s.CodeBounds (c i) (K.height i ^ C)) →
      (∀ᶠ i in B.U, ∀ q, ‖u i q‖ ≤ L * K.height i ^ 4) →
      (∀ᶠ i in B.U, ∀ a ∈ s.support (c i), ‖spin (dot a (u i))‖ ≤ 1 / 2) →
      ∃ D : ℝ, 0 < D ∧ ∀ᶠ i in B.U, ∀ {A : ℝ}, D ≤ A → ∀ d : s.Q → ℂ,
        (∀ q, ‖d q‖ ≤ L * K.height i ^ 4) →
        (∀ a ∈ s.support (c i), ‖spin (dot a d)‖ ≤ Real.exp (-(A * K.height i / 2))) →
        EqOutside (j i) d (u i) →
        MeasuredWalk order F E ε M c j u i d := by
  obtain ⟨E, control, walk⟩ := calendar_walk_fixed_depth order C he
  refine ⟨E, control, ?_⟩
  intro _ ι B K S N R η M L F fit room hm c j u code size letters
  obtain ⟨D, good⟩ := walk F fit room hm c j u code size letters
  refine ⟨2 * (D + 1 : ℝ), by positivity, ?_⟩
  filter_upwards [good, code, K.grows.eventually (eventually_deep_flags s C L)]
    with i hi hc hd A hA d bound deep off
  have cmp : (D + 1 : ℝ) * K.height i ≤ A * K.height i / 2 := by
    rw [le_div_iff₀ zero_lt_two, mul_right_comm, mul_comm _ (2 : ℝ)]
    exact mul_le_mul_of_nonneg_right hA (zero_le_two.trans (fit.two_le i))
  obtain ⟨half, close⟩ := hd D (j i) hc bound fun a ha =>
    (deep a ha).trans (Real.exp_le_exp.mpr (neg_le_neg cmp))
  exact hi d bound half off close

end SectionConjecture.LogBound.PriceChange
