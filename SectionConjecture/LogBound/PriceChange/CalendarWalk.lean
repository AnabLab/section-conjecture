import SectionConjecture.LogBound.InitialMotions.WalkLimits
import SectionConjecture.LogBound.PriceChange.CalendarPath

/-!
# Measured scalar transport along the ordinary walk

Trwindow 316–335 and pojunction 146–164. Introduce the coordinates at
the deep point one by one, then apply the ramp. Only one junction requires
a comparison of different full flags. The two additional shutter steps on
the arc are separate from this walk.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open Filter OAI.NumberTheory.Transcendence
open Schanuel MovingFlags Growth
open PadicSchanuel Polylogarithm Polylogarithm.Shape FourierFrames
open ScalarSteps InitialMotions

/-- Allow any negative log error growing faster than the height at the
junction between the zero code and the ramp code. Every other
junction matches exactly. -/
theorem calendar_walk_of_rate {s : Shape} {n : ℕ} (order : Fin n ≃ s.Q)
    (C : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ E : ℕ, CalendarControl s C E (ε / ((n + 1 : ℕ) : ℝ)) ∧
      ∀ [Schanuel.StateSpace.Facts] {ι : Type} {B : ScaledFamily ι}
      {K S : LogScale B.U} {N R : ℕ} {η M L : ℝ} (F : Measurement B K S N R η),
      MatrixModels.Fits B K N R → 10 * E + 10 * s.R ≤ N → 0 ≤ M →
      ∀ (c : ι → s.Code) (j : ι → s.Q) (u : ι → Bool → s.Q → ℂ),
      (∀ᶠ i in B.U, s.CodeBounds (c i) (K.height i ^ C)) →
      (∀ᶠ i in B.U, ∀ t q, ‖u i t q‖ ≤ L * K.height i ^ 4) →
      (∀ᶠ i in B.U, ∀ t, ∀ d ∈ s.support (c i), ‖spin (dot d (u i t))‖ ≤ 1 / 2) →
      (∀ᶠ i in B.U, EqOutside (j i) (u i false) (u i true)) →
      ∀ {H : ι → ℝ}, Tendsto (fun i => H i / K.height i) B.U atTop →
      (∀ᶠ i in B.U, s.Close (H i)
        (s.flag 0 (u i false)) (s.flag (c i) (u i false))) →
      let w := fun i => Fin.cons (α := fun _ => s.Code) (c i) (fun _ : Fin n => 0)
      let axis := fun i => Fin.cons (α := fun _ => s.Q) (j i) order
      let v := fun i => walkLog order (u i false) (u i true)
      ∀ᶠ i in B.U, CalendarSteps (K.height i) (ε / ((n + 1 : ℕ) : ℝ)) M
        (w i) (axis i) (v i)
        (calendarVertices F E w v i) := by
  obtain ⟨E, control, path⟩ := calendar_path_of_rate s C n he
  refine ⟨E, control, ?_⟩
  intro _ ι B K S N R η M L F fit room hm c j u code size letters off H hr close w axis v
  refine path (L := L) F fit room hm w axis v ?_ ?_ ?_ ?_ hr ?_
  · filter_upwards [code] with i hi l
    cases l using Fin.cases with
    | zero => exact hi
    | succ l =>
      have pos : 0 ≤ K.height i ^ C := pow_nonneg (zero_le_two.trans (fit.two_le i)) _
      rw [show w i l.succ = 0 from Fin.cons_succ ..]
      exact ⟨by simp [pos], by simp, by simp [pos]⟩
  · filter_upwards [size] with i hi l q
    cases l using Fin.cases with
    | zero => exact hi true q
    | succ l =>
      simp only [v, walkLog, Fin.cons_succ]
      split
      · exact hi false q
      · rw [norm_zero]
        exact (norm_nonneg _).trans (hi false q)
  · filter_upwards [letters] with i hi l a
    cases l using Fin.cases with
    | zero =>
      cases a
      · simpa [w, v, walkLog, visited_zero, stepVertex] using hi false
      · exact hi true
    | succ l => simp [w]
  · exact off.mono fun i h => walk_fixed order _ _ _ h
  · filter_upwards [close] with i hi l
    change s.Close _ (s.flag (w i l.castSucc) (v i l.castSucc.succ))
      (s.flag (w i l.succ) (v i l.castSucc.succ))
    simp only [w, Fin.cons_succ]
    cases l.castSucc using Fin.cases with
    | zero =>
      simp only [v, walkLog, Fin.cons_zero, Fin.cons_succ, visited_zero,
        Finset.mem_univ, ite_true]
      exact fun a b => (dist_comm _ _).trans_le (hi a b)
    | succ l =>
      rw [Fin.cons_succ]
      exact fun a b => (dist_self _).trans_le (Real.exp_pos _).le

/-- Only the ramp code and its two endpoints need estimates. At the
junction use the zero-code flag at the deep point before the ramp code.
All other junctions have identical flags. -/
theorem calendar_walk {s : Shape} {n : ℕ} (order : Fin n ≃ s.Q)
    (C : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ E : ℕ, ∀ [Schanuel.StateSpace.Facts] {ι : Type} {B : ScaledFamily ι}
      {K S : LogScale B.U} {N R : ℕ} {η M L : ℝ} (F : Measurement B K S N R η),
      MatrixModels.Fits B K N R → 10 * E + 10 * s.R ≤ N → 0 ≤ M →
      ∀ (c : ι → s.Code) (j : ι → s.Q) (u : ι → Bool → s.Q → ℂ),
      (∀ᶠ i in B.U, s.CodeBounds (c i) (K.height i ^ C)) →
      (∀ᶠ i in B.U, ∀ t q, ‖u i t q‖ ≤ L * K.height i ^ 4) →
      (∀ᶠ i in B.U, ∀ t, ∀ d ∈ s.support (c i), ‖spin (dot d (u i t))‖ ≤ 1 / 2) →
      (∀ᶠ i in B.U, EqOutside (j i) (u i false) (u i true)) →
      ∀ {r : ℝ}, 1 < r →
      (∀ᶠ i in B.U, s.Close (K.height i ^ r)
        (s.flag 0 (u i false)) (s.flag (c i) (u i false))) →
      let w := fun i => Fin.cons (α := fun _ => s.Code) (c i) (fun _ : Fin n => 0)
      let axis := fun i => Fin.cons (α := fun _ => s.Q) (j i) order
      let v := fun i => walkLog order (u i false) (u i true)
      ∀ᶠ i in B.U, PaidCalendarPath (K.height i) ε M (w i) (axis i) (v i)
        (calendarVertices F E w v i) := by
  obtain ⟨E, _, walk⟩ := calendar_walk_of_rate order C he
  refine ⟨E, ?_⟩
  intro _ ι B K S N R η M L F fit room hm c j u code size letters off r hr close
  refine (walk F fit room hm c j u code size letters off (H := fun i => K.height i ^ r) ?_
    close).mono fun _ steps => paid_path_of_steps steps
  refine ((tendsto_rpow_atTop (sub_pos.mpr hr)).comp K.grows).congr' (.of_forall fun i => ?_)
  exact Real.rpow_sub_one (zero_lt_two.trans_le (fit.two_le i)).ne' _

end

end SectionConjecture.LogBound.PriceChange
