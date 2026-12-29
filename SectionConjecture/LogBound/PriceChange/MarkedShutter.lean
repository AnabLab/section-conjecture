import SectionConjecture.LogBound.PriceChange.ChosenShutter
import SectionConjecture.LogBound.JointPlan.Centres.MeasuredTable

/-!
# Scalar walk inputs from a marked physical table

Trwindow 316–352 and fxgrid 173–179. Use the same marked roots as the
Taylor comparisons. At the arc point keep the final logarithms, while
the ordinary logarithms can come from a different sample.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.Coding.SmallColumns

open Filter Real Scales PriceBounds JointPlan.Centres FactorialColumns
open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters
open OutputJets Components Polynomials Brackets MovingGates.Radial Arith PeriodBounds
open RegisterMatch MarkedWindows MvPolynomial Polylogarithm PolyAction TorusExpansion
open Schanuel MovingFlags Growth PriceChange ScalarSteps
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {V : FI} {θ : F} {p : Nat.Primes}
  {R h : ℕ} (q : Pair V p θ R) {T W : FI} {d : ℕ} {hR : 1 < R}
  {sel : Fin h → V.α} {anchor : Fin h} (B : Band)

variable {K : Type} [Field K] {ι : F →+* K} {b : Polynomials V q.β R}
  {v : Fin h → V.α} {a m : ℕ} {c k : ℝ}
  {E : (FixedColumns.equations V T R).α → MvPolynomial V.α K} {x : V.α → PowerSeries F}
  (A : Table ι q b T W d hR sel v anchor a B m c k E x)
  {L : Type} [Field L] [CharZero L] {N : ℕ} [NeZero N] {β θ' : L}
  (M : ShutterRoots.Marking N (multiplier p ⌊ramp B k⌋₊ ^ m) (code B true R R k) β θ')
  (e : F →ₐ[ℚ] ℂ) (hb : β ≠ 0) (σ : L →+* ℂ) {X : V.α → ℂˣ} {u t : ℂˣ}
  {Y : output V → ℂ}

/-- All three shutter identities for the actual table. The choice at the
terminal point remains unchanged, including the branch at value one. -/
theorem onShutter_of_marking (basis : σ β = e q.β)
    (hy : spin ∘ Y = fun j => (terminalValues true (M.values hb σ X u t) j).val)
    (hm : middleValue (e θ) Y ≠ 0) :
    OnShutter q B c k A.physical.stage (shutterLogs (e θ) Y) := by
  have start := shutterLogs_start (e θ) hy (M.shutter hb σ X u t)
  refine ⟨K, inferInstance, ι, b, v, a, m, E, x, A, e, rfl, ?_, ?_, ?_,
    shutterLogs_middle hm, ?_⟩
  · exact (congrFun start _).trans ((M.basis hb σ X u t).trans basis)
  · rw [start]
    exact M.base hb σ X u t
  · exact (congrFun start _).trans (M.shutter hb σ X u t)
  · intro l j hj
    exact (shutterLogs_fixed _ _ none j hj).trans (shutterLogs_fixed _ _ l j hj).symm

/-- At the shared point only the stationary entries have to be matched
with the ordinary sample. -/
theorem same_constants_of_terminals {X₀ : V.α → ℂˣ} {u₀ t₀ : ℂˣ} {Z : output V → ℂ}
    (hz : spin ∘ Z = fun j => (terminalValues false (M.values hb σ X₀ u₀ t₀) j).val)
    (hy : spin ∘ Y = fun j => (terminalValues true (M.values hb σ X u t) j).val) :
    SameShutterConstants Z (shutterLogs (e θ) Y none) := by
  rw [terminalValues_false] at hz
  have start := shutterLogs_start (e θ) hy (M.shutter hb σ X u t)
  exact sameShutterConstants_of_marking M hb σ (x := X₀) (a := u₀) (t := t₀)
    (y := X) (b := u) (r := t) (congrFun hz) (congrFun start)

/-- The radius and the price can be selected before the scale, the
embedding and either sample. -/
theorem eventually_middle_cost (hθ : 1 + θ ≠ 0) :
    ∀ᶠ C : ℝ in atTop, ∀ (e : F →ₐ[ℚ] ℂ) (t : ℂ),
      t = e θ ∨ ‖t‖ ≤ exp (-C) →
      exp (-C) ≤ ‖1 + e θ - t‖ ∧ ‖1 + e θ - t‖ ≤ exp C := by
  refine eventually_all.mpr fun e => ?_
  have nonzero : 1 + e θ ≠ 0 := by
    rw [← map_one e, ← map_add]
    exact (map_ne_zero e).mpr hθ
  have pos := norm_pos_iff.mpr nonzero
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds (half_pos pos)),
    tendsto_exp_atTop.eventually (eventually_ge_atTop (2 * ‖1 + e θ‖))] with C hC low high
  intro t ht
  change exp (-C) < ‖1 + e θ‖ / 2 at low
  rcases ht with rfl | small
  · rw [add_sub_cancel_right, norm_one]
    exact ⟨exp_le_one_iff.mpr (neg_nonpos.mpr hC), one_le_exp hC⟩
  exact ⟨by linarith [norm_sub_norm_le (1 + e θ) t],
    (norm_sub_le _ _).trans (by linarith)⟩

end SectionConjecture.LogBound.Coding.SmallColumns
