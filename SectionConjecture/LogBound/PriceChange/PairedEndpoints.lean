import SectionConjecture.LogBound.PriceChange.OrdinarySwitch

/-!
# The scalar representatives at two different locations

Trwindow 316–352 and trcal 449–475. The ordinary estimate is used only
at the common location, the arc estimate only at the displaced location.
The stationary marked values and the split origin are shared.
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

local notation "S₀" => RegisterMatch.Layout.shape
  (Parameters.layout (parameters V T W hR sel anchor) (Request h d))

set_option maxHeartbeats 400000 in
/-- Each location supplies just its own Taylor comparison. The first
shutter is evaluated at the ordinary logarithms, independently of the
starting logarithms on the arc. -/
theorem calendar_paired_endpoints [Schanuel.StateSpace.Facts] {ι : Type}
    {G : ScaledFamily ι} {K S : LogScale G.U} {N r E : ℕ} {η L c C ε : ℝ} {a : Bool → ℝ}
    (P : Measurement G K S N r η) (fit : MatrixModels.Fits G K N r)
    (control : CalendarControl S₀ (scalarCodeDegree V R) E ε)
    (room : 10 * E + 10 * (Shape.R S₀) ≤ N) (ha : ∀ b, 0 < a b) (hC : 1 ≤ C)
    (w : ι → Option Bool → Shape.Code S₀) (u : ι → Option Bool → output V → ℂ)
    (table : ∀ᶠ i in G.U, OnShutter q B c (K.height i) (w i) (u i))
    (size : ∀ᶠ i in G.U, ∀ t j, ‖u i t j‖ ≤ L * K.height i ^ 4)
    (slots : ∀ᶠ i in G.U, ∀ t j, j ≠ .inr 2 → ‖spin (u i t j)‖ ≤
      exp (PhysicalTape.slotBudget V B (K.height i) C true j))
    (working : ∀ᶠ i in G.U, ∃ α s, B.admits α s ∧
      ‖spin (u i none (.inr 2))‖ ≤ exp (-(K.height i ^ s)))
    (v : ι → output V → ℂ) (fixed : ∀ᶠ i in G.U, SameShutterConstants (v i) (u i none))
    (height : ∀ᶠ i in G.U, ∀ j, ‖v i j‖ ≤ L * K.height i ^ 4)
    (bounds : ∀ᶠ i in G.U, ∀ j, j ≠ .inr 2 → ‖spin (v i j)‖ ≤
      exp (PhysicalTape.slotBudget V B (K.height i) C true j))
    (low : ∀ᶠ i in G.U, ∃ α s, B.admits α s ∧ ‖spin (v i (.inr 2))‖ ≤ exp (-(K.height i ^ s)))
    (X : ι → Bool → Shape.Lifts S₀ ℂ)
    (first : ∀ᶠ i in G.U, TaylorEndpoint S₀ (K.height i) (a false) (w i (some false))
      (v i) (X i false))
    (last : ∀ᶠ i in G.U, TaylorEndpoint S₀ (K.height i) (a true) (w i (some true))
      (u i (some true)) (X i true)) :
    let read := legEnds (calendarFlag (s := S₀) P E (fun i => w i none) v)
      (calendarFlag (s := S₀) P E (fun i => w i (some true)) (fun i => u i (some true)))
    let final := fun b => scalarModel (s := S₀) P E
      (legEnds v (fun i => u i (some true)) b) (fun i => X i b)
    (calendarFlag (s := S₀) P E 0 0).Represents (scalarOrigin S₀ P E) ∧
      ∀ b, read b = calendarPoint (final b) ∧ (read b).Represents (final b) := by
  intro read final
  let δ := B.lower / 10
  have pos : 0 < B.lower := by
    unfold Band.lower Band.upper
    linarith only [B.gamma.1]
  have small : 0 < δ := div_pos pos (by norm_num)
  have gap : δ < B.lower / 5 := by unfold δ; linarith
  have base := K.grows.eventually (eventually_ordinary_switch (T := T) (W := W) (d := d)
    (hR := hR) (sel := sel) (anchor := anchor) q B c L hC small gap)
  have old := (base.and (table.and (fixed.and (height.and (bounds.and low))))).mono
    (q := fun i =>
      (∀ t, Shape.CodeBounds S₀ (w i t) (K.height i ^ scalarCodeDegree V R)) ∧
      (∀ t, ∀ m ∈ Shape.support S₀ (w i t), ‖spin (dot m (v i))‖ ≤ 1 / 2) ∧
      Shape.Close S₀ (K.height i ^ (1 + δ)) (Shape.flag S₀ (w i none) (v i))
        (Shape.flag S₀ (w i (some false)) (v i)))
    fun _ ⟨pay, A, same, sz, slots, _, _, adm, tiny⟩ => pay adm A same sz slots tiny
  have prep := K.grows.eventually (eventually_shutter_inputs (T := T) (W := W) (d := d)
    (hR := hR) (sel := sel) (anchor := anchor) q B c L hC small gap)
  have arcLetters : ∀ᶠ i in G.U, ∀ m ∈ Shape.support S₀ (w i (some true)),
      ‖spin (dot m (u i (some true)))‖ ≤ 1 / 2 := by
    filter_upwards [prep, table, size, slots, working] with i pay A heights slots h
    obtain ⟨_, _, adm, tiny⟩ := h
    exact (pay adm A heights slots tiny).2.1 (some true) (some true)
  have grow : Tendsto (fun i => K.height i ^ (1 + δ) / K.height i) G.U atTop := by
    refine ((tendsto_rpow_atTop small).comp K.grows).congr' (.of_forall fun i => ?_)
    change K.height i ^ δ = K.height i ^ (1 + δ) / K.height i
    rw [← Real.rpow_sub_one (zero_lt_two.trans_le (fit.two_le i)).ne',
      add_comm, add_sub_cancel_right]
  have codes (x) := old.mono fun _ h => h.1 x
  have letters (x) := old.mono fun _ h => h.2.1 x
  have start := CalendarControl.taylor_of_switch (s := S₀) P control fit room (.inr 4) (ha false)
    (c := fun i => w i none) (d := fun i => w i (some false))
    (v := v) (G := fun i => X i false) (codes none) (codes (some false)) height
    (letters none) (letters (some false)) grow (old.mono fun _ h => h.2.2) first
  have arc := CalendarControl.taylor_endpoints (s := S₀) P control fit room (.inr 4) (ha true)
    (c := fun i => w i (some true)) (v := fun i => u i (some true)) (G := fun i => X i true)
    (codes (some true)) arcLetters last
  refine ⟨start.2.1, ?_⟩
  intro b
  cases b
  · exact ⟨start.1, start.2.2⟩
  · exact ⟨arc.1, arc.2.2⟩

end SectionConjecture.LogBound.Coding.SmallColumns
