import SectionConjecture.LogBound.PriceChange.CalendarShutter
import SectionConjecture.LogBound.PriceChange.PhysicalWalk
import SectionConjecture.LogBound.PriceChange.SwitchFlags

/-!
# The two shutter steps on the physical table

Trwindow 335–351 and pojunction 174–189. Use the representative of
the ordinary walk at the first switch. At the second switch keep the
first added columns. All three vertices use the same measurement.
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

/-- Three codes and logarithms of one table. Prescribe the common
values only at the first point, as the other steps only move the
shutter. The analytic estimate allows any last shutter value. -/
def OnShutter (c k : ℝ) (w : Option Bool → Shape.Code S₀)
    (u : Option Bool → output V → ℂ) : Prop :=
  ∃ (K : Type) (_ : Field K) (ι : F →+* K) (b : Polynomials V q.β R)
    (v : Fin h → V.α) (a m : ℕ)
    (E : (FixedColumns.equations V T R).α → MvPolynomial V.α K) (x : V.α → PowerSeries F)
    (A : Table ι q b T W d hR sel v anchor a B m c k E x) (e : F →ₐ[ℚ] ℂ),
    w = A.physical.stage ∧
    spin (u none (.inl (.inr ()))) = e q.β ∧
    Base (multiplier p ⌊ramp B k⌋₊ ^ m) (code B true R R k).H (spin ∘ u none) ∧
    spin (u none (.inr 4)) = 2 ∧
    spin (u (some false) (.inr 4)) = 1 + e θ - spin (u none (.inr 0)) ∧
    ∀ t, EqOutside (.inr 4) (u none) (u t)

/-- The first of the three codes is precisely a shared ramp code. -/
theorem OnShutter.ramp_code {c k : ℝ} {w : Option Bool → Shape.Code S₀}
    {u : Option Bool → output V → ℂ} (ht : OnShutter q B c k w u) :
    IsRampCode q B c k (w none) := by
  obtain ⟨K, _, ι, b, v, a, m, E, x, A, _, rfl, _⟩ := ht
  exact ⟨K, inferInstance, ι, b, v, a, m, E, x, A, rfl⟩

/-- Estimates for the two changes at the original and the middle
shutter value. The ramp and the basis are checked only at the first
point. No estimate here uses the number of copies of the input rows. -/
theorem eventually_shutter_inputs (c L : ℝ) {C ε : ℝ} (hC : 1 ≤ C) (hε : 0 < ε)
    (gap : ε < B.lower / 5) :
    ∀ᶠ k : ℝ in atTop, ∀ {α s : ℝ}, B.admits α s →
      ∀ {w : Option Bool → Shape.Code S₀} {u : Option Bool → output V → ℂ},
      OnShutter q B c k w u →
      (∀ t j, ‖u t j‖ ≤ L * k ^ 4) →
      (∀ t j, j ≠ .inr 2 → ‖spin (u t j)‖ ≤ exp (PhysicalTape.slotBudget V B k C true j)) →
      ‖spin (u none (.inr 2))‖ ≤ exp (-(k ^ s)) →
      (∀ t, Shape.CodeBounds S₀ (w t) (k ^ scalarCodeDegree V R)) ∧
      (∀ r t, ∀ a ∈ Shape.support S₀ (w r), ‖spin (dot a (u t))‖ ≤ 1 / 2) ∧
      Shape.Close S₀ (k ^ (1 + ε)) (Shape.flag S₀ (w none) (u none))
        (Shape.flag S₀ (w (some false)) (u none)) ∧
      Shape.Close S₀ (k ^ (1 + ε)) (Shape.flag S₀ (w (some false)) (u (some false)))
        (Shape.flag S₀ (w (some true)) (u (some false))) := by
  filter_upwards [eventually_physical_codes q hR B c, eventually_physical_letters q hR B c hC,
    eventually_switch_flags q hR B c L hC hε gap T W d sel anchor]
    with k codes small cmp α s adm w u table height slots ramp
  obtain ⟨K, _, ι, b, v, a, m, E, x, A, e, rfl, he, base, start, middle, off⟩ := table
  have same (t) (j : Fin 6) (hj : j ≠ 4) :
      spin (u t (.inr j)) = spin (u none (.inr j)) :=
    congrArg spin (off t _ (fun h => hj (Sum.inr.inj h))).symm
  have low (t) : ‖spin (u t (.inr 2))‖ ≤ exp (-(k ^ s)) := by
    rw [same t 2 (by decide)]
    exact ramp
  have change (t) := cmp adm A e (u t) (spin ∘ u t) rfl
    (by rw [Function.comp_apply, ← he, off t _ (by simp)]) (by
      refine ⟨?_, spin_ne _, ?_, ?_, base.positive⟩
      · rw [Function.comp_apply, same t 1 (by decide)]
        exact base.binary
      · rw [Function.comp_apply, same t 3 (by decide)]
        exact base.denominator
      · rw [Function.comp_apply, same t 5 (by decide)]
        exact base.factorial) (height t) (slots t) (low t)
  refine ⟨?_, ?_, (change none).1 start, (change (some false)).2 ?_⟩
  · intro t
    cases t with
    | none => exact (codes adm A).1
    | some side => exact (codes adm A).2 side
  · intro r t l hl
    have ball := small adm A (u t) le_rfl (slots t) (low t)
    cases r with
    | none => exact (ball.1 l hl).trans (min_le_left _ _)
    | some side => exact (ball.2 side l hl).trans (min_le_left _ _)
  · simp only [Function.comp_apply, same (some false) 0 (by decide)]
    exact middle

/-- The measured shutter path continues the ordinary walk, with no
new choice of measurement exponent or of representative at its source.
The intermediate state is also fixed for both adjacent gates. -/
theorem calendar_physical_shutters [Schanuel.StateSpace.Facts] {ι : Type}
    {G : ScaledFamily ι} {K S : LogScale G.U} {N r E : ℕ} {η M L c C ε : ℝ}
    (P : Measurement G K S N r η) (fit : MatrixModels.Fits G K N r)
    (control : CalendarControl S₀ (scalarCodeDegree V R) E ε)
    (room : 10 * E + 10 * (Shape.R S₀) ≤ N) (hm : 0 ≤ M) (hC : 1 ≤ C)
    (w : ι → Option Bool → Shape.Code S₀) (u : ι → Option Bool → output V → ℂ)
    (table : ∀ᶠ i in G.U, OnShutter q B c (K.height i) (w i) (u i))
    (size : ∀ᶠ i in G.U, ∀ t j, ‖u i t j‖ ≤ L * K.height i ^ 4)
    (slots : ∀ᶠ i in G.U, ∀ t j, j ≠ .inr 2 → ‖spin (u i t j)‖ ≤
      exp (PhysicalTape.slotBudget V B (K.height i) C true j))
    (working : ∀ᶠ i in G.U, ∃ α s, B.admits α s ∧
      ‖spin (u i none (.inr 2))‖ ≤ exp (-(K.height i ^ s))) :
    let read := fun t => calendarFlag (s := S₀) P E (fun i => w i t) (fun i => u i t)
    ∀ᶠ i in G.U,
      PaidCalendarStep (s := S₀) (K.height i) ε M (w i (some false)) (.inr 4)
        (legEnds (u i none) (u i (some false))) (legEnds (read none i) (read (some false) i)) ∧
      PaidCalendarStep (s := S₀) (K.height i) ε M (w i (some true)) (.inr 4)
        (legEnds (u i (some false)) (u i (some true)))
        (legEnds (read (some false) i) (read (some true) i)) := by
  let δ := B.lower / 10
  have pos : 0 < B.lower := by
    unfold Band.lower Band.upper
    linarith only [B.gamma.1]
  have small : 0 < δ := div_pos pos (by norm_num)
  have gap : δ < B.lower / 5 := by unfold δ; linarith
  have prep := K.grows.eventually (eventually_shutter_inputs (T := T) (W := W) (d := d)
    (hR := hR) (sel := sel) (anchor := anchor) q B c L hC small gap)
  have ready := (prep.and (table.and (size.and (slots.and working)))).mono
    (q := fun i =>
      (∀ t, Shape.CodeBounds S₀ (w i t) (K.height i ^ scalarCodeDegree V R)) ∧
      (∀ a b, ∀ m ∈ Shape.support S₀ (w i a), ‖spin (dot m (u i b))‖ ≤ 1 / 2) ∧
      Shape.Close S₀ (K.height i ^ (1 + δ)) (Shape.flag S₀ (w i none) (u i none))
        (Shape.flag S₀ (w i (some false)) (u i none)) ∧
      Shape.Close S₀ (K.height i ^ (1 + δ))
        (Shape.flag S₀ (w i (some false)) (u i (some false)))
        (Shape.flag S₀ (w i (some true)) (u i (some false))))
    fun i ⟨pay, A, heights, bounds, _, _, adm, tiny⟩ => pay adm A heights bounds tiny
  have grow : Tendsto (fun i => K.height i ^ (1 + δ) / K.height i) G.U atTop := by
    refine ((tendsto_rpow_atTop small).comp K.grows).congr' (.of_forall fun i => ?_)
    change K.height i ^ δ = K.height i ^ (1 + δ) / K.height i
    rw [← Real.rpow_sub_one (zero_lt_two.trans_le (fit.two_le i)).ne',
      add_comm, add_sub_cancel_right]
  have off : ∀ᶠ i in G.U, ∀ a b, EqOutside (.inr 4) (u i a) (u i b) := by
    filter_upwards [table] with i hi a b j hj
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, fixed⟩ := hi
    exact (fixed a j hj).symm.trans (fixed b j hj)
  have codes (a) := ready.mono fun _ h => h.1 a
  have height (a) := size.mono fun _ h => h a
  have letters (a b) := ready.mono fun _ h => h.2.1 a b
  have fixed (a b) := off.mono fun _ h => h a b
  let one := some false
  let two := some true
  have first := control.change_code P fit room hm (fun _ => .inr 4)
    (codes none) (codes one) (height none) (height one) (letters none none)
    (letters one none) (letters one one) (fixed none one) grow (ready.mono fun _ h => h.2.2.1)
  have last := control.change_code P fit room hm (fun _ => .inr 4)
    (codes one) (codes two) (height one) (height two) (letters one one)
    (letters two one) (letters two two) (fixed one two) grow (ready.mono fun _ h => h.2.2.2)
  exact first.and last

/-- Give every step an equal portion of the total tolerance, including
the two additional steps on the arc. -/
theorem ordinary_add_shutters (n : ℕ) (ε : ℝ) :
    let δ := ε / ((n + 3 : ℕ) : ℝ)
    δ * ((n + 1 : ℕ) : ℝ) + 2 * δ = ε := by
  intro δ
  rw [mul_comm 2, ← mul_add, show ((n + 1 : ℕ) : ℝ) + 2 = ((n + 3 : ℕ) : ℝ) by
    push_cast; ring]
  exact div_mul_cancel₀ _ (by positivity)

/-- The ordinary and shutter paths of trwindow 316–351 on a single
choice of representatives. The ordinary walk and the full walk through
both shutters are uniform in the deep starting value. The two shutter
steps alone are paid independently of that value. -/
theorem calendar_physical_route {n : ℕ} (order : Fin n ≃ output V) {ε : ℝ} (he : 0 < ε) :
    let δ := ε / ((n + 3 : ℕ) : ℝ)
    ∃ E : ℕ, ∀ [Schanuel.StateSpace.Facts] {ι : Type} {G : ScaledFamily ι}
      {K S : LogScale G.U} {N r : ℕ} {η M L c C : ℝ} (P : Measurement G K S N r η),
      MatrixModels.Fits G K N r → 10 * E + 10 * (Shape.R S₀) ≤ N →
      0 ≤ M → 1 ≤ L → 1 ≤ C →
      ∀ (w : ι → Option Bool → Shape.Code S₀) (u : ι → Option Bool → output V → ℂ),
      (∀ᶠ i in G.U, OnShutter q B c (K.height i) (w i) (u i)) →
      (∀ᶠ i in G.U, ∀ t j, ‖u i t j‖ ≤ L * K.height i ^ 4) →
      (∀ᶠ i in G.U, ∀ t j, j ≠ .inr 2 → ‖spin (u i t j)‖ ≤
        exp (PhysicalTape.slotBudget V B (K.height i) C true j)) →
      (∀ᶠ i in G.U, ∃ α s, B.admits α s ∧ ‖spin (u i none (.inr 2))‖ ≤ exp (-(K.height i ^ s))) →
      let read := fun t => calendarFlag (s := S₀) P E (fun i => w i t) (fun i => u i t)
      ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ i in G.U, D ≤ K.height i ∧
        (∀ z : ℂ, exp (-(K.height i ^ 2)) ≤ ‖z‖ → ‖z‖ ≤ exp (-(D * K.height i)) →
          MeasuredRoute (s := S₀) order P E ε M w (.inr 2) (.inr 4) u i
            (deepLog (.inr 2) (u i none) z)) ∧
        PaidCalendarPath (s := S₀) (n := 1) (K.height i) (2 * δ) M
          ![w i (some true), w i (some false)] (fun _ => .inr 4)
          (twoLegs (u i none) (u i (some false)) (u i (some true)))
          (twoLegs (read none i) (read (some false) i) (read (some true) i)) := by
  intro δ
  have pos : 0 < δ := div_pos he (by positivity)
  have pay : 0 < δ * ((n + 1 : ℕ) : ℝ) := by positivity
  obtain ⟨E, control, walk⟩ := calendar_physical_walk q (T := T) (W := W) (d := d)
    (hR := hR) (sel := sel) (anchor := anchor) B order pay
  rw [mul_div_cancel_right₀ _ (by positivity)] at control
  refine ⟨E, ?_⟩
  intro _ ι G K S N r η M L c C P fit room hm hL hC w u table size slots working read
  have shutters := calendar_physical_shutters q B P fit control room hm hC w u
    table size slots working
  obtain ⟨D, large, prefixPay⟩ := walk P fit room hm hL hC (fun i => w i none) (fun i => u i none)
    (table.mono fun _ h => OnShutter.ramp_code q B h) (size.mono fun _ h => h none)
    (slots.mono fun _ h => h none) working
  refine ⟨D, large, ?_⟩
  filter_upwards [prefixPay, shutters] with i hi h
  refine ⟨hi.1, ?_, paid_two_legs h.1 h.2⟩
  intro z lo up
  exact measuredRoute_of_steps (s := S₀) order P w (.inr 2) (.inr 4) u i _
    (hi.2 z lo up) h.1 h.2

end SectionConjecture.LogBound.Coding.SmallColumns
