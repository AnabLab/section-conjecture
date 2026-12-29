import SectionConjecture.LogBound.PriceChange.DeepWalk

/-!
# Changing scalar codes at a measured shutter

Trwindow 335–351 and pojunction 178–189. Measure the first point
with the old code, and make the step with the new one. Use the same
measurement exponent as in the ordinary walk.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PriceChange

open Filter OAI.NumberTheory.Transcendence
open Schanuel MovingFlags Growth PeriodBounds
open PadicSchanuel Polylogarithm Polylogarithm.Shape FourierFrames
open ScalarSteps

attribute [local instance] binaryDigit registerAlphabet

/-- An ordered pair of endpoints with the source at false. -/
def legEnds {X : Type*} (x y : X) (b : Bool) : X := if b then y else x

private theorem fixed_legEnds {Q : Type} {x y : Q → ℂ} {j : Q} (h : EqOutside j x y)
    (a b : Bool) : EqOutside j (legEnds x y a) (legEnds x y b) := by
  cases a <;> cases b
  · exact EqOutside.rfl _ _
  · exact h
  · exact fun i hi => (h i hi).symm
  · exact EqOutside.rfl _ _

section

variable {s : Shape} {C E : ℕ} {ε : ℝ} [Schanuel.StateSpace.Facts] {ι : Type}
    {B : ScaledFamily ι} {K S : LogScale B.U} {N R : ℕ} {η M L : ℝ}
    (F : Measurement B K S N R η)

/-- Use a new code for the step without replacing the state chosen at
the end of the preceding leg. Only the comparison at the first point
needs both codes. -/
theorem CalendarControl.change_code (control : CalendarControl s C E ε)
    (fit : MatrixModels.Fits B K N R) (room : 10 * E + 10 * s.R ≤ N) (hm : 0 ≤ M)
    {c d : ι → s.Code} (j : ι → s.Q) {u v : ι → s.Q → ℂ}
    (old : ∀ᶠ i in B.U, s.CodeBounds (c i) (K.height i ^ C))
    (fresh : ∀ᶠ i in B.U, s.CodeBounds (d i) (K.height i ^ C))
    (hu : ∀ᶠ i in B.U, ∀ q, ‖u i q‖ ≤ L * K.height i ^ 4)
    (hv : ∀ᶠ i in B.U, ∀ q, ‖v i q‖ ≤ L * K.height i ^ 4)
    (old_u : ∀ᶠ i in B.U, ∀ m ∈ s.support (c i), ‖spin (dot m (u i))‖ ≤ 1 / 2)
    (new_u : ∀ᶠ i in B.U, ∀ m ∈ s.support (d i), ‖spin (dot m (u i))‖ ≤ 1 / 2)
    (new_v : ∀ᶠ i in B.U, ∀ m ∈ s.support (d i), ‖spin (dot m (v i))‖ ≤ 1 / 2)
    (off : ∀ᶠ i in B.U, EqOutside (j i) (u i) (v i))
    {H : ι → ℝ} (grow : Tendsto (fun i => H i / K.height i) B.U atTop)
    (close : ∀ᶠ i in B.U, s.Close (H i) (s.flag (c i) (u i)) (s.flag (d i) (u i))) :
    ∀ᶠ i in B.U, PaidCalendarStep (K.height i) ε M (d i) (j i) (legEnds (u i) (v i))
      (legEnds (calendarFlag F E c u i) (calendarFlag F E d v i)) := by
  obtain ⟨ρ, hr, step⟩ := control
  have source := step F fit room hm c j (fun i _ => u i) old
    (hu.mono fun _ h _ => h) (old_u.mono fun _ h _ => h)
    (.of_forall fun _ _ _ => EqOutside.rfl _ _)
  have pay := step F fit room hm d j (fun i => legEnds (u i) (v i)) fresh
    ((hu.and hv).mono fun _ h a => by cases a; exact h.1; exact h.2)
    ((new_u.and new_v).mono fun _ h a => by cases a; exact h.1; exact h.2)
    (off.mono fun _ h => fixed_legEnds h)
  have eq := calendar_junction F hr (fun i => zero_lt_two.trans_le (fit.two_le i)) room
    (c := c) (d := d) (u := u) (source.mono fun _ h => h.2 false)
    (pay.mono fun _ h => h.2 false) grow close
  rw [eq]
  filter_upwards [pay] with i hi
  rw [show legEnds (calendarFlag F E d u i) (calendarFlag F E d v i) =
      fun a => calendarFlag F E d (fun t => legEnds (u t) (v t) a) i by
    funext a
    cases a <;> rfl]
  exact hi.1

end

private theorem cons_front {n : ℕ} {X : Type*} (t : X) (r : Fin (n + 2) → X) :
    Fin.cons (α := fun _ => X) t r ∘ stepVertex 0 = legEnds (r 0) t := by
  funext a
  cases a <;> rfl

private theorem cons_tail {n : ℕ} {X : Type*} (l : Fin (n + 1)) (t : X) (r : Fin (n + 2) → X) :
    Fin.cons (α := fun _ => X) t r ∘ stepVertex l.succ = r ∘ stepVertex l := by
  funext a
  cases a <;> rfl

/-- Attach one more step at the target. Numbering starts at the new
target, so each old step and both of its vertices move up by one. -/
theorem CalendarSteps.cons {s : Shape} {k δ M : ℝ} {a : Schanuel.StateSpace} {b n : ℕ}
    {w : Fin (n + 1) → s.Code} {j : Fin (n + 1) → s.Q}
    {u : Fin (n + 2) → s.Q → ℂ} {x : Fin (n + 2) → a (ComplexDigits b s.Wire)}
    {c : s.Code} {q : s.Q} {v : s.Q → ℂ} {y : a (ComplexDigits b s.Wire)}
    (steps : CalendarSteps k δ M w j u x)
    (last : PaidCalendarStep k δ M c q (legEnds (u 0) v) (legEnds (x 0) y)) :
    CalendarSteps (n := n + 1) k δ M (Fin.cons c w) (Fin.cons q j)
      (Fin.cons v u) (Fin.cons y x) := by
  intro l
  cases l using Fin.cases with
  | zero =>
    rw [cons_front, cons_front]
    exact last
  | succ l =>
    rw [cons_tail, cons_tail]
    exact steps l

/-- Three vertices in the order used for a two-step path. Vertex zero
is the final target, and vertex two is the original source. -/
def twoLegs {X : Type*} (x y z : X) : Fin 3 → X := ![z, y, x]

private theorem twoLegs_second {X : Type*} (x y z : X) :
    twoLegs x y z ∘ stepVertex 0 = legEnds y z := by
  funext a
  cases a <;> rfl

private theorem twoLegs_first {X : Type*} (x y z : X) :
    twoLegs x y z ∘ stepVertex 1 = legEnds x y := by
  funext a
  cases a <;> rfl

/-- Compose two shutter steps using exactly one representative at
the intermediate vertex. The total tolerance is twice the step price. -/
theorem paid_two_legs {s : Shape} {k ε M : ℝ} {a : Schanuel.StateSpace} {b : ℕ} {j : s.Q}
    {c d : s.Code} {u v w : s.Q → ℂ}
    {x y z : a (ComplexDigits b s.Wire)}
    (first : PaidCalendarStep k ε M c j (legEnds u v) (legEnds x y))
    (last : PaidCalendarStep k ε M d j (legEnds v w) (legEnds y z)) :
    PaidCalendarPath (n := 1) k (2 * ε) M ![d, c] (fun _ => j)
      (twoLegs u v w) (twoLegs x y z) := by
  apply paid_path_of_steps
  intro l
  rw [show 2 * ε / ((1 + 1 : ℕ) : ℝ) = ε by push_cast; ring]
  fin_cases l
  · change PaidCalendarStep k ε M d j (twoLegs u v w ∘ stepVertex 0)
      (twoLegs x y z ∘ stepVertex 0)
    rw [twoLegs_second, twoLegs_second]
    exact last
  · change PaidCalendarStep k ε M c j (twoLegs u v w ∘ stepVertex 1)
      (twoLegs x y z ∘ stepVertex 1)
    rw [twoLegs_first, twoLegs_first]
    exact first

section

open InitialMotions

variable {s : Shape} {n : ℕ} (order : Fin n ≃ s.Q)
  [Schanuel.StateSpace.Facts] {ι : Type} {B : ScaledFamily ι}
  {K S : LogScale B.U} {N R : ℕ} {η : ℝ} (F : Measurement B K S N R η)

/-- The ordinary walk and its two-step extension with the very same
ordinary representatives. Both products on the extended walk use
the full tolerance once, including the two changes at the shutter. -/
def MeasuredRoute (E : ℕ) (ε M : ℝ) (c : ι → Option Bool → s.Code)
    (j q : s.Q) (u : ι → Option Bool → s.Q → ℂ) (i : ι) (d : s.Q → ℂ) : Prop :=
  let w := Fin.cons (α := fun _ => s.Code) (c i none) (fun _ : Fin n => 0)
  let axis := Fin.cons (α := fun _ => s.Q) j order
  let v := walkLog order d (u i none)
  let read := fun t => calendarFlag F E (fun a => c a t) (fun a => u a t) i
  let δ := ε / ((n + 3 : ℕ) : ℝ)
  ∃ x : Fin (n + 2) → (B.arena i).S (ComplexDigits (screen K R i) s.Wire),
    x 0 = read none ∧
    x (Fin.last (n + 1)) = calendarFlag (s := s) F E 0 0 i ∧
    (∀ a, Arena.Caps (A := binaryArena (B.arena i)) 0 1 (x a)) ∧
    (∀ t, Arena.Caps (A := binaryArena (B.arena i)) 0 1 (read t)) ∧
    PaidCalendarPath (A := B.arena i) (K.height i) (δ * ((n + 1 : ℕ) : ℝ)) M w axis v x ∧
    PaidCalendarPath (A := B.arena i) (n := n + 2) (K.height i) ε M
      (Fin.cons (c i (some true)) (Fin.cons (c i (some false)) w))
      (Fin.cons q (Fin.cons q axis))
      (Fin.cons (u i (some true)) (Fin.cons (u i (some false)) v))
      (Fin.cons (read (some true)) (Fin.cons (read (some false)) x))

/-- Attach both shutter steps before using the sum estimate. -/
theorem measuredRoute_of_steps {E : ℕ} {ε M : ℝ} (c : ι → Option Bool → s.Code)
    (j q : s.Q) (u : ι → Option Bool → s.Q → ℂ) (i : ι) (d : s.Q → ℂ) :
    let read := fun t => calendarFlag F E (fun a => c a t) (fun a => u a t) i
    let δ := ε / ((n + 3 : ℕ) : ℝ)
    MeasuredWalk order F E (δ * ((n + 1 : ℕ) : ℝ)) M (fun a => c a none)
      (fun _ => j) (fun a => u a none) i d →
    PaidCalendarStep (K.height i) δ M (c i (some false)) q
      (legEnds (u i none) (u i (some false))) (legEnds (read none) (read (some false))) →
    PaidCalendarStep (K.height i) δ M (c i (some true)) q
      (legEnds (u i (some false)) (u i (some true)))
      (legEnds (read (some false)) (read (some true))) →
    MeasuredRoute order F E ε M c j q u i d := by
  intro read δ walk first last
  obtain ⟨x, ht, hs, cap, paid, steps⟩ := walk
  have bounded (t) : Arena.Caps (A := binaryArena (B.arena i)) 0 1 (read t) :=
    binary_caps (calendarPoint_caps _ _)
  refine ⟨x, ht, hs, cap, bounded, paid, paid_path_of_steps ?_⟩
  rw [mul_div_cancel_right₀ _ (by positivity)] at steps
  change x 0 = read none at ht
  rw [← ht] at first
  exact (steps.cons first).cons last

end

end SectionConjecture.LogBound.PriceChange
