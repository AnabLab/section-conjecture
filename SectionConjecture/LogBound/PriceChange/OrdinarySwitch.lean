import SectionConjecture.LogBound.PriceChange.PhysicalEndpoints
import SectionConjecture.LogBound.ShutterRoots.Endpoint

/-!
# The ordinary and arc samples at the shared shutter

Trwindow 316–352 and fxgrid 173–179. The two samples need not have
the same points, time or ramp. Transfer the first switch calculation
using just the stationary values from the marking on the arc sample.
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

/-- The basis, binary and factorial letters, denominator and initial
shutter agree. The two tuples can use different logarithm branches. -/
def SameShutterConstants {V : FI} (v u : output V → ℂ) : Prop :=
  spin (v (.inl (.inr ()))) = spin (u (.inl (.inr ()))) ∧
    ∀ j : Fin 6, j ≠ 0 → j ≠ 2 → spin (v (.inr j)) = spin (u (.inr j))

/-- The common marked roots give these identities for any two sets of
point roots, ramp roots, time roots and analytic determinations. -/
theorem sameShutterConstants_of_marking {K : Type} [Field K] [CharZero K]
    {N D : ℕ} [NeZero N] {g : EncodingParameters} {β θ : K} {V : FI}
    (m : ShutterRoots.Marking N D g β θ) (hb : β ≠ 0) (σ : K →+* ℂ)
    {x y : V.α → ℂˣ} {a b t r : ℂˣ} {v u : output V → ℂ}
    (hv : ∀ i, spin (v i) = (m.values hb σ x a t i).val)
    (hu : ∀ i, spin (u i) = (m.values hb σ y b r i).val) :
    SameShutterConstants v u := by
  constructor
  · rw [hv, hu]
    rfl
  · intro j h0 h2
    rw [hv, hu]
    fin_cases j <;> first | rfl | contradiction

variable {F : Type} [Field F] [NumberField F] {V : FI} {θ : F} {p : Nat.Primes}
  {R h : ℕ} (q : Pair V p θ R) {T W : FI} {d : ℕ} {hR : 1 < R}
  {sel : Fin h → V.α} {anchor : Fin h} (B : Band)

local notation "S₀" => RegisterMatch.Layout.shape
  (Parameters.layout (parameters V T W hR sel anchor) (Request h d))

/-- Apply the first switch at the ordinary sample. In particular no
comparison of the ordinary and arc point coordinates is used. -/
theorem eventually_ordinary_switch (c L : ℝ) {C ε : ℝ} (hC : 1 ≤ C) (hε : 0 < ε)
    (gap : ε < B.lower / 5) :
    ∀ᶠ k : ℝ in atTop, ∀ {α s : ℝ}, B.admits α s →
      ∀ {w : Option Bool → Shape.Code S₀} {u : Option Bool → output V → ℂ}
        {v : output V → ℂ}, OnShutter q B c k w u → SameShutterConstants v (u none) →
      (∀ j, ‖v j‖ ≤ L * k ^ 4) →
      (∀ j, j ≠ .inr 2 → ‖spin (v j)‖ ≤ exp (PhysicalTape.slotBudget V B k C true j)) →
      ‖spin (v (.inr 2))‖ ≤ exp (-(k ^ s)) →
      (∀ t, Shape.CodeBounds S₀ (w t) (k ^ scalarCodeDegree V R)) ∧
      (∀ t, ∀ a ∈ Shape.support S₀ (w t), ‖spin (dot a v)‖ ≤ 1 / 2) ∧
      Shape.Close S₀ (k ^ (1 + ε)) (Shape.flag S₀ (w none) v)
        (Shape.flag S₀ (w (some false)) v) := by
  filter_upwards [eventually_physical_codes q hR B c, eventually_physical_letters q hR B c hC,
    eventually_switch_flags q hR B c L hC hε gap T W d sel anchor]
    with k codes small cmp α s adm w u v table fixed size slots ramp
  obtain ⟨K, _, ι, b, _, a, m, E, x, A, e, rfl, he, base, start, _⟩ := table
  have keep (j : Fin 6) (h0 : j ≠ 0) (h2 : j ≠ 2) := fixed.2 j h0 h2
  have change := cmp adm A e v (spin ∘ v) rfl (fixed.1.trans he) (by
    refine ⟨?_, spin_ne _, ?_, ?_, base.positive⟩
    · rw [Function.comp_apply, keep 1 (by decide) (by decide)]
      exact base.binary
    · rw [Function.comp_apply, keep 3 (by decide) (by decide)]
      exact base.denominator
    · rw [Function.comp_apply, keep 5 (by decide) (by decide)]
      exact base.factorial) size slots ramp
  refine ⟨?_, ?_, change.1 ((keep 4 (by decide) (by decide)).trans start)⟩
  · intro t
    cases t with
    | none => exact (codes adm A).1
    | some side => exact (codes adm A).2 side
  · intro t l hl
    have ball := small adm A v le_rfl slots ramp
    cases t with
    | none => exact (ball.1 l hl).trans (min_le_left _ _)
    | some side => exact (ball.2 side l hl).trans (min_le_left _ _)

end SectionConjecture.LogBound.Coding.SmallColumns
