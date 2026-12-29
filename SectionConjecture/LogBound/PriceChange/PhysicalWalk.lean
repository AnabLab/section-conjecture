import SectionConjecture.LogBound.PriceChange.DeepWalk
import SectionConjecture.LogBound.PriceChange.PhysicalCodes

/-!
# The measured ordinary walk on the physical ramp

Trwindow 316–335 and fxgrid 33–38, 67–76. Keep all non-ramp logarithms
fixed. The logarithm of the deep parameter can be chosen after the
uniform threshold for the measured walk, without changing either
measured endpoint.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.Coding.SmallColumns

open Filter Real Scales PriceBounds JointPlan.Centres FactorialColumns
open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters
open OutputJets Components Polynomials Brackets MovingGates.Radial Arith PeriodBounds
open RegisterMatch MarkedWindows MvPolynomial Polylogarithm PolyAction
open Schanuel MovingFlags Growth PriceChange
open scoped Classical

/-- Change just the ramp coordinate, using the small determination of
the logarithm at the selected nonzero value. -/
def deepLog {Q : Type} [DecidableEq Q] (j : Q) (u : Q → ℂ) (z : ℂ) : Q → ℂ :=
  Function.update u j (Complex.log z / tatePeriod)

/-- A deep parameter with negative log modulus at most the square of
the height fits the same polynomial bound as the working endpoint. -/
theorem deepLog_bounds {Q : Type} [DecidableEq Q] (j : Q) {u : Q → ℂ} {z : ℂ}
    {L k : ℝ} (hk : 2 ≤ k) (hL : 1 ≤ L) (size : ∀ q, ‖u q‖ ≤ L * k ^ 4)
    (lo : exp (-(k ^ 2)) ≤ ‖z‖) (hi : ‖z‖ ≤ 1) :
    EqOutside j (deepLog j u z) u ∧ spin (deepLog j u z j) = z ∧
      ∀ q, ‖deepLog j u z q‖ ≤ L * k ^ 4 := by
  have pos := (exp_pos _).trans_le lo
  have off : EqOutside j (deepLog j u z) u :=
    fun q hq => Function.update_of_ne hq _ _
  have ramp : deepLog j u z j = Complex.log z / tatePeriod := Function.update_self ..
  refine ⟨off, by rw [ramp, spin_log (norm_pos_iff.mp pos)], ?_⟩
  intro q
  by_cases h : q = j
  · rw [h, ramp]
    have lower := (le_log_iff_exp_le pos).mpr lo
    have upper := log_nonpos pos.le hi
    have sq : 4 ≤ k ^ 2 := by nlinarith
    refine (Shape.norm_div_tau _).trans ((Complex.norm_le_abs_re_add_abs_im _).trans ?_)
    rw [Complex.log_re, Complex.log_im, abs_of_nonpos upper]
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hL)
    nlinarith only [lower, Complex.abs_arg_le_pi z, Real.pi_lt_four, sq,
      mul_nonneg (sub_nonneg.mpr sq) (sq_nonneg k)]
  · rw [off q h]
    exact size q

variable {F : Type} [Field F] [NumberField F] {V : FI} {θ : F} {p : Nat.Primes}
  {R h : ℕ} (q : Pair V p θ R) {T W : FI} {d : ℕ} {hR : 1 < R}
  {sel : Fin h → V.α} {anchor : Fin h} (B : Band)

local notation "S₀" => RegisterMatch.Layout.shape
  (Parameters.layout (parameters V T W hR sel anchor) (Request h d))

/-- The shared code of a physical table, with a fixed layout. The
witnesses, including the coefficient field, can vary with the index. -/
def IsRampCode (c k : ℝ) (w : Shape.Code S₀) : Prop :=
  ∃ (K : Type) (_ : Field K) (ι : F →+* K) (b : Polynomials V q.β R)
    (v : Fin h → V.α) (a m : ℕ)
    (E : (FixedColumns.equations V T R).α → MvPolynomial V.α K) (x : V.α → PowerSeries F)
    (A : Table ι q b T W d hR sel v anchor a B m c k E x),
    w = A.physical.commonCode

/-- The table bounds govern the whole ramp. Only a bound on the
other slots at the working endpoint is needed. -/
theorem eventually_ramp_inputs (c : ℝ) {C : ℝ} (hC : 1 ≤ C) :
    ∀ᶠ k : ℝ in atTop, ∀ {α s : ℝ}, B.admits α s →
      ∀ {w : Shape.Code S₀}, IsRampCode q B c k w →
      ∀ {u : output V → ℂ},
      (∀ j, j ≠ .inr 2 → ‖spin (u j)‖ ≤ exp (PhysicalTape.slotBudget V B k C true j)) →
      ‖spin (u (.inr 2))‖ ≤ exp (-(k ^ s)) →
      Shape.CodeBounds S₀ w (k ^ scalarCodeDegree V R) ∧
        (∀ a ∈ Shape.support S₀ w, ‖spin (dot a u)‖ ≤ 1 / 2) ∧
        ∀ {D : ℝ}, 1 ≤ D → ∀ {z : ℂ}, exp (-(k ^ 2)) ≤ ‖z‖ → ‖z‖ ≤ exp (-(D * k)) →
          ∀ a ∈ Shape.support S₀ w,
          ‖spin (dot a (deepLog (.inr 2) u z))‖ ≤ exp (-(D * k / 2)) := by
  filter_upwards [eventually_physical_codes q hR B c, eventually_physical_letters q hR B c hC,
    eventually_ge_atTop (2 : ℝ)] with k codes small hk α s adm w table u slots working
  obtain ⟨K, _, ι, b, v, a, m, E, x, A, rfl⟩ := table
  have work := (small adm A u le_rfl slots working).1
  refine ⟨(codes adm A).1, fun a ha => (work a ha).trans (min_le_left _ _), ?_⟩
  intro D hD z lo hi
  have one : 1 ≤ k := by linarith only [hk]
  have depth : k ^ s ≤ D * k := by
    obtain ⟨_, hs, lt, endlt⟩ := (B.margins adm).1
    refine le_trans ?_ (le_mul_of_one_le_left (zero_le_one.trans one) hD)
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le one (hs.trans (lt.trans endlt).le)
  have hz : z ≠ 0 := norm_pos_iff.mp ((exp_pos _).trans_le lo)
  have atDeep := (small adm A (deepLog (.inr 2) u z) depth
    (fun j hj => by rw [deepLog, Function.update_of_ne hj]; exact slots j hj)
    (by rw [deepLog, Function.update_self, spin_log hz]; exact hi)).1
  exact fun a ha => (atDeep a ha).trans (min_le_right _ _)

/-- The measured ordinary walk on the actual physical code (trwindow
316–335). After fixing a working endpoint and a common slot budget,
any sufficiently deep ramp value of negative log modulus at most
`k²` works, without changing either measured end representative. -/
theorem calendar_physical_walk {n : ℕ} (order : Fin n ≃ output V) {ε : ℝ} (he : 0 < ε) :
    ∃ E : ℕ, CalendarControl S₀ (scalarCodeDegree V R) E (ε / ((n + 1 : ℕ) : ℝ)) ∧
      ∀ [Schanuel.StateSpace.Facts] {ι : Type} {G : ScaledFamily ι}
      {K S : LogScale G.U} {N r : ℕ} {η M L c C : ℝ} (P : Measurement G K S N r η),
      MatrixModels.Fits G K N r → 10 * E + 10 * (Shape.R S₀) ≤ N →
      0 ≤ M → 1 ≤ L → 1 ≤ C →
      ∀ (w : ι → Shape.Code S₀) (u : ι → output V → ℂ),
      (∀ᶠ i in G.U, IsRampCode q B c (K.height i) (w i)) →
      (∀ᶠ i in G.U, ∀ j, ‖u i j‖ ≤ L * K.height i ^ 4) →
      (∀ᶠ i in G.U, ∀ j, j ≠ .inr 2 → ‖spin (u i j)‖ ≤
        exp (PhysicalTape.slotBudget V B (K.height i) C true j)) →
      (∀ᶠ i in G.U, ∃ α s, B.admits α s ∧ ‖spin (u i (.inr 2))‖ ≤ exp (-(K.height i ^ s))) →
      ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ i in G.U, D ≤ K.height i ∧ ∀ z : ℂ,
        exp (-(K.height i ^ 2)) ≤ ‖z‖ → ‖z‖ ≤ exp (-(D * K.height i)) →
        MeasuredWalk (s := S₀) order P E ε M w (fun _ => .inr 2) u i
          (deepLog (.inr 2) (u i) z) := by
  obtain ⟨E, control, walk⟩ :=
    calendar_walk_of_depth (s := S₀) order (scalarCodeDegree V R) he
  refine ⟨E, control, ?_⟩
  intro _ ι G K S N r η M L c C P fit room hm hL hC w u table size slots working
  have inputs := K.grows.eventually (eventually_ramp_inputs (T := T) (W := W) (d := d)
    (hR := hR) (sel := sel) (anchor := anchor) q B c hC)
  have both := (inputs.and (table.and (slots.and working))).mono
    (q := fun i =>
      Shape.CodeBounds S₀ (w i) (K.height i ^ scalarCodeDegree V R) ∧
        (∀ a ∈ Shape.support S₀ (w i), ‖spin (dot a (u i))‖ ≤ 1 / 2) ∧
        ∀ {D : ℝ}, 1 ≤ D → ∀ {z : ℂ}, exp (-(K.height i ^ 2)) ≤ ‖z‖ →
          ‖z‖ ≤ exp (-(D * K.height i)) → ∀ a ∈ Shape.support S₀ (w i),
          ‖spin (dot a (deepLog (.inr 2) (u i) z))‖ ≤ exp (-(D * K.height i / 2)))
    fun i ⟨pay, A, bounds, _, _, adm, small⟩ => pay adm A bounds small
  obtain ⟨D, _, good⟩ := walk P fit room hm w (fun _ => .inr 2) u
    (both.mono fun _ h => h.1) size (both.mono fun _ h => h.2.1)
  let A := max 1 D
  have one : 1 ≤ A := le_max_left _ _
  refine ⟨A, one, ?_⟩
  filter_upwards [good, both, size, K.grows.eventually (eventually_ge_atTop A)]
    with i hi hb hs roomA
  refine ⟨roomA, ?_⟩
  intro z lo upper
  have h0 := mul_nonneg (zero_le_one.trans one) (zero_le_two.trans (fit.two_le i))
  have hz := upper.trans (exp_le_one_iff.mpr (neg_nonpos.mpr h0))
  obtain ⟨off, _, bound⟩ := deepLog_bounds (.inr 2) (fit.two_le i) hL hs lo hz
  exact hi (le_max_right _ _) _ bound (hb.2.2 one lo upper) off

end SectionConjecture.LogBound.Coding.SmallColumns
