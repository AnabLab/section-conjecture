import SectionConjecture.LogBound.PlaneAnchor.TurnCoordinates
import SectionConjecture.LogBound.PlaneAnchor.ChartPeriods
import SectionConjecture.LogBound.PlaneAnchor.CutCollars

/-!
# A full turn with the exact logarithm used in the crossing integrals

Every sufficiently close point of the face has a uniform neighbourhood
for the whole turn, including variation of the pointed base and of the
free coefficients. The initial sheet is arbitrary.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open Filter Topology
open scoped unitInterval

variable {S G E J : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {p : S} {g : G} {F : Pencil S G} {A : E → Chart S G}
    {B : J → (S × G × ℂ) × ℂ × ℂ → ℂ}
    {u v c : E → ℂ} {U K V : Set (S × G × ℂ)} {r : ℝ}

/-- The closed base loop for a turn about the face. -/
def circleAt (y : S × G × ℂ) : C(I, S × G × ℂ) :=
  ⟨fun t => (y.1, y.2.1, turnParameter y.2.2 t),
    continuous_const.prodMk (continuous_const.prodMk (turnParameter _).continuous)⟩

omit [NormedSpace ℂ S] [NormedSpace ℂ G] in
@[simp] theorem circleAt_zero (y : S × G × ℂ) : circleAt y 0 = y := by simp [circleAt]

omit [NormedSpace ℂ S] [NormedSpace ℂ G] in
@[simp] theorem circleAt_one (y : S × G × ℂ) : circleAt y 1 = y := by simp [circleAt]

namespace Chart.Cuts

variable (H : Cuts F A U K r u v) {y : S × G × ℂ} {e : E}

include H in
/-- The strict inequality in the cut rules out degenerate cylinders on
every logarithmic sheet. -/
theorem neck_of_log (hy : y ∈ K) {L : ℂ}
    (hl : Complex.exp L = y.2.2 * ((A e).h y / (u e * v e))) :
    L.re < 0 ∧ Nonempty ((A e).Cylinder F y (u e) (v e) (neck (u e) (v e) L)) := by
  have hn := mul_ne_zero (H.left e) (H.right e)
  rw [← mul_div_assoc] at hl
  have hL : L.re < 0 := by
    apply Real.exp_lt_one_iff.mp
    rw [← Complex.norm_exp, hl, norm_div, div_lt_one (norm_pos_iff.mpr hn), norm_mul (u e)]
    exact H.small e _ hy
  exact ⟨hL, (H.windows.window e _ (H.sub hy)).smooth (H.below e).le (H.above e).le
    (H.left e) (H.right e) hL (by rw [hl, mul_div_cancel₀ _ hn])⟩

variable (R : ∀ e, Reading (A e) p g B (u e) (v e) (c e))

include H in
/-- Use the exact exponent in the crossing and the selected upper and
lower phases at every time, for all edges and all sheets together. -/
theorem turn_readings [Finite E] (hV : V ∈ 𝓝 (p, g, (0 : ℂ))) (sub : V ⊆ K) :
    ∀ᶠ y in 𝓝 (p, g, (0 : ℂ)), (∀ t, circleAt y t ∈ V) ∧
      ∀ τ, Complex.exp (spin * τ) = y.2.2 → ∀ e, ∃ L : C(I, ℂ),
        (∀ t, L t = spin * (τ + (t : ℂ)) + (R e).log (circleAt y t)) ∧
        L 0 = spin * τ + (R e).log y ∧ L 1 = L 0 + spin ∧
        ∀ t, (L t).re < 0 ∧ Nonempty ((A e).Cylinder F (circleAt y t) (u e) (v e)
          (neck (u e) (v e) (L t))) := by
  have h : ∀ᶠ y in 𝓝 (p, g, (0 : ℂ)), y ∈ V ∧ ∀ e,
      AnalyticAt ℂ (R e).log y ∧ Complex.exp ((R e).log y) = (A e).h y / (u e * v e) :=
    (show ∀ᶠ y in 𝓝 (p, g, (0 : ℂ)), y ∈ V from hV).and (eventually_all.mpr
      fun e => (R e).regular.eventually_analyticAt.and (R e).unit)
  filter_upwards [eventually_whole_turn h] with y hy
  refine ⟨fun t => (hy t).1, fun τ hτ e => ?_⟩
  have hl : Continuous (fun t => (R e).log (circleAt y t)) :=
    continuous_iff_continuousAt.mpr fun t =>
      ((hy t).2 e).1.continuousAt.comp (f := circleAt y) (circleAt y).continuous.continuousAt
  let L : C(I, ℂ) := ⟨fun t => spin * (τ + (t : ℂ)) + (R e).log (circleAt y t),
    Continuous.add (by fun_prop) hl⟩
  refine ⟨L, fun _ => rfl, by simp [L], by simp [L, mul_add, add_right_comm], ?_⟩
  intro t
  apply H.neck_of_log (sub (hy t).1)
  change Complex.exp (spin * (τ + (t : ℂ)) + (R e).log (circleAt y t)) = _
  rw [Complex.exp_add, mul_add, Complex.exp_add, hτ]
  exact congrArg (turnParameter y.2.2 t * ·) ((hy t).2 e).2

end Chart.Cuts
end SectionConjecture.LogBound.PlaneAnchor.Node
