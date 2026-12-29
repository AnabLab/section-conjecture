import SectionConjecture.LogBound.LocalSplitting.ActualInputs
import SectionConjecture.LogBound.LocalSplitting.CompactControl
import SectionConjecture.LogBound.TorusExpansion.SampleTime
import SectionConjecture.LogBound.TorusLevels.BeltIssue
import SectionConjecture.LogBound.TraceCharts.ArcInputs
import SectionConjecture.LogBound.TraceCharts.ReceiverSegment

/-!
# The held argument on the common sheet

On the common leg all the inputs are powers of the independent
perturbations. The two held values do not enter these powers. The ideal
argument is zero, so both ends of the polygon read the same centre.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusExpansion

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds MarkedCharts
open LocalSplitting Receiver MovingGates Specialize TraceCharts PriceChange.RoleSlots Filter
open Real (exp)
open scoped Classical

variable {Z : Type} [Fintype Z]

/-- The six input tests of the receiver polygon at the zero target.
Taking the power restores the prescribed depth on every free axis. -/
theorem common_polygon_arguments {J : Type} [Fintype J] {d : Axes J}
    (E : IntermediateField ℚ qbar) (e : J → ℕ+) (slot : Z → J)
    (free : ∀ j, slot j ∈ d.free) (ι : qbar →+* ℂ)
    (weight : J → ℝ) (θ : J → Circle) (σ₀ κ₀ : ℂ) {B r L : ℝ}
    (room : chartDepth Z B 1 < r) (gap : r ≤ L) (depth : ∀ j, L ≤ weight (slot j)) :
    let F := Axes.common E e slot free
    let w := holdSample d σ₀ κ₀ (tint e weight θ)
    Within (Emb.ofCompleted none ι) w F (chartDepth Z B 1) ∧
    0 ≤ exp (-L) ∧ exp (-L) ≤ exp (-r) ∧ exp (-r) < exp (-chartDepth Z B 1) ∧
    (∀ j, ‖eval ι w (F.val j)‖ ≤ exp (-r)) ∧
    ∀ j, ‖eval ι w (F.val j) - (0 : Z → ℂ) j‖ ≤ exp (-L) := by
  intro F w
  have inside : Within (Emb.ofCompleted none ι) w F L := by
    refine common_within (o := Emb.ofCompleted none ι) (z := w) E e slot free ?_
    intro j
    rw [show w (slot j) = tint e weight θ (slot j) from holdSample_free _ _ _ _ _ (free j),
      ← norm_pow, norm_tint_time]
    exact Real.exp_le_exp.mpr (neg_le_neg (depth j))
  exact ⟨inside.lower (room.le.trans gap), (Real.exp_pos _).le,
    Real.exp_le_exp.mpr (neg_le_neg gap), Real.exp_lt_exp.mpr (neg_lt_neg room),
    within_norm ι (inside.lower gap),
    fun j => by simpa only [Pi.zero_apply, sub_zero] using within_norm ι inside j⟩

private theorem common_inverse_room {B κ D : ℝ} (hk : 0 < κ) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (slope : B + 11 + geo (fun _ : Z => 1) (fun _ => 1) ≤ κ) :
    chartDepth Z B 1 < (D + 3) * κ ∧
    2 * inverseRate Z B * exp (-((D + 3) * κ)) ≤ exp (-(D * κ + κ)) := by
  constructor
  · unfold chartDepth
    linarith only [slope, hk, mul_nonneg hD hk.le]
  let g := geo (fun _ : Z => 1) (fun _ => 1)
  have four : (4 : ℝ) ≤ exp 3 := by linarith only [Real.add_one_le_exp 3]
  calc
    _ = 4 * exp (g + chartDepth Z B 1 + -((D + 3) * κ)) := by
      unfold inverseRate g
      rw [Real.exp_add, Real.exp_add, Real.exp_neg (chartDepth Z B 1)]
      simp only [div_eq_mul_inv, inv_inv]
      ring
    _ ≤ exp 3 * exp (g + chartDepth Z B 1 + -((D + 3) * κ)) :=
      mul_le_mul_of_nonneg_right four (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add, Real.exp_le_exp]
      unfold chartDepth g
      linarith only [slope, hB]

/-- Use the issued common slots and the actual cusp depth. The whole
path already meets the paid error bound, including the inverse factor. -/
theorem belt_common_polygon_arguments {κ M B : ℝ} (hk : 0 < κ) (hB : 0 ≤ B)
    (slope : B + 11 + geo (fun _ : Z => 1) (fun _ => 1) ≤ κ)
    {a charge : ℝ} {Δ : Type} [Fintype Δ] {o n r : ℕ} (belt : BeltAxes Δ o n r a charge)
    (s : ℝ) (j₀ : Z ↪ Δ) (ξ : Arc Δ → Circle) (σ₀ κ₀ : ℂ)
    (cap : belt.dep.Sm.val ≤ M * κ) (reserve : M + 4 ≤ belt.dep.delta.val)
    (E : IntermediateField ℚ qbar) (ι : qbar →+* ℂ) :
    let D := belt.dep.Sm.val / κ
    let e := belt.ord.common (Δ := Δ)
    let depth := belt.dep.common (Δ := Δ) κ s
    let F := Axes.common E e (fun j => perturb (j₀ j)) (fun j => perturb_free (j₀ j))
    let w := holdSample axes σ₀ κ₀ (tint e depth (ξ ∘ shared))
    let δ := exp (-((D + 3) * κ))
    let ε := exp (-((D + 4) * κ))
    Within (Emb.ofCompleted none ι) w F (chartDepth Z B 1) ∧
    0 ≤ ε ∧ ε ≤ δ ∧ δ < exp (-chartDepth Z B 1) ∧
    (∀ j, ‖eval ι w (F.val j)‖ ≤ δ) ∧ (∀ j, ‖eval ι w (F.val j) - (0 : Z → ℂ) j‖ ≤ ε) ∧
    2 * inverseRate Z B * δ ≤ exp (-(D * κ + κ)) ∧
    inverseRate Z B * ε ≤ exp (-(D * κ + κ)) := by
  intro D e depth F w δ ε
  have pos : 0 ≤ D := div_nonneg belt.dep.Sm.property.le hk.le
  have le : D ≤ M := (div_le_iff₀ hk).mpr cap
  obtain ⟨room, paid⟩ := common_inverse_room hk pos hB slope
  have gap : (D + 3) * κ ≤ (D + 4) * κ :=
    mul_le_mul_of_nonneg_right (by linarith) hk.le
  have high (j : Z) : (D + 4) * κ ≤ depth (perturb (j₀ j)) := by
    change _ ≤ belt.dep.delta.val * κ
    exact mul_le_mul_of_nonneg_right (by linarith only [le, reserve]) hk.le
  obtain ⟨inside, he, hed, hd, hx, hy⟩ := common_polygon_arguments E e
    (fun j => perturb (j₀ j)) (fun j => perturb_free (j₀ j)) ι depth (ξ ∘ shared)
    σ₀ κ₀ room gap high
  have rate : 0 ≤ inverseRate Z B := by unfold inverseRate; positivity
  exact ⟨inside, he, hed, hd, hx, hy, paid,
    (mul_le_mul (le_mul_of_one_le_left rate (by norm_num : (1 : ℝ) ≤ 2))
      hed he (by positivity)).trans paid⟩

section Compact

variable {k R I T U : Type} [Field k] [CommRing R] [Algebra (MvPolynomial I k) R]
    [Algebra.Etale (MvPolynomial I k) R] [Fintype I] [Finite T] [TopologicalSpace U]
    (x : U → R →+* ℂ) {P : Set U} (hP : IsCompact P)
    (hx : ∀ a, ContinuousOn (fun t => x t a) P) (η : I → Option Z) (entry : T → R)

include hP hx in
set_option maxHeartbeats 400000 in
/-- One cutoff works for every common sheet captured by the given compact
family. The midpoint reads the full ring and the endpoint returns to the
same embedded sheet. The direction on the last segment is the one used
for the displacement of the ordinary slots. -/
theorem eventually_compact_common_polygon :
    ∀ᶠ κ : ℝ in atTop, ∀ (q : R →+* qbar) (l : Receiver.Lift k q η) (ι : qbar →+* ℂ),
    (∃ t ∈ P, ι.comp q = x t) →
    ∀ {a charge M : ℝ} {Δ : Type} [Fintype Δ] {o n r : ℕ} (belt : BeltAxes Δ o n r a charge)
      (s : ℝ) (j₀ : Z ↪ Δ) (ξ : Arc Δ → Circle) (σ₀ κ₀ : ℂ),
      belt.dep.Sm.val ≤ M * κ → M + 4 ≤ belt.dep.delta.val →
    ∀ E : IntermediateField ℚ qbar,
    let D := belt.dep.Sm.val / κ
    let e := belt.ord.common (Δ := Δ)
    let depth := belt.dep.common (Δ := Δ) κ s
    let F := Axes.common E e (fun j => perturb (j₀ j)) (fun j => perturb_free (j₀ j))
    let w := holdSample axes σ₀ κ₀ (tint e depth (ξ ∘ shared))
    ∃ χ : unitInterval → R →+* ℂ, (∀ a, Continuous fun v => χ v a) ∧
      χ 0 = ι.comp q ∧ (∀ a, χ receiverHalf a = eval ι w (l.read F a)) ∧ χ 1 = ι.comp q ∧
      (∀ v j, ‖χ v (entry j) - ι (q (entry j))‖ ≤ exp (-(D * κ + κ))) ∧
      ∀ v, receiverHalf ≤ v → ∀ j,
        ‖χ v (entry j) - χ receiverHalf (entry j)‖ ≤ exp (-(D * κ + κ)) := by
  obtain ⟨B, hB, control⟩ := Receiver.compact_control (k := k) x hP hx η entry
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    eventually_ge_atTop (B + 11 + geo (fun _ : Z => 1) (fun _ => 1))] with κ hk slope
  intro q l ι hit a charge M Δ _ o n r belt s j₀ ξ σ₀ κ₀ cap reserve E D e depth F w
  obtain ⟨ctrl, le⟩ := control q l ι hit
  obtain ⟨hw, he, hed, hd, small, near, paid, tail⟩ :=
    belt_common_polygon_arguments hk hB slope belt s j₀ ξ σ₀ κ₀ cap reserve E ι
  obtain ⟨χ, cont, start, mid, finish, whole, last⟩ :=
    receiver_polygon l ctrl ι F le hw he hed hd small (0 : Z → ℂ) near
  refine ⟨χ, cont, start, mid, ?_, fun v j => (whole v j).trans paid, ?_⟩
  · refine RingHom.ext fun a => ?_
    rw [finish, TaylorPoint.eval_zero_point, l.constant, RingHom.comp_apply]
  · intro v hv j
    rw [norm_sub_rev]
    exact (last v hv j).trans tail

end Compact

end SectionConjecture.LogBound.TorusExpansion
