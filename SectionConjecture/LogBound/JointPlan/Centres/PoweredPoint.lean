import SectionConjecture.LogBound.ArcGates.PrincipalArch
import SectionConjecture.LogBound.PointArc.Samples
import SectionConjecture.LogBound.TorusExpansion.SampleTime
import SectionConjecture.LogBound.JointPlan.Centres.LogExtension

/-!
# Powers at the displaced common endpoint

Trperiod 981–997 keeps the ordinary slots fixed and evaluates the endpoint
on the displacement chart. Both parts use the roots of the initial motions.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith Groups
open PadicSchanuel Encoding EncodingParameters
open JointPlan.Centres

variable {I L K : Type} [Fintype L] [Field K] [CharZero K] {N : ℕ} [NeZero N]
    {σ : K →+* completedAt none} {z : L → completedAt none} {e : L → ℕ+} {g : L → ℝ}

namespace PointRoots.Sample

variable (A : Sample I N σ z e g)

/-- These are the same principal roots required by the shared complex ramp. -/
theorem roots_principal (i : I) :
    σ (A.P i) * Complex.exp (Complex.log (1 + eval σ z (A.f i)) / N) =
      (A.roots (RingHom.id ℂ) i).val := by
  have hb : -10 * wild none N < 0 := by rw [wild_none]; norm_num
  rw [← ArcGates.eval_radical_arch (N := N) (A.bill i) hb (A.based i)
    (fun j => (A.strict j).le)]
  rfl

omit [NeZero N] [CharZero K] in
/-- This bound already follows from the cost of the point sample. -/
theorem eval_le_half (i : I) : ‖eval σ z (A.f i)‖ ≤ 1 / 2 := by
  refine (ArcGates.absolute_norm_eval_le_of_bill_arch (A.bill i)
    (fun j => (A.strict j).le)).2.trans ?_
  rw [wild_none, mul_one, Real.exp_neg]
  exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr
    (by linarith [Real.add_one_le_exp 10])

/-- An ordinary coordinate stays fixed precisely when its evaluated correction vanishes. -/
theorem power_eq_ordinary_iff (i : I) :
    ((A.roots (RingHom.id ℂ) i ^ N : ℂˣ) : ℂ) = σ (A.P i ^ N) ↔ eval σ z (A.f i) = 0 := by
  rw [A.power]
  change σ (A.P i ^ N) * (1 + eval σ z (A.f i)) = σ (A.P i ^ N) ↔ _
  have hn : σ (A.P i ^ N) ≠ 0 := (map_ne_zero σ).mpr (pow_ne_zero _ (A.nonzero i))
  constructor
  · intro h
    apply add_left_cancel (a := (1 : ℂ))
    apply mul_left_cancel₀ hn
    rwa [add_zero, mul_one]
  · intro h
    rw [h, add_zero, mul_one]

/-- Point powers on the common list, including the actual endpoint displacement. -/
theorem common_powers {J : Type} (P : J → K) (hP : ∀ i, P i ≠ 0) :
    let X := PointArc.join (PointArc.constant P hP A.strict N σ) A
    (fun i => ((X.roots (RingHom.id ℂ) i ^ N : ℂˣ) : ℂ)) =
      Sum.elim (fun i => σ (P i ^ N)) A.value := by
  intro X
  funext i
  rw [X.power]
  unfold X
  rw [PointArc.join_values]
  rcases i with i | i
  · exact PointArc.constant_value (N := N) (σ := σ) P hP A.strict i
  · rfl

end PointRoots.Sample

namespace JointPlan.Centres.FactorialColumns

/-- The exact input to the endpoint test in the two-location comparison.
The powered value is the displaced value on the marked sheet. -/
theorem values_endpoint {S : MarkedWires.Shape} {h d R : ℕ} {H : Ranks.Hodge h d R}
    (T W : FI) (a : HodgeData S H) (ι : a.jets.equationGenerators.α ↪ T.α)
    {D : ℕ} {G : EncodingParameters} {β θ : K}
    (U : ShutterRoots.Marking N D G β θ) (hβ : β ≠ 0)
    (X : PointRoots.Sample a.jets.pointVariables.α N σ z e g) (u t : ℂˣ) (j : Fin h) :
    (U.values (V := a.jets.pointVariables) hβ σ (X.roots (RingHom.id ℂ)) u t
      ((onColumns T W a ι).endpointSlot j)).val = X.value (a.jets.torusAndLie (.inl j)) :=
  X.power (RingHom.id ℂ) _

private theorem unitBound_mul_one_add {x y : ℂˣ} {K₀ : ℝ} {δ : ℂ} (hx : unitBound K₀ x)
    (hδ : ‖δ‖ ≤ 1 / 2) (hy : y.val = x.val * (1 + δ)) : unitBound (2 * K₀) y := by
  have hu : ‖1 + δ‖ ≤ 2 := by
    have h := norm_add_le (1 : ℂ) δ
    rw [norm_one] at h
    linarith
  have hl : 1 / 2 ≤ ‖1 + δ‖ := by
    have h := norm_sub_le (1 + δ) δ
    rw [add_sub_cancel_right, norm_one] at h
    linarith
  have hi : ‖(1 + δ)⁻¹‖ ≤ 2 := by
    rw [norm_inv, inv_le_iff_one_le_mul₀ (by linarith : 0 < ‖1 + δ‖)]
    linarith
  have hk := (norm_nonneg _).trans hx.1
  have hx' := hx.2
  rw [Units.val_inv_eq_inv_val] at hx'
  constructor
  · rw [hy, norm_mul, mul_comm (2 : ℝ)]
    exact mul_le_mul hx.1 hu (norm_nonneg _) hk
  · rw [Units.val_inv_eq_inv_val, hy, mul_inv, norm_mul, mul_comm (2 : ℝ)]
    exact mul_le_mul hx' hi (norm_nonneg _) hk

/-- Uniform control on the actual physical roots, with no requirement that
the normalized displacement vanish at a nonzero mesh point. -/
theorem powered_unitBound (X : PointRoots.Sample I N σ z e g) (i : I) {K₀ : ℝ} {x : ℂˣ}
    (hx : unitBound K₀ x) (he : σ (X.P i ^ N) = x.val) :
    unitBound (2 * K₀) (X.roots (RingHom.id ℂ) i ^ N) := by
  apply unitBound_mul_one_add hx (X.eval_le_half i)
  rw [X.power]
  change σ (X.P i ^ N) * (1 + eval σ z (X.f i)) = _
  rw [he]

end JointPlan.Centres.FactorialColumns

end SectionConjecture.LogBound
