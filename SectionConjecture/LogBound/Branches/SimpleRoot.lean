import SectionConjecture.LogBound.Branches.Contraction
import SectionConjecture.LogBound.Branches.Taylor

/-!
# Lifting one equation with its prescribed special value

Proposition 12.1. Move the parameters by at most r², with r strictly
below the absolute value of the old derivative. A Newton iteration
with that derivative frozen converges in the receiving Banach algebra
and keeps the prescribed evaluation at the centre.
-/

open OAI.NumberTheory.Transcendence.Arith.Elim
open MvPolynomial

namespace SectionConjecture.LogBound.Branches

noncomputable section

variable {ι K B : Type} [NormedField K] [NormedCommRing B]
  [NormedAlgebra K B] [NormOneClass B] [IsUltrametricDist B]
  {a : ι → K} {w : K} {x : ι → B} {r : ℝ}

theorem unit_of_close {b : B} (hr : r ≤ 1) (hw : ‖w‖ ≤ 1)
    (h : ‖b - algebraMap K B w‖ ≤ r) : ‖b‖ ≤ 1 := by
  have hc : ‖algebraMap K B w‖ ≤ 1 := by rwa [norm_algebraMap']
  simpa only [sub_add_cancel] using sum_le (h.trans hr) hc

omit [NormOneClass B] [IsUltrametricDist B] in
theorem value_at (e : B →ₐ[K] K) (ex : ∀ i, e (x i) = a i)
    {y : B} (ey : e y = w) (P : MvPolynomial (Option ι) ℤ) :
    e (aeval (snoc x y) P) = (atTuple a P).eval w := by
  rw [eval_atTuple]
  let f := e.restrictScalars ℤ
  change f (aeval _ P) = _
  rw [← AlgHom.comp_apply, comp_aeval]
  congr 2
  funext i
  cases i
  · exact ey
  · exact ex _

omit [NormOneClass B] [IsUltrametricDist B] in
private theorem centre_zero {P : MvPolynomial (Option ι) ℤ}
    (h : (atTuple a P).IsRoot w) :
    aeval (snoc (algebraMap K B ∘ a) (algebraMap K B w)) P = 0 := by
  rw [Polynomial.IsRoot, eval_atTuple] at h
  let f := (Algebra.ofId K B).restrictScalars ℤ
  have he := congrArg f h
  rw [← AlgHom.comp_apply, comp_aeval, map_zero] at he
  have eq : (fun i => f (snoc a w i)) =
      snoc (algebraMap K B ∘ a) (algebraMap K B w) := by
    funext i
    cases i <;> rfl
  rwa [eq] at he

variable [CompleteSpace B]

theorem simple_root (e : B →ₐ[K] K) (cont : Continuous e)
    (ex : ∀ i, e (x i) = a i) (ha : ∀ i, ‖a i‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hr : 0 ≤ r) (hu : r ≤ 1) (hx : ∀ i, ‖x i - algebraMap K B (a i)‖ ≤ r * r)
    (P : MvPolynomial (Option ι) ℤ) (h : (atTuple a P).IsRoot w)
    (hd : r < ‖(atTuple a P).derivative.eval w‖) :
    ∃ y : B, e y = w ∧ ‖y - algebraMap K B w‖ ≤ r ∧ aeval (snoc x y) P = 0 := by
  let d := (atTuple a P).derivative.eval w
  have pd : 0 < ‖d‖ := hr.trans_lt hd
  have nd : d ≠ 0 := norm_pos_iff.mp pd
  let b := algebraMap K B w
  let v := algebraMap K B d⁻¹
  have inv : v * slope B a w P = 1 := by
    change algebraMap K B d⁻¹ * algebraMap K B d = _
    rw [← map_mul, inv_mul_cancel₀ nd, map_one]
  have nv : ‖v‖ = ‖d‖⁻¹ := by simp only [v, norm_algebraMap', norm_inv]
  let f : B → B := fun y => y - v * aeval (snoc x y) P
  let U := {y | e y = w}
  have closed : IsClosed U := isClosed_eq cont continuous_const
  have maps : Set.MapsTo f U U := by
    intro y hy
    change e (y - v * aeval (snoc x y) P) = w
    rw [map_sub, map_mul, value_at e ex (show e y = w from hy), h.eq_zero, mul_zero,
      sub_zero]
    exact hy
  have close (i) := (hx i).trans (mul_le_of_le_one_right hr hu)
  have unit (i) := unit_of_close hu (ha i) (close i)
  have cb : ‖b‖ ≤ 1 := by simpa only [b, norm_algebraMap'] using hw
  have small : ‖v‖ * r < 1 := by rw [nv, inv_mul_lt_iff₀ pd, mul_one]; exact hd
  have start : ‖f b - b‖ ≤ r := by
    have center (i) : ‖(algebraMap K B ∘ a) i‖ ≤ 1 := by
      rw [Function.comp_apply, norm_algebraMap']
      exact ha i
    have step := nonexpanding (snoc_bound unit cb) (snoc_bound center cb)
      (mul_nonneg hr hr) (snoc_sub hx (by rw [sub_self, norm_zero]; exact mul_nonneg hr hr)) P
    rw [show aeval (snoc (algebraMap K B ∘ a) b) P = 0 from centre_zero h, sub_zero] at step
    rw [show f b - b = -(v * aeval (snoc x b) P) by unfold f; ring, norm_neg]
    exact (prod_le le_rfl step).trans (by
      rw [← mul_assoc]
      exact mul_le_of_le_one_left hr small.le)
  have lip (y z : B) (hy : ‖y - b‖ ≤ r) (hz : ‖z - b‖ ≤ r) :
      ‖f y - f z‖ ≤ ‖v‖ * r * ‖y - z‖ := by
    have est := taylor ha hw unit (unit_of_close hu hw hy) (unit_of_close hu hw hz)
      hr close hy hz P
    rw [show f y - f z = -(v * (aeval (snoc x y) P - aeval (snoc x z) P -
        slope B a w P * (y - z))) by
      rw [mul_sub, ← mul_assoc, inv, one_mul]
      unfold f
      ring, norm_neg, mul_assoc]
    exact prod_le le_rfl est
  obtain ⟨y, ey, hy, hf⟩ := constrained hr (mul_nonneg (norm_nonneg _) hr) small
    closed (show b ∈ U from e.commutes w) maps start lip
  have eq : v * aeval (snoc x y) P = 0 := sub_eq_self.mp hf
  refine ⟨y, ey, hy, ?_⟩
  rw [← one_mul (aeval _ _), ← inv, mul_right_comm, eq, zero_mul]

end
end SectionConjecture.LogBound.Branches
