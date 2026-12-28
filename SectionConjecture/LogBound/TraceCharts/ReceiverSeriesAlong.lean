import SectionConjecture.LogBound.LocalSplitting.ReceiverLipschitz
import SectionConjecture.LogBound.TraceCharts.PathIncrements

/-!
# Identifying the ordinary Taylor inverse along a path

The argument is the analytic displacement before time truncation.
The same initial point and ordinary arguments determine the local sheet.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open LocalSplitting Receiver MovingGates Specialize
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds MarkedCharts
open scoped Classical

variable {k R I Z T : Type} [CommRing k] [CommRing R] [Algebra (MvPolynomial I k) R]
    [Fintype Z] {q : R →+* qbar} {η : I → Option Z}
    (l : Receiver.Lift k q η) {entry : T → R} (D : Receiver.Control l.map entry)
    (τ : qbar →+* ℂ)

private theorem eval_series_coord (z : Z → ℂ) (i : I)
    (ha : Absolute τ z (l.series (coord k R i))) :
    eval τ z (l.series (coord k R i)) =
      τ (q (coord k R i)) + (η i).elim 0 z := by
  have h := (absolute_C (q (coord k R i))).neg.add ha
  rw [l.on_coord, neg_add_cancel_left] at h
  rw [l.on_coord, eval_add (absolute_C _) h, eval_C]
  cases η i with
  | none => simp
  | some j =>
    change _ + eval τ z (HahnSeries.single (Pi.single j 1) 1) = _ + z j
    rw [eval_single, map_one, one_mul, mon, Finset.prod_eq_single j]
    · rw [Pi.single_eq_same, zpow_one]
    · intro b _ hb
      rw [Pi.single_eq_of_ne hb, zpow_zero]
    · exact fun h => (h (Finset.mem_univ j)).elim

set_option maxHeartbeats 400000 in
theorem eval_series_along [Algebra.Etale (MvPolynomial I k) R] {K : ℝ}
    (hK : D.slope (Emb.ofCompleted none τ) ≤ K)
    {Y : Type} [TopologicalSpace Y] {S : Set Y} (hS : IsPreconnected S)
    (z : Y → Z → ℂ) (hz : ContinuousOn z S)
    (small : ∀ y ∈ S, ∀ j, ‖z y j‖ < Real.exp (-(K + 1)))
    (χ : Y → R →+* ℂ) (hχ : ∀ x, ContinuousOn (fun y => χ y x) S)
    (hg : ∀ y ∈ S, ∀ a, χ y (algebraMap (MvPolynomial I k) R (MvPolynomial.C a)) =
      τ (ground I q a))
    (hu : ∀ y ∈ S, ∀ i, χ y (coord k R i) =
      τ (q (coord k R i)) + (η i).elim 0 (z y))
    {y₀ : Y} (hy₀ : y₀ ∈ S) (hz₀ : z y₀ = 0) (h₀ : χ y₀ = τ.comp q) :
    ∀ y ∈ S, ∀ x, eval τ (z y) (l.series x) = χ y x := by
  have ha (y) (hy : y ∈ S) := Control.series_absolute l D τ hK (z := z y)
    (fun j => (small y hy j).le)
  let b : Z → ℂ := fun _ => (Real.exp (-(K + 1)) : ℂ)
  have hb (j) : ‖b j‖ = Real.exp (-(K + 1)) := by
    unfold b
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have outer := Control.series_absolute l D τ hK (z := b) (fun j => (hb j).le)
  let p (y : Y) : R →+* ℂ := if h : y ∈ S then
    (evalRingHom τ (z y)).comp (l.series.codRestrict (absoluteRing τ (z y)) (ha y h))
    else χ y
  have he (y) (hy : y ∈ S) (x) : p y x = eval τ (z y) (l.series x) := by
    simp only [p, hy, ↓reduceDIte]
    rfl
  have hp (x) : ContinuousOn (fun y => p y x) S := by
    intro y hy
    have hlt (j) : ‖z y j‖ < ‖b j‖ := (small y hy j).trans_eq (hb j).symm
    exact (((outer x).holomorphic hlt (ha y hy x).regular).continuousAt.comp_continuousWithinAt
      (hz y hy)).congr (fun a h => he a h x) (he y hy x)
  have hzero : p y₀ = χ y₀ := RingHom.ext fun x => by
    rw [he _ hy₀, hz₀, TaylorPoint.eval_zero_point, l.constant, h₀, RingHom.comp_apply]
  let φ := algebraMap (MvPolynomial I k) R
  have hbase (y) (hy : y ∈ S) : (p y).comp φ = (χ y).comp φ := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · simp only [RingHom.comp_apply, he y hy, φ, l.on_ground, eval_C, hg y hy]
    · change p y (coord k R i) = χ y (coord k R i)
      rw [he y hy, eval_series_coord l τ _ _ (ha y hy _), hu y hy]
  have heq := EtaleLift.eqOn_of_isPreconnected (P := MvPolynomial I k) hS hp hχ
    (fun y hy x => DFunLike.congr_fun (hbase y hy) x) hy₀ hzero
  intro y hy x
  rw [← he y hy, heq hy]

end SectionConjecture.LogBound.TraceCharts
