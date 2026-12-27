import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.Analytic
import SectionConjecture.LogBound.LocalSplitting.ReceiverLift
import SectionConjecture.LogBound.TraceCharts.PathCoordinates
import SectionConjecture.LogBound.Specialize.Run

/-!
# The ordinary lift ignores the retained axes

Trmark 124–145 and 226–231. Setting the independent arguments to zero
recovers the centre even when sigma and the cusp root are nonzero.
Trmean 243–250. Read the displacement on the étale chart first.
The ordinary slots of the marking subtract their constant terms.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux
open LocalSplitting Receiver MovingGates Specialize
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds MarkedCharts
open scoped Classical

variable {k R I Z J : Type} [CommRing k] [CommRing R] [Algebra (MvPolynomial I k) R]
  [Fintype Z] [Fintype J] {q : R →+* qbar} {η : I → Option Z}
  {d : Axes J} {E : IntermediateField ℚ qbar}
  (l : Receiver.Lift k q η) (u : Axes.Inputs d E Z)

/-- Only the free coordinates occur in the ordinary lift. -/
theorem read_support_free (x : R) (i : J → ℤ) (hi : i ∈ (l.read u x).support) :
    ∀ j ∉ d.free, i j = 0 := by
  change i ∈ (u.subst.run (l.series x)).support at hi
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (HahnSeries.SummableFamily.support_hsum_subset hi)
  obtain ⟨-, -, c, hc, rfl⟩ := u.subst.support_term ha
  rw [u.subst.rename_eq_zero (fun j hj => absurd (Finset.mem_univ j) hj), zero_add]
  exact (u.subst.heavy_prodU a c hc).2.1

variable (τ : qbar →+* ℂ)

/-- The ordinary lift has the same reading at any two choices of phases
or radii on the retained axes. -/
theorem eval_read_congr {z z' : J → ℂ} (hz : ∀ j ∈ d.free, z j = z' j) (x : R) :
    eval τ z (l.read u x) = eval τ z' (l.read u x) := by
  apply tsum_congr
  intro i
  by_cases hi : i ∈ (l.read u x).support
  · rw [term, term, mon, mon]
    refine congrArg (_ * ·) (Finset.prod_congr rfl fun j _ => ?_)
    by_cases hj : j ∈ d.free
    · rw [hz j hj]
    · simp [read_support_free l u x i hi j hj]
  · rw [HahnSeries.mem_support, not_not] at hi
    simp [term, hi]

/-- The centre is recovered as soon as all free coordinates vanish. -/
theorem eval_read_zero {z : J → ℂ} (hz : ∀ j ∈ d.free, z j = 0) (x : R) :
    eval τ z (l.read u x) = τ (q x) := by
  rw [eval_read_congr l u τ (z' := 0) hz, TaylorPoint.eval_zero_point, l.read_constant]

/-- The paired chart may follow a curved displacement. Its polynomial
coordinates are read from the ordinary arguments, keeping the frozen
ones constant. Continuity and the initial lift determine the sheet. -/
theorem eval_read_along [Algebra.Etale (MvPolynomial I k) R]
    {Y : Type} [TopologicalSpace Y] {D : Set Y} (hD : IsPreconnected D)
    (z : Y → J → ℂ) (hz : ContinuousOn z D)
    (ha : ∀ y ∈ D, ∀ x, Absolute τ (z y) (l.read u x))
    (hc : ∀ y ∈ D, ∀ x, ∃ c : J → ℂ, Absolute τ c (l.read u x) ∧ ∀ j, ‖z y j‖ < ‖c j‖)
    (χ : Y → R →+* ℂ) (hχ : ∀ x, ContinuousOn (fun y => χ y x) D)
    (hg : ∀ y ∈ D, ∀ a, χ y (algebraMap (MvPolynomial I k) R (MvPolynomial.C a)) =
      τ (ground I q a))
    (hu : ∀ y ∈ D, ∀ i, χ y (coord k R i) =
      τ (q (coord k R i)) + (η i).elim 0 (fun j => eval τ (z y) (u.val j)))
    {y₀ : Y} (hy₀ : y₀ ∈ D) (hz₀ : ∀ j ∈ d.free, z y₀ j = 0)
    (h₀ : χ y₀ = τ.comp q) :
    ∀ y ∈ D, ∀ x, eval τ (z y) (l.read u x) = χ y x := by
  let p (y : Y) : R →+* ℂ := if h : y ∈ D then
    (evalRingHom τ (z y)).comp ((l.read u).codRestrict (absoluteRing τ (z y)) (ha y h))
    else χ y
  have he (y) (hy : y ∈ D) (x) : p y x = eval τ (z y) (l.read u x) := by
    simp only [p, hy, ↓reduceDIte]
    rfl
  have hp (x) : ContinuousOn (fun y => p y x) D := by
    intro y hy
    obtain ⟨c, hb, hlt⟩ := hc y hy x
    exact ((hb.holomorphic hlt (ha y hy x).regular).continuousAt.comp_continuousWithinAt
      (hz y hy)).congr (fun a h => he a h x) (he y hy x)
  have hzero : p y₀ = χ y₀ := RingHom.ext fun x => by
    rw [he _ hy₀, eval_read_zero l u τ hz₀, h₀, RingHom.comp_apply]
  let φ := algebraMap (MvPolynomial I k) R
  have hbase (y) (hy : y ∈ D) : (p y).comp φ = (χ y).comp φ := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · simp only [RingHom.comp_apply, he y hy, φ, l.read_ground, eval_C, hg y hy]
    · change p y (coord k R i) = χ y (coord k R i)
      rw [he y hy, l.read_coord, hu y hy]
      have h := (absolute_C (q (coord k R i))).neg.add (ha y hy (coord k R i))
      rw [l.read_coord, neg_add_cancel_left] at h
      rw [eval_add (absolute_C _) h, eval_C]
      cases η i <;> simp
  have heq := EtaleLift.eqOn_of_isPreconnected (P := MvPolynomial I k) hD hp hχ
    (fun y hy x => DFunLike.congr_fun (hbase y hy) x) hy₀ hzero
  intro y hy x
  rw [← he y hy, heq hy]

variable {S : Bottom} (U : Coords S) (π : S.A →+* R)

local notation "s₀" => u.plug (l.increments U π)

/-- Reading a moved slot recovers the value of the coordinate
on the ordinary lift, after adding back the constant term. -/
theorem eval_plug_coord (z : J → ℂ) (i : Fin (U.g + 1)) (hi : i ≠ 0)
    (ha : Absolute τ z (l.read u (π (U.u i)))) :
    τ (q (π (U.u i))) + subPt s₀ τ z (some i) =
      eval τ z (l.read u (π (U.u i))) := by
  have hm : some i ∈ (s₀).moved :=
    (Axes.mem_moved U _).mpr ⟨Option.some_ne_none _, fun h => hi (Option.some.inj h)⟩
  have h := ha.add (absolute_C (q (π (U.u i)))).neg
  rw [← l.plug_series U π u i, add_neg_cancel_right] at h
  rw [subPt, ite_eq_left hm, ← l.plug_series U π u i, eval_add h (absolute_C _), eval_C, add_comm]

/-- A constant cusp slot and sigma slot give a continuous substituted
argument along any continuous family of ordinary readings. -/
theorem continuousOn_plug {Y : Type} [TopologicalSpace Y] {D : Set Y}
    (z : Y → J → ℂ) {a b : ℂ} (hσ : ∀ y ∈ D, z y d.sigma = a)
    (hκ : ∀ y ∈ D, z y d.cusp = b)
    (χ : Y → S.A →+* ℂ) (hχ : ∀ x, ContinuousOn (fun y => χ y x) D)
    (ha : ∀ y ∈ D, ∀ x, Absolute τ (z y) (l.read u (π x)))
    (he : ∀ y ∈ D, ∀ x, eval τ (z y) (l.read u (π x)) = χ y x) :
    ContinuousOn (fun y => subPt s₀ τ (z y)) D := by
  rw [continuousOn_pi]
  rintro (_ | i)
  · refine (continuousOn_const (c := b)).congr fun y hy => ?_
    have hm : none ∉ (s₀).moved := fun hh => ((Axes.mem_moved U _).mp hh).1 rfl
    rw [subPt, ite_eq_right hm]
    exact hκ y hy
  by_cases hi : i = 0
  · subst i
    refine (continuousOn_const (c := a)).congr fun y hy => ?_
    have hm : some 0 ∉ (s₀).moved := fun hh => ((Axes.mem_moved U _).mp hh).2 rfl
    rw [subPt, ite_eq_right hm]
    exact hσ y hy
  refine ((hχ (U.u i)).sub (continuousOn_const (c := τ (q (π (U.u i)))))).congr ?_
  intro y hy
  rw [Pi.sub_apply, eq_sub_iff_add_eq, add_comm,
    eval_plug_coord l u τ U π _ i hi (ha y hy _), he y hy]

end SectionConjecture.LogBound.TraceCharts
