import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse

/-! # A formal parameter at the entire unlabelled pole divisor

Let `G` be a monic polynomial over `A⟦X⟧` with reduction `f` at `X = 0`, and suppose that `f'` is
invertible in the algebra `B = AdjoinRoot f` of a universal root of `f`. Hensel's lemma for the
`X`-adically complete ring `B⟦X⟧` lifts the universal root to a root of `G` in `B⟦X⟧`, at which
the derivative of `G` is still invertible. The ring `B` need not be a field, reduced or local.
This is step 3 of the curve plan (C2.3) on issue #2721.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Adjoint

open scoped PowerSeries

/-- At a series whose constant coefficient is the universal root of `f`, the constant coefficient
of the value of a polynomial over `A⟦X⟧` is the class of the reduction of that polynomial. -/
theorem HenselPole.constantCoeff_aeval {A : Type} [CommRing A] {f : Polynomial A}
    {z : (AdjoinRoot f)⟦X⟧} (hz : PowerSeries.constantCoeff z = AdjoinRoot.root f)
    (P : Polynomial A⟦X⟧) :
    PowerSeries.constantCoeff (Polynomial.aeval z P) =
      AdjoinRoot.mk f (P.map PowerSeries.constantCoeff) := by
  have hc : (PowerSeries.constantCoeff (R := AdjoinRoot f)).comp
      (algebraMap A⟦X⟧ (AdjoinRoot f)⟦X⟧) =
      (algebraMap A (AdjoinRoot f)).comp PowerSeries.constantCoeff := by
    ext p
    change PowerSeries.constantCoeff (PowerSeries.map (algebraMap A (AdjoinRoot f)) p) = _
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, RingHom.comp_apply]
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂, hz, hc, ← AdjoinRoot.aeval_eq,
    Polynomial.aeval_def, Polynomial.eval₂_map]

/-- Lift the universal simple root, retaining the inverse derivative. -/
theorem hensel_pole {A : Type} [CommRing A] {f : Polynomial A}
    {G : Polynomial A⟦X⟧} (hg : G.Monic)
    (h0 : G.map PowerSeries.constantCoeff = f)
    (hu : IsUnit (AdjoinRoot.mk f (Polynomial.derivative f))) :
    ∃ z : (AdjoinRoot f)⟦X⟧, PowerSeries.constantCoeff z = AdjoinRoot.root f ∧
      Polynomial.aeval z G = 0 ∧ IsUnit (Polynomial.aeval z (Polynomial.derivative G)) := by
  have hd (z : (AdjoinRoot f)⟦X⟧) (hz : PowerSeries.constantCoeff z = AdjoinRoot.root f) :
      IsUnit (Polynomial.aeval z (Polynomial.derivative G)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, HenselPole.constantCoeff_aeval hz,
      ← Polynomial.derivative_map, h0]
    exact hu
  have hr : PowerSeries.constantCoeff (PowerSeries.C (AdjoinRoot.root f)) =
      AdjoinRoot.root f := PowerSeries.constantCoeff_C _
  obtain ⟨z, hz, hzr⟩ := HenselianRing.is_henselian
    (I := Ideal.span {(PowerSeries.X : (AdjoinRoot f)⟦X⟧)})
    (G.map (algebraMap A⟦X⟧ (AdjoinRoot f)⟦X⟧)) (hg.map _)
    (PowerSeries.C (AdjoinRoot.root f))
    (by
      rw [Polynomial.eval_map_algebraMap, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff,
        HenselPole.constantCoeff_aeval hr, h0, AdjoinRoot.mk_self])
    (by
      rw [Polynomial.derivative_map, Polynomial.eval_map_algebraMap]
      exact (hd _ hr).map _)
  have hzc : PowerSeries.constantCoeff z = AdjoinRoot.root f := by
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub, hr] at hzr
    exact sub_eq_zero.mp hzr
  refine ⟨z, hzc, ?_, hd z hzc⟩
  rwa [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap] at hz

end SectionConjecture.LogBound.PlaneAnchor.Adjoint
