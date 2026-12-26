import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Localization.Integral
import SectionConjecture.LogBound.TorusCharts.SpreadPolynomials

/-!
# The root algebra of the spread

For the separated primitive element of trperiod 1129–1153,
the algebra obtained by adjoining a root is étale. Evaluation
embeds it in the original extension and recovers the entire
extension as its fraction field.
-/

set_option autoImplicit false
namespace SectionConjecture.LogBound.TorusCharts.Spread
noncomputable section
open Polynomial

variable {A K L : Type} [CommRing A] [Field K] [Field L] [Algebra K L]

/-- A monic separable equation is already standard étale with denominator one. -/
theorem etale {p : A[X]} (hm : p.Monic) (hs : p.Separable) : Algebra.Etale A (AdjoinRoot p) := by
  obtain ⟨a, b, he⟩ := hs
  let P : StandardEtalePair A := ⟨p, hm, 1, b, a, 1, by
    rw [pow_one, mul_comm _ b, mul_comm p, add_comm]; exact he⟩
  let x := AdjoinRoot.mk p (1 : A[X])
  have hx : Submonoid.powers x ≤ IsUnit.submonoid (AdjoinRoot p) := by
    rintro _ ⟨m, rfl⟩
    change IsUnit (x ^ m)
    simp [x]
  let e : AdjoinRoot p ≃ₐ[AdjoinRoot p] Localization.Away x := IsLocalization.atUnits _ _ hx
  let g : P.Ring ≃ₐ[A] AdjoinRoot p := P.equivAwayAdjoinRoot.trans (e.symm.restrictScalars A)
  have := Algebra.IsStandardEtale.of_equiv g
  infer_instance

private theorem eval_eq (f : A →+* K) (x : L) (p : A[X]) :
    eval₂ ((algebraMap K L).comp f) x p = aeval x (p.map f) := by
  rw [aeval_def, eval₂_map]

/-- Evaluation embeds the root algebra in the generic field. -/
theorem embed (f : A →+* K) (hf : Function.Injective f) {p : A[X]} (hm : p.Monic)
    (x : L) (he : p.map f = minpoly K x) :
    ∃ e : AdjoinRoot p →+* L, Function.Injective e ∧
      (∀ a, e (algebraMap A (AdjoinRoot p) a) = algebraMap K L (f a)) ∧
      e (AdjoinRoot.root p) = x ∧ ∀ q : A[X], e (AdjoinRoot.mk p q) = aeval x (q.map f) := by
  have h : eval₂ ((algebraMap K L).comp f) x p = 0 := by rw [eval_eq, he, minpoly.aeval]
  let e := AdjoinRoot.lift _ _ h
  refine ⟨e, ?_, fun _ => AdjoinRoot.lift_of h, AdjoinRoot.lift_root h,
    fun q => (AdjoinRoot.lift_mk h q).trans (eval_eq f x q)⟩
  rw [RingHom.injective_iff_ker_eq_bot]
  apply bot_unique
  intro a ha
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective a
  change AdjoinRoot.lift _ _ h (AdjoinRoot.mk p q) = 0 at ha
  rw [AdjoinRoot.lift_mk, eval_eq] at ha
  exact AdjoinRoot.mk_eq_zero.mpr ((Polynomial.map_dvd_map f hf hm).mp
    (he.symm ▸ minpoly.dvd K x ha))

open scoped nonZeroDivisors

/-- Each generic function is a fraction with denominator from the original base. -/
theorem fraction {R : Type} [CommRing R] [IsDomain R] [Algebra R A]
    [Algebra R K] [IsFractionRing R K] [FiniteDimensional K L]
    (f : A →+* K) (he : ∀ r : R, f (algebraMap R A r) = algebraMap R K r)
    (x : L) (hx : IntermediateField.adjoin K {x} = ⊤) {p : A[X]}
    (e : AdjoinRoot p →+* L)
    (ha : ∀ a, e (algebraMap A (AdjoinRoot p) a) = algebraMap K L (f a))
    (hq : ∀ q : A[X], e (AdjoinRoot.mk p q) = aeval x (q.map f))
    (y : L) :
    ∃ u : AdjoinRoot p, ∃ r : R, r ≠ 0 ∧
      y = e u / e (algebraMap A _ (algebraMap R A r)) := by
  obtain ⟨q, hy⟩ : ∃ q : K[X], aeval x q = y := by
    apply Algebra.adjoin_mem_exists_aeval
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic x), hx]
    trivial
  obtain ⟨r, hr, eq⟩ := IsLocalization.integerNormalization_spec R⁰ q
  have hn := nonZeroDivisors.ne_zero hr
  have hK := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hn
  let g := IsLocalization.integerNormalization R⁰ q
  refine ⟨AdjoinRoot.mk p (g.map (algebraMap R A)), r, hn, ?_⟩
  rw [ha, he, hq, Polynomial.map_map, show f.comp (algebraMap R A) = algebraMap R K from
    RingHom.ext he, eq, eq_div_iff ((_root_.map_ne_zero (algebraMap K L)).mpr hK)]
  rw [← IsScalarTower.algebraMap_smul K r, smul_eq_C_mul, map_mul, aeval_C, hy, mul_comm]

end
end SectionConjecture.LogBound.TorusCharts.Spread
