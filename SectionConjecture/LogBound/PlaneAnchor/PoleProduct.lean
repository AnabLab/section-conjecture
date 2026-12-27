import SectionConjecture.LogBound.PlaneAnchor.TwoOrdinates
import Mathlib.Basic.Complex.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.AdjoinRoot

/-! # Simple poles from the opposite chart

A monic equation with sufficiently many distinct complex roots is their
product of linear factors. In the plane construction of C2.1–2 on issue
#2721, the roots avoid zero, so the additional factor X is coprime to
the entire product.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open Polynomial

/-- The derivative is invertible on a separable fibre. -/
theorem derivative_unit {K : Type} [Field K] {f : K[X]} (hs : f.Separable) :
    IsUnit (AdjoinRoot.mk f (derivative f)) := by
  have h := IsCoprime.map ((separable_def _).mp hs) (AdjoinRoot.mk f)
  rwa [AdjoinRoot.mk_self, isCoprime_zero_left] at h

/-- The distinct nonzero poles exhaust the monic equation. Including zero
gives a separable equation with invertible derivative in its quotient. -/
theorem pole_product {K I : Type} [Field K] [Fintype I] (σ : K →+* ℂ)
    {f : K[X]} (hf : f.Monic) {z : I → ℂ} (hz : Function.Injective z)
    (hne : ∀ i, z i ≠ 0) (hr : ∀ i, (f.map σ).IsRoot (z i))
    (hd : f.natDegree ≤ Fintype.card I) :
    f.map σ = ∏ i, (X - C (z i)) ∧ (X * f).Separable ∧
      IsUnit (AdjoinRoot.mk (X * f) (derivative (X * f))) := by
  have hp : f.map σ = ∏ i, (X - C (z i)) := by
    refine eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C z _) (hf.map σ)
      (Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C hz)
        fun i => dvd_iff_isRoot.mpr (hr i)) ?_
    rw [natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ]
    exact natDegree_map_le.trans hd
  have hs : (X * f).Separable := by
    rw [← separable_map σ, Polynomial.map_mul, map_X, hp]
    refine separable_X.mul (separable_prod_X_sub_C_iff.mpr hz)
      (IsCoprime.prod_right fun i _ => ?_)
    simpa using isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (hne i).symm).isUnit
  exact ⟨hp, hs, derivative_unit hs⟩

end SectionConjecture.LogBound.PlaneAnchor
