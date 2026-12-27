import SectionConjecture.LogBound.InverseChart.Tangent
import SectionConjecture.LogBound.InverseChart.CompleteSquare
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Preserving the linear part of the inverse

Trperiod 779–795. The chosen parameters prescribe an algebra
map to the first-order neighbourhood of the origin. Lift it by
formal smoothness, retaining its full linear part.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InverseChart

noncomputable section

open MvPowerSeries Module

variable {k R σ : Type} [Field k] [CommRing R] [Algebra k R]
  {q : R →ₐ[k] k} {u : σ → R} (b : Parameters q u)

namespace Parameters

/-- Power series in the selected parameters. -/
abbrev Series := MvPowerSeries b.J k

/-- The ideal of the origin in the selected parameters. -/
abbrev vars : Ideal b.Series := Ideal.span (Set.range X)

/-- The linear polynomial representing a differential in this basis. -/
def tangent : R →ₗ[k] b.Series := (b.basis.constr k X).comp (linear q)

theorem tangent_mem (a : R) : b.tangent a ∈ b.vars := by
  rw [tangent, LinearMap.comp_apply, Basis.constr_apply_fintype]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [Algebra.smul_def]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self i))

theorem tangent_index (i : b.J) : b.tangent (u (b.index i)) = X i := by
  rw [tangent, LinearMap.comp_apply, ← b.selected, Basis.constr_basis]

@[simp] theorem tangent_base (r : k) : b.tangent (algebraMap k R r) = 0 := by
  simp [tangent]

theorem tangent_mul (a c : R) :
    b.tangent (a * c) = C (q a) * b.tangent c + C (q c) * b.tangent a := by
  simp only [tangent, LinearMap.comp_apply, linear_mul, map_add, map_smul, Algebra.smul_def]
  rfl

/-- Map to the first infinitesimal neighbourhood. -/
def first : R →ₐ[k] b.Series ⧸ (b.vars ^ 2) where
  toFun a := Ideal.Quotient.mk _ (C (q a) + b.tangent a)
  map_zero' := by simp
  map_one' := by
    have h : b.tangent 1 = 0 := by simpa using b.tangent_base 1
    simp [h]
  map_add' a c := by simp only [map_add]; abel
  map_mul' a c := by
    rw [← map_mul, Ideal.Quotient.eq, map_mul, map_mul, tangent_mul]
    rw [show C (q a) * C (q c) + (C (q a) * b.tangent c + C (q c) * b.tangent a) -
        (C (q a) + b.tangent a) * (C (q c) + b.tangent c) = -(b.tangent a * b.tangent c)
      by ring, sq]
    exact neg_mem (Ideal.mul_mem_mul (b.tangent_mem a) (b.tangent_mem c))
  commutes' r := by rw [AlgHom.commutes, tangent_base, add_zero]; rfl

/-- Formal smoothness gives a power series lift with these prescribed first jets. -/
theorem lift [Algebra.FormallySmooth k R] :
    ∃ h : R →ₐ[k] b.Series, ∀ a, h a - (C (q a) + b.tangent a) ∈ b.vars ^ 2 := by
  have := complete_square b.vars
  obtain ⟨h, hh⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete b.first
  exact ⟨h, fun a => Ideal.Quotient.eq.mp (DFunLike.congr_fun hh a)⟩

end Parameters
end
end SectionConjecture.LogBound.InverseChart
