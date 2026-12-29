import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.Trace.Defs

/-! # Trace of a power series with coefficients in a finite free algebra

This proves C2.3, the coefficientwise trace step of the curve plan on issue #2721.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Adjoint

open scoped PowerSeries

/-- A constant basis remains a basis. In this basis trace is coefficientwise. -/
theorem trace_series {A B I : Type} [CommRing A] [CommRing B] [Algebra A B] [Fintype I]
    (b : Module.Basis I A B) :
    (∃ e : Module.Basis I A⟦X⟧ B⟦X⟧, ∀ i, e i = PowerSeries.C (b i)) ∧
    ∀ (v : B⟦X⟧) (m : ℕ),
      PowerSeries.coeff m (Algebra.trace A⟦X⟧ B⟦X⟧ v) =
        Algebra.trace A B (PowerSeries.coeff m v) := by
  classical
  have coeff_smul_C (f : A⟦X⟧) (x : B) (m : ℕ) :
      PowerSeries.coeff m (f • PowerSeries.C x) = PowerSeries.coeff m f • x := by
    rw [Algebra.smul_def, PowerSeries.algebraMap_apply'', PowerSeries.coeff_mul_C,
      PowerSeries.coeff_map, Algebra.smul_def]
  let F : (I → A⟦X⟧) ≃ₗ[A⟦X⟧] B⟦X⟧ :=
    { toFun := fun f ↦ ∑ i, f i • PowerSeries.C (b i)
      invFun := fun v i ↦ PowerSeries.mk fun m ↦ b.repr (PowerSeries.coeff m v) i
      left_inv := by
        intro f
        funext i
        apply PowerSeries.ext
        intro m
        rw [PowerSeries.coeff_mk, map_sum]
        simp_rw [coeff_smul_C]
        exact congrFun (b.repr_sum_self (fun j ↦ PowerSeries.coeff m (f j))) i
      right_inv := by
        intro v
        apply PowerSeries.ext
        intro m
        simp only [map_sum, coeff_smul_C, PowerSeries.coeff_mk]
        exact b.sum_repr (PowerSeries.coeff m v)
      map_add' := by
        intro f g
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro r f
        simp only [Pi.smul_apply, smul_smul, Finset.smul_sum]
        rfl }
  let e : Module.Basis I A⟦X⟧ B⟦X⟧ := Module.Basis.ofEquivFun F.symm
  have he (i : I) : e i = PowerSeries.C (b i) := by
    change Module.Basis.ofEquivFun F.symm i = _
    rw [Module.Basis.coe_ofEquivFun]
    change (∑ j, (Pi.single i (1 : A⟦X⟧) : I → A⟦X⟧) j • PowerSeries.C (b j)) = _
    simp [Pi.single_apply]
  have hrepr (v : B⟦X⟧) (m : ℕ) (i : I) :
      PowerSeries.coeff m (e.repr v i) = b.repr (PowerSeries.coeff m v) i := by
    simp [e, Module.Basis.ofEquivFun_repr_apply, F, PowerSeries.coeff_mk]
  refine ⟨⟨e, he⟩, ?_⟩
  intro v m
  rw [Algebra.trace_eq_matrix_trace e, Algebra.trace_eq_matrix_trace b]
  simp only [Matrix.trace, map_sum, Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [hrepr, he, PowerSeries.coeff_mul_C]

end SectionConjecture.LogBound.PlaneAnchor.Adjoint
