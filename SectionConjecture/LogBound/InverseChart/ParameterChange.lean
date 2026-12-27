import SectionConjecture.Foundations.AbVarBaseChange
import OAI.NumberTheory.Transcendence.Geo.Smooth.RingBasic

/-!
# Ground parameters on the independent chart

Trperiod 981–1013. Extend the chart of the perturbation from the
ground field, keeping both its centre and the exact parameter values.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InverseChart

open SAV AV
open scoped TensorProduct

variable {F : Type} [Field F] {A : AbVar F} (O : OriginChart A)
  (k : Type) [Field k] [Algebra F k]

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- The original centred parameters are still a formal chart on
the base change, independently of the designated slots of the arc. -/
theorem parameters_baseChange {g : ℕ} (a : Fin g → O.R)
    (h : (algebraMap F O.R).FormalChart a ∧ ∀ i, O.origin (a i) = 0) :
    (algebraMap k (O.baseChange (k := k)).R).FormalChart (fun i => (1 : k) ⊗ₜ[F] a i) ∧
      ∀ i, (O.baseChange (k := k)).origin ((1 : k) ⊗ₜ[F] a i) = 0 := by
  refine ⟨h.1.baseChange (S := k) (B := k ⊗[F] O.R) inferInstance, fun i => ?_⟩
  change Chart.liftAlg O.toChart ((Algebra.ofId F k).comp O.origin)
    ((1 : k) ⊗ₜ[F] a i) = 0
  rw [Chart.liftAlg_tmul, AlgHom.comp_apply, h.2, map_zero, mul_zero]

variable {L : Type} [Field L] [Algebra F L] [Algebra k L] [IsScalarTower F k L]

/-- At matching extension field points, evaluating a pulled back
function gives its original value. -/
theorem eval_baseChange (x : (O.baseChange (k := k)).R →ₐ[k] L) (y : O.R →ₐ[F] L)
    (h : (O.baseChange (k := k)).point x = toBaseChange A (O.point y)) (r : O.R) :
    x ((1 : k) ⊗ₜ[F] r) = y r := by
  have hx : x = Chart.liftAlg O.toChart y :=
    (O.baseChange (k := k)).toChart.point_injective
      (h.trans (Chart.baseChange_point O.toChart y).symm)
  rw [hx, Chart.liftAlg_tmul, map_one, one_mul]

/-- Every point of the extended chart projects to the ground chart
and reads the same functions there. -/
theorem exists_eval_baseChange (x : (O.baseChange (k := k)).R →ₐ[k] L) :
    ∃ y : O.R →ₐ[F] L, (O.baseChange (k := k)).point x = toBaseChange A (O.point y) ∧
      ∀ r : O.R, x ((1 : k) ⊗ₜ[F] r) = y r := by
  let y : O.R →ₐ[F] L :=
    (x.restrictScalars F).comp (Algebra.TensorProduct.includeRight : O.R →ₐ[F] k ⊗[F] O.R)
  have hx : x = Chart.liftAlg O.toChart y := by
    apply Algebra.TensorProduct.ext'
    intro c r
    rw [Chart.liftAlg_tmul]
    change x (c ⊗ₜ[F] r) = algebraMap k L c * x ((1 : k) ⊗ₜ[F] r)
    rw [← x.commutes, ← map_mul]
    simp
  refine ⟨y, ?_, fun _ => rfl⟩
  rw [hx]
  exact Chart.baseChange_point O.toChart y

end SectionConjecture.LogBound.InverseChart
