import SectionConjecture.LogBound.PlaneAnchor.ContinuedFrame
import SectionConjecture.LogBound.PlaneAnchor.LimitFiltration

/-!
# The section fibre in the continued marking
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.LinkFrame

open Matrix CurveAnchor
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection Coefficients
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open scoped Matrix.Norms.Elementwise Kronecker

variable [Current] {S D W U : Hall} {n : Type} [DecidableEq n] [Fintype n]
    {E : Edge D.A U.A} {E₀ : Edge S.A W.A} {ι : Pass S D} {k : Pass W U}
    {X : Coeff U n} {L : Coeff U (Fin 2)} {F : D.Mark → LinkFrame n}

local notation "ψ" => algebraMap ℚ ℚ_[2]
local notation "φ" => algebraMap ℚ ℂ

open OAI.NumberTheory.Transcendence Groups PeriodBounds.FlagInterpolation
open LimitColumns LimitFrame

variable (C : Continuation F) {d : n → ℤ}

/-- A limit in the continued plane marking before the Legendre shear.
The central classes are tested on the kernel of the same logarithm. -/
structure PlaneFiber (C : Continuation F) (u : D.Mark) (d : n → ℤ) where
  M : MHS n
  weight : M.W = LimitWeight.weight (C.N.map φ).mulVecLin
  flag : M.F = push (F u).continued (std d)
  lower : ∀ i, (M.W i).map (C.N.map φ).mulVecLin ≤ M.W (i - 1)

omit [Current] in
/-- Conjugating the plane turn keeps its logarithm square zero. -/
theorem Continuation.square (u : D.Mark) : (C.N.map φ).mulVecLin ^ 2 = 0 := by
  have sq : C.N ^ 2 = 0 := by
    rw [← C.logarithm u, pow_two, Matrix.mul_assoc, ← Matrix.mul_assoc (F u).g.inv,
      ← Matrix.mul_assoc (F u).g.inv, (F u).g.inv_val, Matrix.one_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (F u).g.inv,
      ← pow_two, (F u).sd, Matrix.zero_mul, Matrix.mul_zero]
  rw [pow_two, Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, ← Matrix.map_mul, ← pow_two, sq,
    Matrix.map_zero _ (map_zero _)]
  exact Matrix.mulVecLin_zero

omit [Current] in
/-- Apply the quotient flag calculation to the continued regular matrix.
Retain equality of both induced flags on the central kernel. -/
theorem Continuation.fiber (law : ProjectionLaw n) {u : D.Mark} (M : PlaneFiber C u d)
    {b c : ℂ} (hc : c ≠ 0)
    (hj : C.V.val *ᵥ (c • ![-b, 1]) = fun i => (C.j i : ℂ)) :
    ∃ Y : MHS n, Y.W = LimitWeight.weight (C.N.map φ).mulVecLin ∧
      Y.F = push ((F u).value * put ℂ n 1) (std d) ∧
      ∀ p, (Y.F p).comap (LinearMap.ker (C.N.map φ).mulVecLin).subtype =
        (M.M.F p).comap (LinearMap.ker (C.N.map φ).mulVecLin).subtype := by
  obtain ⟨Y, hw, hf, hk⟩ := LimitComparison.quotient_flag M.M (C.N.map φ)
    (F u).continued C.V _ (fun i => (C.k i : ℂ)) C.a b hc hj (C.square u) M.lower d M.flag
  rw [C.value law u]
  exact ⟨Y, hw.trans M.weight, hf, hk⟩

end SectionConjecture.LogBound.PlaneAnchor.LinkFrame
