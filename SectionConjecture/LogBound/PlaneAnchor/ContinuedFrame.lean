import SectionConjecture.LogBound.PlaneAnchor.SectionPeriod

/-!
# The regular comparison in a continued plane marking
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

open LimitColumns

/-- The regular period matrix in the continued plane marking. -/
def continued (G : LinkFrame n) := G.g.val.map φ * G.U.val

/-- A continuation of the local frames with one fixed rational logarithm.
The Legendre sector does not vary with the point of the face. -/
structure Continuation (F : D.Mark → LinkFrame n) where
  N : Matrix n n ℚ
  logarithm : ∀ u, (F u).g.val * ((F u).D.val - 1) * (F u).g.inv = N
  period : Continuous (fun u => (F u).continued)
  j : Fin 2 → ℚ
  k : Fin 2 → ℚ
  a : ℚ
  V : GL (Fin 2) ℂ
  same : ∀ u, (F u).j = j ∧ (F u).k = k ∧ (F u).a = a ∧ (F u).V = V

/-- Equivariance of the quotient under a change of plane marking. -/
def ProjectionLaw (n : Type) [Fintype n] [DecidableEq n] : Prop :=
  ∀ (A D : Matrix n n ℚ) (g : GL n ℚ), g.val * A * g.inv = D →
    ∀ (j k : Fin 2 → ℚ) (a : ℚ) (U : Matrix n n ℂ) (V : Matrix (Fin 2) (Fin 2) ℂ),
    (g.val * projection A j k a).map φ * (U ⊗ₖ V) =
      projection (D.map φ) (fun i => (j i : ℂ)) (fun i => (k i : ℂ)) (a : ℂ) *
        ((g.val.map φ * U) ⊗ₖ V)

namespace Continuation

variable (C : Continuation F)

omit [Current] in
theorem value (law : ProjectionLaw n) (u : D.Mark) :
    (F u).value =
      projection (C.N.map φ) (fun i => (C.j i : ℂ)) (fun i => (C.k i : ℂ)) (C.a : ℂ) *
        ((F u).continued ⊗ₖ C.V.invᵀ) := by
  obtain ⟨hj, hk, ha, hv⟩ := C.same u
  rw [LinkFrame.value, Q, law _ _ _ (C.logarithm u), hj, hk, ha, hv]
  rfl

include C in
omit [Current] in
/-- This continuity is used for descent before a target panel exists. -/
theorem continuous (law : ProjectionLaw n) : Continuous (fun u => (F u).value) := by
  simp_rw [C.value law]
  apply Continuous.matrix_mul continuous_const
  refine continuous_matrix fun i j => ?_
  simp only [kroneckerMap_apply]
  exact (C.period.matrix_elem i.1 j.1).mul continuous_const

end Continuation

end SectionConjecture.LogBound.PlaneAnchor.LinkFrame
