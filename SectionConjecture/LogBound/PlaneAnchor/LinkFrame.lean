import SectionConjecture.LogBound.PlaneAnchor.LimitColumns
import SectionConjecture.LogBound.PlaneAnchor.PlaneBlock
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodOperations

/-!
# The quotient in fixed face coordinates

The positive turns and the two regular values are selected on the two
charts over a face mark. Only the changes into these markings depend
on the incoming ray. All three comparison laws use one projection.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open Matrix LimitColumns
open OAI.NumberTheory.Transcendence Groups
open scoped Kronecker

/-- The marked residue data at a point of the face. The columns j and k
are ordered with the invariant line first. The matrix g changes from the
quotient in these coordinates to the target marking. -/
structure LinkFrame (n : Type) [DecidableEq n] [Fintype n] where
  D : GL n ℚ
  L : GL (Fin 2) ℚ
  sd : (D.val - 1) ^ 2 = 0
  sl : (L.val - 1) ^ 2 = 0
  j : Fin 2 → ℚ
  k : Fin 2 → ℚ
  a : ℚ
  basis : IsUnit (frame j k)
  ne : a ≠ 0
  fix : (L.val - 1) *ᵥ j = 0
  step : (L.val - 1) *ᵥ k = a • j
  g : GL n ℚ
  U : GL n ℂ
  V : GL (Fin 2) ℂ

namespace LinkFrame

variable {n : Type} [DecidableEq n] [Fintype n] (F : LinkFrame n)

/-- Hom logarithm in the corrected markings. -/
def N := homLog (F.D.val - 1) (F.L.val - 1)

/-- The quotient before changing the two source markings. -/
def Q := F.g.val * projection (F.D.val - 1) F.j F.k F.a

/-- Rational action on the two source markings. -/
def change (B : GL n ℚ) (C : GL (Fin 2) ℚ) := glTens (B, glDual C)

/-- The actual rational matrix on a marked ray. -/
def β (B : GL n ℚ) (C : GL (Fin 2) ℚ) := F.Q * (change B C).val

/-- The regular value of the projected comparison in the target marking. -/
def value := F.Q.map (algebraMap ℚ ℂ) * (F.U.val ⊗ₖ F.V.invᵀ)

theorem cube : F.N ^ 3 = 0 :=
  (columns F.sd F.basis F.ne F.fix F.step).cube

theorem kill : F.Q * F.N = 0 := by
  unfold Q N
  rw [Matrix.mul_assoc, (columns F.sd F.basis F.ne F.fix F.step).kill, Matrix.mul_zero]

theorem kill_complex :
    F.Q.map (algebraMap ℚ ℂ) * homLog ((F.D.val - 1).map (algebraMap ℚ ℂ))
      ((F.L.val - 1).map (algebraMap ℚ ℂ)) = 0 := by
  rw [← map_homLog, ← Matrix.map_mul, ← N, F.kill, Matrix.map_zero _ (map_zero _)]

variable {K : Type} [Field K]

/-- Scalar extension of the projection keeps the same inverse transpose. -/
theorem map_beta (B : GL n ℚ) (C : GL (Fin 2) ℚ) (σ : ℚ →+* K) :
    (F.β B C).map σ = F.Q.map σ *
      ((GeneralLinearGroup.map σ B).val ⊗ₖ (GeneralLinearGroup.map σ C).invᵀ) := by
  rw [β, Matrix.map_mul, change]
  congr 1
  exact congrArg Units.val (map_glTens σ B (glDual C))

end LinkFrame
end SectionConjecture.LogBound.PlaneAnchor
