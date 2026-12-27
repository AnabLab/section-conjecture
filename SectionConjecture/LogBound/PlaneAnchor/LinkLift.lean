import SectionConjecture.LogBound.PlaneAnchor.LinkFrame

/-!
# Two corrected lifts on one linked ray

The local expansions and the transport on each factor use the same rational
changes of marking. Both expansions use one corrected logarithm, since both
coordinate maps have the same transverse time on the multiplier chart.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.LinkFrame

open Matrix Filter
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection Coefficients
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
open scoped unitInterval Topology Matrix.Norms.Elementwise Kronecker

variable [Current] {H U : Hall} {e : Edge H.A U.A} {n : Type} [DecidableEq n] [Fintype n]
    (F : LinkFrame n) (X : Coeff U n) (R : Coeff U (Fin 2)) {s : H.Pt}

local notation "ψ" => algebraMap ℚ ℚ_[2]
local notation "σ" => algebraMap ℚ ℂ

/-- A correction, its two expansions and the corresponding inertia equations. -/
structure Lift (a : MarkedRay U e s.toRingHom) where
  B : GL n ℚ
  C : GL (Fin 2) ℚ
  z : I → ℂ
  u : I → Matrix n n ℂ
  v : I → Matrix (Fin 2) (Fin 2) ℂ
  left : ∀ᶠ i in 𝓝[>] (0 : I),
    B.val.map σ * (X.P (a.lift i)).val = (1 + z i • (F.D.val - 1).map σ) * u i
  right : ∀ᶠ i in 𝓝[>] (0 : I),
    C.val.map σ * (R.P (a.lift i)).val = (1 + z i • (F.L.val - 1).map σ) * v i
  limU : Tendsto u (𝓝[>] 0) (𝓝 F.U.val)
  limV : Tendsto v (𝓝[>] 0) (𝓝 F.V.val)
  plane : GeneralLinearGroup.map ψ B * X.tr _ _ a.inertia =
    GeneralLinearGroup.map ψ F.D⁻¹ * GeneralLinearGroup.map ψ B
  legendre : GeneralLinearGroup.map ψ C * R.tr _ _ a.inertia =
    GeneralLinearGroup.map ψ F.L⁻¹ * GeneralLinearGroup.map ψ C

variable {F X R} {a : MarkedRay U e s.toRingHom} (M : F.Lift X R a)

/-- The projection from the original markings, before extension of scalars. -/
def Lift.project := F.β M.B M.C

/-- Corrected periods mapped to the entire marked Hom matrix. -/
theorem Lift.complex (i : I) :
    M.project.map σ * ((block X R).P (a.lift i)).val =
      F.Q.map σ * ((GeneralLinearGroup.map σ M.B).val ⊗ₖ
        (GeneralLinearGroup.map σ M.C).invᵀ) *
        ((X.P (a.lift i)).val ⊗ₖ (R.P (a.lift i)).invᵀ) := by
  rw [project, map_beta]
  rfl

/-- The signed exponential in the chosen basis before conjugation. -/
def back (F : LinkFrame n) : Matrix (n × Fin 2) (n × Fin 2) ℚ :=
  1 + (-1 : ℚ) • F.N + ((-1 : ℚ) ^ 2 / 2) • F.N ^ 2

end SectionConjecture.LogBound.PlaneAnchor.LinkFrame
