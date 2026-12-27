import SectionConjecture.LogBound.PlaneAnchor.LinkLift
import SectionConjecture.LogBound.PlaneAnchor.SectionLegs
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Polarizations.BettiTransport

/-!
# Analytic transport of the two corrected factors

Along a face path the Legendre regular marking is fixed. The change of
the plane marking acts on the quotient by rational Betti transport.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.LinkFrame

open Matrix CurveAnchor
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection Coefficients
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
open scoped Kronecker

variable {n : Type} [DecidableEq n] [Fintype n]

local notation "ψ" => algebraMap ℚ ℚ_[2]
local notation "ι" => GeneralLinearGroup.map ψ

/-- Tensor the two corrected transports before passing to the quotient. -/
theorem pair (B B' K : GL n ℚ) (C C' : GL (Fin 2) ℚ)
    (U : GL n ℚ_[2]) (V : GL (Fin 2) ℚ_[2])
    (hu : ι B' * U = ι K * ι B) (hv : ι C' * V = ι C) :
    ι (change B' C') * glTens (U, glDual V) =
      ι (glTens (K, (1 : GL (Fin 2) ℚ)) * change B C) := by
  rw [change, change, map_mul, map_glTens, map_glTens, map_glTens, map_one,
    map_glDual, map_glDual, ← map_mul glTens, ← map_mul glTens]
  simp only [Prod.mk_mul_mk, ← map_mul glDual, hu, hv, one_mul]

variable [Current] {H U : Hall} {e : Edge H.A U.A} {s t : H.Mark}
    {F G : LinkFrame n} {X : Coeff U n} {R : Coeff U (Fin 2)}
    {a : MarkedRay U e (H.eval s)} {b : MarkedRay U e (H.eval t)}

/-- The projected arithmetic equation along a path, using the same two
corrections as in the period and inertia equations. -/
theorem Lift.analytic (M : F.Lift X R a) (M' : G.Lift X R b)
    (Y : Panel 2 H n) (p : Path.Homotopic.Quotient (H.loc s) (H.loc t)) (K : GL n ℚ)
    (hp : (Y.betti s t p).val * F.Q = G.Q * (K.val ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℚ)))
    (hu : ι M'.B * X.tr _ _ (a.up b (H.sail p)) = ι K * ι M.B)
    (hv : ι M'.C * R.tr _ _ (a.up b (H.sail p)) = ι M.C) :
    Agrees (s := s) (t := t) (block X R).toArithmeticSystem Y.toArithmeticSystem
      a b M.project M'.project (H.sail p) := by
  have h := congrArg Units.val (pair _ _ _ _ _ _ _ hu hv)
  change (change M'.B M'.C).val.map ψ *
    ((block X R).tr _ _ (a.up b (H.sail p))).val =
    ((K.val ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℚ)) * (change M.B M.C).val).map ψ at h
  unfold Agrees Lift.project β
  rw [← Y.map_betti, Matrix.map_mul, Matrix.map_mul,
    Matrix.mul_assoc (G.Q.map ψ), h]
  rw [← Matrix.mul_assoc]
  have eq : (ι (Y.betti s t p)).val * F.Q.map ψ =
      G.Q.map ψ * (K.val ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℚ)).map ψ := by
    have e := congrArg (fun Z => Z.map ψ) hp
    simp only [Matrix.map_mul] at e
    exact e
  rw [eq, Matrix.mul_assoc, Matrix.map_mul]

end SectionConjecture.LogBound.PlaneAnchor.LinkFrame
