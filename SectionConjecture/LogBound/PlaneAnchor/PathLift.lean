import SectionConjecture.LogBound.PlaneAnchor.LinkBetti

/-!
# The regular matrix transported between two rays

The strip marking supplies the change of the plane factor at every
position on a face path. On both ends this is the same correction as
the one entering the arithmetic transport. The Legendre frame stays
fixed along the face.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.LinkFrame

open Matrix CurveAnchor
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection Coefficients
open scoped unitInterval Kronecker Matrix.Norms.Elementwise

local notation "φ" => algebraMap ℚ ℂ
local notation "ρ" => GeneralLinearGroup.map (algebraMap ℚ ℚ_[2])

variable {n : Type} [DecidableEq n] [Fintype n]

/-- Rational constancy in a path of marks, before the quotient has
acquired its arithmetic system. -/
def SectionLaw (n : Type) [DecidableEq n] [Fintype n] : Prop :=
  ∀ (Q : I → Matrix n (n × Fin 2) ℚ) (B : I → GL n ℚ) (R : I → GL n ℂ),
    Continuous (fun i => (R i).val) → ∀ V : GL (Fin 2) ℂ,
    Continuous (fun i => (Q i).map φ * (((B i).val.map φ * (R i).val) ⊗ₖ V.invᵀ)) →
    Q 1 * ((B 1 * (B 0)⁻¹).val ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℚ)) = Q 0

variable [Current] {H U : Hall} {e : Edge H.A U.A} {s t : H.Mark}
    {F : H.Mark → LinkFrame n} {X : Coeff U n} {L : Coeff U (Fin 2)}
    {a : MarkedRay U e (H.eval s)} {b : MarkedRay U e (H.eval t)}

/-- The two endpoint equations in the marking of a single lifted strip. -/
structure PathLift (F : H.Mark → LinkFrame n)
    (M : (F s).Lift X L a) (M' : (F t).Lift X L b) (p : Path (H.loc s) (H.loc t)) where
  R : I → GL n ℂ
  cont : Continuous (fun i => (R i).val)
  B : I → GL n ℚ
  regular : ∀ i m, H.loc m = p i → (B i).val.map φ * (R i).val = (F m).U.val
  plane : ρ M'.B * X.tr _ _ (a.up b (H.sail ⟦p⟧)) = ρ (B 1 * (B 0)⁻¹) * ρ M.B
  legendre : ρ M'.C * L.tr _ _ (a.up b (H.sail ⟦p⟧)) = ρ M.C

variable {M : (F s).Lift X L a} {M' : (F t).Lift X L b}
    {p : Path (H.loc s) (H.loc t)}

/-- In the section marking the projected regular matrix is continuous.
This calculation uses no transport on the target. -/
theorem PathLift.fixed (A : PathLift F M M' p) (law : SectionLaw n)
    (q : Path s t) (hq : ∀ i, H.loc (q i) = p i) (hc : Continuous (fun i => (F (q i)).value))
    (V : GL (Fin 2) ℂ) (hv : ∀ m, (F m).V = V) :
    (F t).Q * ((A.B 1 * (A.B 0)⁻¹).val ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℚ)) = (F s).Q := by
  have h := law (fun i => (F (q i)).Q) A.B A.R A.cont V
  rw [q.source, q.target] at h
  apply h
  refine hc.congr fun i => ?_
  rw [value, A.regular i _ (hq i), hv]

/-- After descent, the full face path compares the quotient in the
prescribed markings at both ends. -/
theorem PathLift.agrees (A : PathLift F M M' p) {Y : Panel 2 H n}
    (Z : Face Y F) (law : PathLaw Y (fun m => (F m).Q)) (hY : Continuous Y.P)
    (V : GL (Fin 2) ℂ) (hv : ∀ m, (F m).V = V) :
    Agrees (s := s) (t := t) (block X L).toArithmeticSystem
      Y.toArithmeticSystem a b M.project M'.project (H.sail ⟦p⟧) :=
  M.analytic M' Y ⟦p⟧ _ (Z.betti law hY p A.R A.cont A.B A.regular V hv)
    A.plane A.legendre

end SectionConjecture.LogBound.PlaneAnchor.LinkFrame
