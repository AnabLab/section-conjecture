import SectionConjecture.LogBound.PlaneAnchor.LinkAnalytic
import SectionConjecture.LogBound.PlaneAnchor.SectionRays

/-!
# Movement of the quotient from the two corrected factors

Undo the target change of marking in the tensor transport. This gives
a rational matrix along each face path before the quotient is formed,
so the construction does not presuppose a panel on the section.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.LinkFrame

open Matrix CurveAnchor
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection Coefficients
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
open scoped Kronecker

local notation "ψ" => algebraMap ℚ ℚ_[2]
local notation "ρ" => GeneralLinearGroup.map ψ

variable {n : Type} [DecidableEq n] [Fintype n]

/-- The original Hom transport is rational and its matrix intertwines
the corrected markings by the plane change tensored with the identity. -/
theorem pair_transport (B B' K : GL n ℚ) (C C' : GL (Fin 2) ℚ)
    (U : GL n ℚ_[2]) (V : GL (Fin 2) ℚ_[2])
    (hu : ρ B' * U = ρ K * ρ B) (hv : ρ C' * V = ρ C) :
    ∃ T : GL (n × Fin 2) ℚ, glTens (U, glDual V) = ρ T ∧
      (change B' C').val * T.val =
        (K.val ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℚ)) * (change B C).val := by
  let A := glTens (K, (1 : GL (Fin 2) ℚ)) * change B C
  refine ⟨(change B' C')⁻¹ * A, ?_, ?_⟩
  · rw [map_mul, map_inv, eq_inv_mul_iff_mul_eq]
    exact pair B B' K C C' U V hu hv
  · exact congrArg Units.val (mul_inv_cancel_left (change B' C') A)

variable [Current] {S D W U : Hall} {E₀ : Edge S.A W.A} {E : Edge D.A U.A}
    {ι : Pass S D} {k : Pass W U} (h : Strict E₀ E ι.toHom k)
    (a : ∀ s : S.Mark, MarkedRay W E₀ (S.loc s).toRingHom)
    {X : Coeff U n} {L : Coeff U (Fin 2)} {F : S.Mark → LinkFrame n}
    (M : ∀ s, (F s).Lift (s := D.loc (ι.lift s)) X L (sectionRay h a s))

/-- A fixed corrected Legendre marking and a rational plane correction
give the movement needed for descent. The quotient is unchanged on
paths lifted to the marking space. -/
theorem section_motion
    (corrections : ∀ (s t : S.Mark) (p : Path.Homotopic.Quotient (S.loc s) (S.loc t)),
      let r := (sectionRay h a s).up (sectionRay h a t) (ι.sendLift s t (S.sail p))
      ∃ K : GL n ℚ, ρ (M t).B * X.tr _ _ r = ρ K * ρ (M s).B ∧
        ρ (M t).C * L.tr _ _ r = ρ (M s).C ∧
        ∀ γ : Path.Homotopic.Quotient s t, p = γ.map S.loc →
          (F t).Q * (K.val ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℚ)) = (F s).Q) :
    SectionMotion h a M := by
  intro s t p
  obtain ⟨K, hu, hv, fixed⟩ := corrections s t p
  obtain ⟨T, ht, changeT⟩ := pair_transport _ _ _ _ _ _ _ hu hv
  refine ⟨T.val, congrArg Units.val ht, ?_⟩
  intro γ hγ
  unfold Lift.project β
  rw [Matrix.mul_assoc, changeT, ← Matrix.mul_assoc, fixed γ hγ]

end SectionConjecture.LogBound.PlaneAnchor.LinkFrame
