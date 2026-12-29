import SectionConjecture.LogBound.PlaneAnchor.StripPoints
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Projecting a multiplier ray to the plane coordinates

Evaluating the transverse variable last agrees with simultaneous evaluation
of the full set of coordinates. Thus the projection of a multiplier ray
provides a face ray for the same chart used by the marked strips.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Transport

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent FlagGeneration.CurveDetection
open CurveAnchor MvPolynomial
open scoped unitInterval

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} [Finite τ] {S : AffineChart E} {z : ι → S.A}
    {F : MvPolynomial (Option τ) S.A}
    (π : Pass (polyChart S τ).H S.H)
    (hπ : π.ψ = (MvPolynomial.C : S.A →+* MvPolynomial τ S.A))

include hπ

/-- Evaluating the plane time last gives the same point as simultaneous evaluation. -/
theorem stripEval_eq (d : (polyChart S τ).H.Pt) (w : ℂ) :
    stripEval π d w = (Polynomial.eval₂RingHom d.toRingHom w).comp
      (optionEquivLeft S.A τ).toAlgHom.toRingHom := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun j => ?_)
  · rw [stripEval, eval₂Hom_C]
    change d (π.ψ r) = Polynomial.eval₂ d.toRingHom w (optionEquivLeft S.A τ (C r))
    rw [hπ, optionEquivLeft_C]
    exact (Polynomial.eval₂_C (a := (C r : MvPolynomial τ S.A)) d.toRingHom w).symm
  · rw [stripEval, eval₂Hom_X']
    change _ = Polynomial.eval₂ d.toRingHom w (optionEquivLeft S.A τ (X j))
    cases j with
    | none =>
      rw [optionEquivLeft_X_none]
      exact (Polynomial.eval₂_X d.toRingHom w).symm
    | some j =>
      rw [optionEquivLeft_X_some]
      exact (Polynomial.eval₂_C (a := (X j : MvPolynomial τ S.A)) d.toRingHom w).symm

/-- At time zero the plane point is exactly its restriction along the face map. -/
theorem stripEval_zero (P : PlaneChart S z F) (ρ : P.Y.A →+* (polyChart S τ).A)
    (hρ : ∀ f, ρ (P.p f) =
      aeval (R := S.A) (OAI.AlgebraicGeometry.ZilberPink.Transport.splice
        (MvPolynomial.X : τ → MvPolynomial τ S.A) 0) f)
    (d : (polyChart S τ).H.Pt) :
    stripEval π d 0 = (d.toRingHom.comp ρ).comp P.p.toRingHom := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun j => ?_)
  · rw [stripEval, eval₂Hom_C]
    change d (π.ψ r) = d (ρ (P.p (C r)))
    rw [hπ, hρ, aeval_C]
    rfl
  · rw [stripEval, eval₂Hom_X']
    change _ = d.toRingHom (ρ (P.p (X j)))
    rw [hρ, aeval_X]
    cases j with
    | none => exact (map_zero d.toRingHom).symm
    | some j => rfl

/-- Retain the full face path and the multiplier projection on the given ray. -/
theorem FaceRay.of_multiplier_face (P : PlaneChart S z F)
    {ρ : P.Y.A →+* (polyChart S τ).A}
    (M : Multiplier (P.p (MvPolynomial.X none)) (polyChart S τ).H ρ)
    (ht : (Polynomial.eval₂RingHom (algebraMap ℚ P.Y.A) (P.p (MvPolynomial.X none))).Smooth)
    (h0 : ρ (P.p (MvPolynomial.X none)) = 0) {x : (polyChart S τ).H.Pt}
    (a : MarkedRay M.star.U.H (M.edge ht h0) x.toRingHom)
    (project : ∃ (d : C(I, (polyChart S τ).H.Pt)) (δ : C(I, ℂ)),
      d 0 = x ∧ δ 0 = 1 ∧
      (∀ i, δ i = a.ray.point i M.δ) ∧ (∀ i, δ i ≠ 0) ∧
      (∀ i (g : MvPolynomial τ S.A), d i g =
        a.ray.point i (M.i.ψ (P.p (rename some g)))) ∧
      ∀ i (f : MvPolynomial (Option τ) S.A),
        a.ray.point i (M.i.ψ (P.p f)) =
          Polynomial.eval₂ (d i).toRingHom (a.ray.point i (M.edge ht h0).t / δ i)
            (optionEquivLeft S.A τ f)) :
    Nonempty (FaceRay (D := (polyChart S τ).H) (U := M.star.U.H)
      (M.edge ht h0) M.δ (M.i.ψ.comp P.p.toRingHom) (stripEval π) a) := by
  obtain ⟨d, δ, hd, -, hδ, -, -, hp⟩ := project
  refine ⟨⟨d, hd, fun i => ?_⟩⟩
  rw [stripEval_eq π hπ, ← hδ i]
  exact RingHom.ext (hp i)

end SectionConjecture.LogBound.PlaneAnchor.Transport
