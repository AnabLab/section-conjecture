import SectionConjecture.LogBound.PlaneAnchor.PlaneChart
import SectionConjecture.LogBound.PlaneAnchor.PlaneBlock

/-!
# Extending a full-face link to arbitrary multiplier edges

The base of each edge factors through the full face at time zero.
Pull the universal link along that factorization, retaining the prescribed
pass to the original base. The strict square then gives the required link.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent Coefficients FlagGeneration.CurveDetection
open CurveAnchor

variable [Current] {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} [Finite ι] [Finite τ] {S : AffineChart E} {z : ι → S.A}
    {F : MvPolynomial (Option τ) S.A} {D : Hall}
    {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- One multiplier on the full face suffices for all edges and all source markings. -/
theorem links_of_multiplier (hz : Charted E z) (P : PlaneChart S z F)
    (Y : Panel 2 S.H m) (X : Coeff P.star.U.H n) (R : Coeff P.star.U.H (Fin 2))
    {ρ : P.Y.A →+* D.A} (π : Pass D S.H)
    (M : Multiplier (Y := P.Y) (P.p (MvPolynomial.X none)) D ρ)
    (ht : (Polynomial.eval₂RingHom (algebraMap ℚ P.Y.A) (P.p (MvPolynomial.X none))).Smooth)
    (h0 : ρ (P.p (MvPolynomial.X none)) = 0)
    (factor : ∀ {H U : Hall} (e : Edge H.A U.A) (g : Pass H S.H) (a : P.Y.A →+* e.A),
      g.ψ = (e.base.comp a).comp P.x.ψ → e.base (a (P.p (MvPolynomial.X none))) = 0 →
      ∃ k : Hom H D, k.ψ.comp ρ = e.base.comp a ∧ π.toHom.comp k = g.toHom)
    (pull : ∀ {H : Hall} {L : Coeff M.star.U.H (n × Fin 2)} (k : Pass H D) (g : Pass H S.H),
      (π.comp k).ψ = g.ψ → Link (M.edge ht h0) L (Hom.id D) (Y.pull π) →
      Nonempty (Link (M.edge ht h0) L k.toHom (Y.pull g)))
    (universal : ∀ l : Pass M.star.U.H P.star.U.H,
      l.ψ.comp P.star.loc.ψ = M.star.loc.ψ.comp M.i.ψ →
      Nonempty (Link (M.edge ht h0) ((block X R).pull l) (Hom.id D) (Y.pull π))) :
    Links Y (PlaneChart.induction S z F hz P) X R := by
  intro H U e f g a ho hg d hd h1 he
  have h := e.zero
  rw [he, map_mul, h1, mul_one] at h
  obtain ⟨k, hk, kg⟩ := factor e g a hg h
  obtain ⟨p, rfl⟩ := k.exists_pass
  refine M.link ht h0 P.star (block X R) (Y.pull g) f p.toHom a ho hk d hd h1 he ?_
  intro l hl
  obtain ⟨u⟩ := universal l hl
  exact pull p g (congrArg Hom.ψ kg) u

end SectionConjecture.LogBound.PlaneAnchor
