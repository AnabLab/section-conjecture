import SectionConjecture.LogBound.MarkedCentres.Geometric

/-!
# The ordinary centre under the receiver embedding

Pull the equality of geometric points in (12.5) back to the local field.
-/

namespace SectionConjecture.LogBound.MarkedAgreement

noncomputable section

open SAV CategoryTheory AlgebraicGeometry Limits
open OAI.NumberTheory.Transcendence PeriodBounds.ExactCosts
open Projection Projection.Geometry AV Counterexample.Coordinates
open scoped MonObj
attribute [local instance] completedAlgebra pullbackGrpObj

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {P : Projector G p}
  {L : Type} [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L] [Algebra P.F L]

/-- Pull the geometric equality over the ordinary closure back along
any receiver with the recorded restriction. The ground field need
not be fixed on the algebraic closure. -/
theorem pull (inclQ : k →+* qbar) (w : qbar →+* ℂ_[p]) (φ : L →ₐ[P.F] ℂ_[p])
    (q : P.A.Point L) (Q : (target P).Point k) (v : P.A.Point ℂ_[p])
    (h : Spec.map (CommRingCat.ofHom (subq L)) ≫ (Additive.toMul q).left =
      Spec.map (CommRingCat.ofHom inclQ) ≫ (Additive.toMul Q).left ≫
        pullback.fst P.A.sch.hom (ground P))
    (he : φ.toRingHom = w.comp (subq L))
    (hv : P.A.map φ q = v) :
    Spec.map (CommRingCat.ofHom (w.comp inclQ)) ≫ (Additive.toMul Q).left ≫
      pullback.fst P.A.sch.hom (ground P) = (Additive.toMul v).left := by
  rw [← spec_map_comp_eq (f := inclQ) (g := w) rfl, Category.assoc, ← h,
    ← Category.assoc, spec_map_comp_eq he.symm]
  exact congrArg (fun x => (Additive.toMul x).left) hv

end
end SectionConjecture.LogBound.MarkedAgreement
