import SectionConjecture.LogBound.MarkedCentres.Field
import SectionConjecture.LogBound.Extension.Geometric

/-!
# Agreement over the ordinary algebraic closure

Equations (12.4)–(12.5). Transport the projected local
equality to the ordinary algebraic field, retaining the
original marking and both projections of the fibre product.
-/

namespace SectionConjecture.LogBound.MarkedCentres

noncomputable section

open SAV CategoryTheory AlgebraicGeometry Limits
open OAI.NumberTheory.Transcendence PeriodBounds.ExactCosts
open Projection Projection.Geometry AV Counterexample.Coordinates
open scoped MonObj
attribute [local instance] completedAlgebra pullbackGrpObj

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {P : Projector G p}
  {L : Type} [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L] [Algebra P.F L]
  {τ : L →+* ℂ_[p]} (e : Extension k τ)

/-- A local equality at the prescribed representative descends
to equality of the points over k after projecting to the
original arithmetic target. -/
theorem descend (q : P.A.Point L) (Q : (target P).Point k) (φ : L →ₐ[P.F] ℂ_[p])
    (he : φ.toRingHom = τ)
    (h : P.A.map φ q = down P ((target P).map (Algebra.ofId k ℂ_[p]) Q)) :
    Spec.map (CommRingCat.ofHom e.toK) ≫ (Additive.toMul q).left =
      (Additive.toMul Q).left ≫ pullback.fst P.A.sch.hom (ground P) := by
  apply (cancel_epi (Spec.map (CommRingCat.ofHom (algebraMap k ℂ_[p])))).mp
  rw [← Category.assoc, spec_map_comp_eq e.local_eq, ← he]
  have hh := congrArg (fun x => (Additive.toMul x).left) h
  rw [down_left] at hh
  change Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ (Additive.toMul q).left =
    (Spec.map (CommRingCat.ofHom (algebraMap k ℂ_[p])) ≫ (Additive.toMul Q).left) ≫ _ at hh
  exact hh.trans (Category.assoc _ _ _)

/-- Over the ordinary algebraic closure the point is exactly
the one recorded on the original sample. This holds before a
complex embedding has been chosen. -/
theorem ordinary (q : P.A.Point L) (Q : (target P).Point k) (φ : L →ₐ[P.F] ℂ_[p])
    (he : φ.toRingHom = τ)
    (h : P.A.map φ q = down P ((target P).map (Algebra.ofId k ℂ_[p]) Q)) :
    Spec.map (CommRingCat.ofHom (subq L)) ≫ (Additive.toMul q).left =
      Spec.map (CommRingCat.ofHom e.toQ) ≫ (Additive.toMul Q).left ≫
        pullback.fst P.A.sch.hom (ground P) := by
  rw [← descend e q Q φ he h, ← Category.assoc, spec_map_comp_eq e.marked]

end
end SectionConjecture.LogBound.MarkedCentres
