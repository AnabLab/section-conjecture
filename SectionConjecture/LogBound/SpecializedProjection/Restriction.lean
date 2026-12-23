import SectionConjecture.LogBound.Extension.Geometric

/-!
# Restriction of points before specialization

Proposition 12.1 (`prop:two`). Project to the arithmetic variety over
any test ring. This allows us to check an equality on the generic
point of an affine open and then specialize it on the entire open.
-/

open SAV AlgebraicGeometry CategoryTheory Limits

namespace SectionConjecture.LogBound.Projection.Geometry

open AV Counterexample.Coordinates

attribute [local instance] completedAlgebra pullbackGrpObj

noncomputable section

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} (P : Projector G p)
  {R S : Type} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  [Algebra P.F R] [Algebra P.F S]

/-- Forget the lift to the pullback, keeping the arithmetic point. -/
def atRing (h : (algebraMap k R).comp P.incl = algebraMap P.F R)
    (x : (target P).Point R) : P.A.Point R :=
  Additive.ofMul (Over.homMk ((Additive.toMul x).left ≫ pullback.fst P.A.sch.hom (ground P))
    (by
      rw [Category.assoc, pullback.condition, ← Category.assoc]
      change (Additive.toMul x).left ≫ (target P).sch.hom ≫ ground P = _
      rw [← Category.assoc, Over.w]
      exact spec_map_comp_eq h))

/-- Compatibility with ring maps, allowing the two presentations of
the same underlying homomorphism to use different ground fields. -/
theorem atRing_map (h : (algebraMap k R).comp P.incl = algebraMap P.F R)
    (h' : (algebraMap k S).comp P.incl = algebraMap P.F S)
    (f : R →ₐ[k] S) (g : R →ₐ[P.F] S) (he : f.toRingHom = g.toRingHom)
    (x : (target P).Point R) :
    P.A.map g (atRing P h x) = atRing P h' ((target P).map f x) := by
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom g.toRingHom) ≫
      (Additive.toMul x).left ≫ pullback.fst P.A.sch.hom (ground P) =
    (Spec.map (CommRingCat.ofHom f.toRingHom) ≫ (Additive.toMul x).left) ≫ _
  rw [he, Category.assoc]

theorem atRing_completed (x : (target P).Point ℂ_[p]) :
    atRing P (RingHom.ext P.compatible) x = down P x := by
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  exact (down_left P x).symm

end

end SectionConjecture.LogBound.Projection.Geometry
