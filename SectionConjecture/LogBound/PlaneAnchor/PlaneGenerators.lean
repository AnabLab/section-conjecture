import OAI.NumberTheory.Transcendence.Geo.Point.Cart
import OAI.NumberTheory.Transcendence.Geo.An.Polynomial
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Global
import Mathlib.Algebra.Category.Ring.Topology

/-!
# Plane generators after base change

Two coordinates generating an affine algebra still generate it after arbitrary base change.
This is C2.6 of the log bound plan, as stated in issue #3435.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneTest

open AlgebraicGeometry

/-- Two affine coordinates generating the plane algebra generate it after
arbitrary base change, in the specified cartesian square. -/
theorem plane_generators {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    {V : SchFT R} [IsAffine V.X] {Y : SchFT S} (b : SFT.Cart (Sp.map φ) Y V)
    (x y : Γ(V.X, ⊤))
    (gen : Function.Surjective (MvPolynomial.eval₂Hom (Sp.adj V.π) ![x, y])) :
    IsAffine Y.X ∧ Function.Surjective (MvPolynomial.eval₂Hom (Sp.adj Y.π)
      ![b.hom.appTop.hom x, b.hom.appTop.hom y]) := by
  have hY : IsAffine Y.X := IsAffine.of_isPullback b.pb
  refine ⟨hY, ?_⟩
  let f := MvPolynomial.eval₂Hom (Sp.adj Y.π)
    ![b.hom.appTop.hom x, b.hom.appTop.hom y]
  have hφ : b.hom.appTop.hom.comp (Sp.adj V.π) = (Sp.adj Y.π).comp φ := by
    ext r
    change b.hom.appTop (Sp.adj V.π r) = Sp.adj Y.π (φ r)
    rw [← Sp.adj_comp, b.pb.w, Sp.adj_comp_map]
  have heval (p : MvPolynomial (Fin 2) R) :
      f (MvPolynomial.map φ p) =
        b.hom.appTop.hom (MvPolynomial.eval₂Hom (Sp.adj V.π) ![x, y] p) := by
    dsimp only [f]
    rw [MvPolynomial.eval₂Hom_map_hom, MvPolynomial.map_eval₂Hom, hφ]
    apply MvPolynomial.eval₂Hom_congr rfl ?_ rfl
    funext i
    fin_cases i <;> rfl
  change Function.Surjective f
  apply RingHom.range_eq_top.mp
  apply top_unique
  rw [← CommRingCat.closure_range_union_range_eq_top_of_isPushout
    (isPushout_appTop_of_isPullback b.pb), Subring.closure_le]
  rintro z (⟨a, rfl⟩ | ⟨a, rfl⟩)
  · obtain ⟨p, rfl⟩ := gen a
    exact ⟨MvPolynomial.map φ p, heval p⟩
  · obtain ⟨s, rfl⟩ := Sp.global.surjective a
    exact ⟨MvPolynomial.C s, MvPolynomial.eval₂Hom_C _ _ s⟩

end SectionConjecture.LogBound.PlaneTest
