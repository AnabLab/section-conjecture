import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.GmAn
import OAI.NumberTheory.Transcendence.Geo.An.Eval
import OAI.NumberTheory.Transcendence.Geo.An.Polynomial
import OAI.NumberTheory.Transcendence.Geo.Point.Cart

/-!
# Detecting convergence in an affine plane family

The parameter and two generating global coordinates embed the complex points of the total
affine family into their product. This is C2.6 of the plan on issue #2721, requested in #3457.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneTest

open AlgebraicGeometry Topology

/-- On the total affine chart, analytic convergence is detected by the
parameter and the two generating coordinates, including over a nodal fibre. -/
theorem plane_embedding {R : Type} [CommRing R] (V : SchFT R) [IsAffine V.X]
    (x y : Γ(V.X, ⊤))
    (gen : Function.Surjective (MvPolynomial.eval₂Hom (Sp.adj V.π) ![x, y])) :
    IsEmbedding (fun u : V.X.pt ℂ => (V.π.pt u, u.evalΓ x, u.evalΓ y)) := by
  have hΓ : IsEmbedding (fun u : V.X.pt ℂ ↦ (u.evalΓ : Γ(V.X, ⊤) → ℂ)) := by
    simpa only [Function.comp_def, Scheme.pt.toRingHom_pt_toSpecΓ] using
      (Sp.isEmbedding_toRingHom Γ(V.X, ⊤)).comp V.X.toSpecΓ.isEmbedding_pt
  let e := MvPolynomial.eval₂Hom (Sp.adj V.π) ![x, y]
  let F : ((Sp R).pt ℂ × ℂ × ℂ) → MvPolynomial (Fin 2) R → ℂ :=
    fun v P ↦ MvPolynomial.eval₂Hom v.1.toRingHom ![v.2.1, v.2.2] P
  have hF : Continuous F := by
    apply continuous_pi
    intro P
    induction P using MvPolynomial.induction_on with
    | C r =>
      simp only [F, MvPolynomial.eval₂Hom_C]
      exact (Sp.continuous_toRingHom_apply R r).comp continuous_fst
    | add P Q hP hQ =>
      simp only [F, map_add]
      exact hP.add hQ
    | mul_X P i hP =>
      have hi : Continuous (fun v : (Sp R).pt ℂ × ℂ × ℂ ↦ ![v.2.1, v.2.2] i) := by
        fin_cases i
        · exact continuous_fst.comp continuous_snd
        · exact continuous_snd.comp continuous_snd
      simp only [F, map_mul, MvPolynomial.eval₂Hom_X']
      exact hP.mul hi
  apply IsEmbedding.of_comp (g := F)
    (V.π.continuous_pt.prodMk
      ((Scheme.pt.continuous_evalΓ x).prodMk (Scheme.pt.continuous_evalΓ y))) hF
  have he : F ∘ (fun u : V.X.pt ℂ ↦ (V.π.pt u, u.evalΓ x, u.evalΓ y)) =
      (fun f : Γ(V.X, ⊤) → ℂ ↦ f ∘ e) ∘ (fun u : V.X.pt ℂ ↦ u.evalΓ) := by
    funext u P
    change MvPolynomial.eval₂Hom (V.π.pt u).toRingHom ![u.evalΓ x, u.evalΓ y] P =
      u.evalΓ (MvPolynomial.eval₂Hom (Sp.adj V.π) ![x, y] P)
    rw [MvPolynomial.map_eval₂Hom]
    have hbase : u.evalΓ.comp (Sp.adj V.π) = (V.π.pt u).toRingHom := by
      ext r
      exact u.evalΓ_adj V.π r
    have hcoords : (fun i ↦ u.evalΓ (![x, y] i)) = ![u.evalΓ x, u.evalΓ y] := by
      funext i
      fin_cases i <;> rfl
    rw [hbase, hcoords]
  rw [he]
  exact (Function.Surjective.isEmbedding_comp e gen).comp hΓ

end SectionConjecture.LogBound.PlaneTest
