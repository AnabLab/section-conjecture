import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Global
import OAI.NumberTheory.Transcendence.Geo.Point.Cart
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Complex points of a specified plane fibre

This proves C2.6 of the plan on issue #2721, as specified in issue #3458: the complex
solutions of the specialized plane equation are precisely the two coordinates of points
over the prescribed base point.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneTest

open AlgebraicGeometry MvPolynomial

/-- Recognize complex points by the specialized equation in the two
given coordinates, with the specified base point kept fixed. -/
theorem plane_solutions {R : Type} [CommRing R] (V : SchFT R) [IsAffine V.X]
    (x y : Γ(V.X, ⊤)) (F : MvPolynomial (Fin 2) R)
    (gen : Function.Surjective (eval₂Hom (Sp.adj V.π) ![x, y]))
    (rel : RingHom.ker (eval₂Hom (Sp.adj V.π) ![x, y]) = Ideal.span {F})
    (s : (Sp R).pt ℂ) (a b : ℂ) :
    eval₂ s.toRingHom ![a, b] F = 0 ↔
      ∃ u : V.pt s, u.val.evalΓ x = a ∧ u.val.evalΓ y = b := by
  classical
  let f := eval₂Hom (Sp.adj V.π) ![x, y]
  let g := eval₂Hom s.toRingHom ![a, b]
  have hF : f F = 0 := by
    apply RingHom.mem_ker.mp
    change F ∈ RingHom.ker (eval₂Hom (Sp.adj V.π) ![x, y])
    rw [rel]
    exact Ideal.subset_span (Set.mem_singleton F)
  constructor
  · intro h
    have hker : RingHom.ker f ≤ RingHom.ker g := by
      change RingHom.ker (eval₂Hom (Sp.adj V.π) ![x, y]) ≤ RingHom.ker g
      rw [rel, Ideal.span_singleton_le_iff_mem]
      exact RingHom.mem_ker.mpr h
    let e : Γ(V.X, ⊤) →+* ℂ := f.liftOfSurjective gen ⟨g, hker⟩
    have he (p : MvPolynomial (Fin 2) R) : e (f p) = g p :=
      RingHom.liftOfSurjective_comp_apply f gen ⟨g, hker⟩ p
    let u : V.X.pt ℂ := V.X.isoSpec.inv.pt (Sp.pt e)
    have hu : u.evalΓ = e := by
      rw [← Scheme.pt.toRingHom_pt_toSpecΓ]
      dsimp only [u]
      rw [← Scheme.pt.pt_comp, V.X.isoSpec_inv_toSpecΓ, Scheme.pt.pt_id,
        Sp.toRingHom_pt]
    have hubase : V.π.pt u = s := by
      apply Sp.ptEquiv.injective
      apply RingHom.ext
      intro r
      change (V.π.pt u).toRingHom r = s.toRingHom r
      rw [← Scheme.pt.evalΓ_adj, hu]
      simpa only [f, g, eval₂Hom_C] using he (C r)
    refine ⟨⟨u, hubase⟩, ?_, ?_⟩
    · change u.evalΓ x = a
      rw [hu]
      simpa only [f, g, eval₂Hom_X', Matrix.cons_val_zero] using he (X 0)
    · change u.evalΓ y = b
      rw [hu]
      simpa only [f, g, eval₂Hom_X', Matrix.cons_val_one, Matrix.cons_val_zero]
        using he (X 1)
  · rintro ⟨u, hx, hy⟩
    have hbase : u.val.evalΓ.comp (Sp.adj V.π) = s.toRingHom := by
      ext r
      simp only [RingHom.comp_apply, Scheme.pt.evalΓ_adj, u.property]
    have hcoords : (fun i ↦ u.val.evalΓ (![x, y] i)) = ![a, b] := by
      funext i
      exact Fin.cases hx (Fin.cases hy (fun j ↦ Fin.elim0 j)) i
    have hcomp : u.val.evalΓ.comp f = g := by
      dsimp only [f, g]
      rw [comp_eval₂Hom, hbase, hcoords]
    calc
      eval₂ s.toRingHom ![a, b] F = g F := rfl
      _ = u.val.evalΓ (f F) := (RingHom.congr_fun hcomp F).symm
      _ = 0 := by rw [hF, map_zero]

end SectionConjecture.LogBound.PlaneTest
