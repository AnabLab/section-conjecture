import SectionConjecture.LogBound.MarkedTransfer.Chart
import SectionConjecture.LogBound.MarkedTransfer.Reevaluate

/-!
# Coordinates of a specified divided point

The receiver reads a division point via the arithmetic
projection in (12.4). Use the finite tests for that projection
and the injectivity of the base-change comparison.
-/

namespace SectionConjecture.LogBound.MarkedTransfer

noncomputable section

open CategoryTheory AlgebraicGeometry Limits SAV AV Projection Projection.Geometry
open Counterexample.Coordinates
open scoped MonObj
attribute [local instance] Counterexample.Coordinates.completedAlgebra pullbackGrpObj

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} (P : Projector G p)

/-- One finite coefficient condition gives the coordinates of
a specified point in the chart from its arithmetic projection.
The two embeddings may differ on the rest of k. -/
theorem projected (C : Chart (target P)) (t : Finset C.R) :
    ∃ W : Finset k, ∀ (ψ : k →+* ℂ_[p]), (∀ a ∈ W, ψ a = algebraMap k ℂ_[p] a) →
      (∀ b : P.F, ψ (P.incl b) = (b : ℂ_[p])) →
      ∀ (q : C.R →ₐ[k] k) (y : C.R →ₐ[k] ℂ_[p]),
        Spec.map (CommRingCat.ofHom ψ) ≫ (Additive.toMul (C.point q)).left ≫
            pullback.fst P.A.sch.hom (ground P) =
          (Additive.toMul (down P (C.point y))).left →
        ∀ z ∈ t, ψ (q z) = y z := by
  classical
  obtain ⟨s, hs⟩ := chart P C
  obtain ⟨W, hW⟩ := reevaluate (k := k) (M := ℂ_[p]) (s ∪ t)
  refine ⟨W, fun ψ hw hf q y hy z hz => ?_⟩
  obtain ⟨g, hg⟩ := hW ψ hw q
  have he : g = y := by
    apply C.point_injective
    apply down_injective P
    apply Additive.toMul.injective
    apply Over.OverMorphism.ext
    rw [down_left, ← hy]
    have hb (b : P.F) :
        g.toRingHom (algebraMap k C.R (P.incl b)) =
        (ψ.comp q.toRingHom) (algebraMap k C.R (P.incl b)) := by
      exact (g.commutes (P.incl b)).trans
        ((P.compatible b).trans ((hf b).symm.trans (congrArg ψ (q.commutes (P.incl b)).symm)))
    have ha := hs g.toRingHom (ψ.comp q.toRingHom) hb
      (fun a ha => hg a (Finset.mem_union_left t ha))
    change (Spec.map (CommRingCat.ofHom g.toRingHom) ≫ C.inclusion.left) ≫ _ =
      Spec.map (CommRingCat.ofHom ψ) ≫
        (Spec.map (CommRingCat.ofHom q.toRingHom) ≫ C.inclusion.left) ≫ _
    rw [Category.assoc, Category.assoc (Spec.map (CommRingCat.ofHom q.toRingHom)),
      ← Category.assoc (Spec.map (CommRingCat.ofHom ψ)),
      spec_map_comp_eq (f := q.toRingHom) (g := ψ) rfl]
    exact ha
  exact (hg z (Finset.mem_union_right s hz)).symm.trans (DFunLike.congr_fun he z)

end
end SectionConjecture.LogBound.MarkedTransfer
