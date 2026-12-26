import SectionConjecture.LogBound.PlaneAnchor.Pencil
import SectionConjecture.LogBound.PlaneAnchor.ConnectedModel
import SectionConjecture.LogBound.PlaneAnchor.ProjectionFibres

/-!
# Generic degree of the chosen plane morphism

Keep the exact curve and projection on which the vertical tests were made.
Transport the exceptional pairs through the complex cartesian square, then
apply the degree-one criterion over the original field.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open AlgebraicGeometry CategoryTheory JoiningSection

/-- Two geometric criteria independent of the projection construction
(#3256 and #3261). -/
structure ImageCriteria : Prop where
  finite : ∀ (C : SchFT ℂ) [Smooth C.π] (_hd : ∀ p, C.π.rdim p = 1)
    (U : C.X.Opens) (f g : C.X.Raw), C.X.RegOn U f → C.X.RegOn U g →
    ∀ v : ∀ x : C.ratPt, C.π.Tangent x.val, (∀ x, v x ≠ 0) →
      (∀ x y : C.ratPt, x.val.support ∈ U → y.val.support ∈ U → x ≠ y →
        x.val.eval f = y.val.eval f → x.val.eval g = y.val.eval g →
        (v x).raw f * (v y).raw g ≠ (v y).raw f * (v x).raw g) →
      Set.Finite {p : C.ratPt × C.ratPt |
        p.1.val.support ∈ U ∧ p.2.val.support ∈ U ∧ p.1 ≠ p.2 ∧
        p.1.val.eval f = p.2.val.eval f ∧ p.1.val.eval g = p.2.val.eval g}
  degree : ∀ {K : Type} [Field K] [CharZero K] (σ : K →+* ℂ)
    {C P : SchFT K} [Smooth C.π] [IrreducibleSpace C.X]
    (_hd : ∀ z, C.π.rdim z = 1) (f : C ⟶ P) [IsFinite f.hom],
    Set.Finite (collisions (f.pt : C.pt (Sp.pt σ) → _)) →
    ∃ U : f.hom.image.Opens, (U : Set f.hom.image).Nonempty ∧ IsIso (f.hom.toImage ∣_ U)

variable {K : Type} [Field K] {σ : K →+* ℂ}

theorem descend_collisions {C P : SchFT K} {D R : SchFT ℂ}
    {a : SFT.Cart (Sp.map σ) D C} {b : SFT.Cart (Sp.map σ) R P}
    {p : D ⟶ R} {q : C ⟶ P} (h : a.Comm b p q)
    (hf : Set.Finite (collisions (p.pt : D.ratPt → _))) :
    Set.Finite (collisions (q.pt : C.pt (Sp.pt σ) → _)) := by
  refine (hf.image (Prod.map a.ratEquiv a.ratEquiv)).subset ?_
  rintro ⟨x, y⟩ ⟨hne, he⟩
  obtain ⟨x, rfl⟩ := a.ratEquiv.surjective x
  obtain ⟨y, rfl⟩ := a.ratEquiv.surjective y
  refine ⟨(x, y), ⟨fun e => hne (congrArg a.ratEquiv e), ?_⟩, rfl⟩
  apply b.ratEquiv.injective
  exact (h.rat_pt x).trans (he.trans (h.rat_pt y).symm)

namespace PointedModel

variable [CharZero K] {X : SchFT K} {p q : X.ratPt} {n : ℕ}
  (M : PointedModel X p q n) [Fintype M.sectionJ.ι] {D : SchFT ℂ}
  (a : SFT.Cart (Sp.map σ) D M.C)

local instance : Fintype (M.sectionJ.baseChange a).ι :=
  inferInstanceAs (Fintype M.sectionJ.ι)

/-- Conditional assembly. The finite projection has generic degree one over K,
with the joining and vertical tests simultaneously on the given complex fibre. -/
theorem exists_birational_pencil [PathConnectedSpace (X.pt (Sp.pt σ))]
    (H : RowSelection.Inputs) (A : RowSelection.BranchInput) (B : ImageCriteria)
    (hn : 7 ≤ n) :
    ∃ (c d : (Fin n → M.sectionJ.ι) → K)
      (h : (M.sectionJ.L ^ n).Generates (M.sectionJ.planeTriple c d)),
      IsFinite (planeMap h).hom ∧
      RowSelection.Tests (M.sectionJ.baseChange a) (σ ∘ c) (σ ∘ d) ∧
      RowSelection.Vertical (M.sectionJ.baseChange a) (σ ∘ c) (σ ∘ d) ∧
      ∃ U : (planeMap h).hom.image.Opens, (U : Set (planeMap h).hom.image).Nonempty ∧
        IsIso ((planeMap h).hom.toImage ∣_ U) := by
  obtain ⟨c, d, h, hfin, ht, hv⟩ := M.sectionJ.exists_pencil a H A M.dim hn
  have := M.irreducible σ
  have := a.smooth_π
  have hD (x : D.X) : D.π.rdim x = 1 := (a.rdim_π x).trans (M.dim _)
  refine ⟨c, d, h, hfin, ht, hv, B.degree σ M.dim (planeMap h) ?_⟩
  exact descend_collisions (M.sectionJ.baseChange_planeMap c d a h)
    (finite_collisions _ ht (B.finite D hD))

end PointedModel
end SectionConjecture.LogBound.PlaneAnchor
