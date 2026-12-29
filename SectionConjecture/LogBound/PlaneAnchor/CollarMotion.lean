import SectionConjecture.LogBound.PlaneAnchor.CollarCollapse
import SectionConjecture.LogBound.PlaneAnchor.PlanePointLift

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open AlgebraicGeometry
open scoped unitInterval

/-- C2.5 and C2.16 of #2721, trperiod, Lemma `lem:gen`. Paste a radial
motion of the exterior and the necks, and lift it in the punctured family.
At zero the prescribed projective pinch suffices. -/
theorem collar_motion {S : Scheme.{0}} (Z : PSpace.Embedded S (Fin 3))
    (s : C(↥(Set.Ioi (0 : I)), S.pt ℂ))
    {Y O N : Type} [TopologicalSpace Y] [T2Space Y]
    [TopologicalSpace O] [CompactSpace O] [TopologicalSpace N] [CompactSpace N]
    (start : Y → Z.X.pt ℂ) (covers : ∀ y, Z.π.pt (start y) = s ⟨1, by simp⟩)
    (limit : Y → (PSpace (Fin 3)).pt ℂ)
    (a : C(O, Y)) (b : C(N, Y)) (ha : Function.Injective a) (hb : Function.Injective b)
    (cover : ∀ y, y ∈ Set.range a ∨ y ∈ Set.range b)
    (u : C(I × O, (PSpace (Fin 3)).pt ℂ)) (v : C(I × N, (PSpace (Fin 3)).pt ℂ))
    (seam : ∀ x y, a x = b y → ∀ t, u (t, x) = v (t, y))
    (left : ∀ x, u (0, x) = limit (a x) ∧ u (1, x) = Z.j.pt (start (a x)) ∧
      ∀ t : ↥(Set.Ioi (0 : I)), u (t.val, x) ∈ Z.image (s t))
    (right : ∀ y, v (0, y) = limit (b y) ∧ v (1, y) = Z.j.pt (start (b y)) ∧
      ∀ t : ↥(Set.Ioi (0 : I)), v (t.val, y) ∈ Z.image (s t)) :
    ∃ (g : C(↥(Set.Ioi (0 : I)) × Y, Z.X.pt ℂ)) (f : C(I × Y, (PSpace (Fin 3)).pt ℂ)),
      (∀ t y, Z.π.pt (g (t, y)) = s t) ∧
      (∀ y, g (⟨1, by simp⟩, y) = start y) ∧
      (∀ (t : ↥(Set.Ioi (0 : I))) y, f (t.val, y) = Z.j.pt (g (t, y))) ∧
      ∀ y, f (0, y) = limit y := by
  let near : C(I × O, I × Y) := ⟨Prod.map id a, by fun_prop⟩
  let neck : C(I × N, I × Y) := ⟨Prod.map id b, by fun_prop⟩
  obtain ⟨f, hfu, hfv⟩ := CollarCollapse.exists_desc u near v neck
    (Function.Injective.prodMap Function.injective_id ha)
    (Function.Injective.prodMap Function.injective_id hb)
    (by
      rintro ⟨t, x⟩ ⟨t', y⟩ h
      obtain ⟨rfl, h⟩ := Prod.ext_iff.mp h
      exact seam x y h t)
    (by
      rintro ⟨t, y⟩
      rcases cover y with ⟨x, rfl⟩ | ⟨x, rfl⟩
      exacts [.inl ⟨(t, x), rfl⟩, .inr ⟨(t, x), rfl⟩])
  have hf (y : Y) : f (0, y) = limit y ∧ f (1, y) = Z.j.pt (start y) ∧
      ∀ t : ↥(Set.Ioi (0 : I)), f (t.val, y) ∈ Z.image (s t) := by
    rcases cover y with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · obtain ⟨h0, h1, ht⟩ := left x
      exact ⟨(hfu (0, x)).trans h0, (hfu (1, x)).trans h1, fun t => (hfu (t.val, x)) ▸ ht t⟩
    · obtain ⟨h0, h1, ht⟩ := right x
      exact ⟨(hfv (0, x)).trans h0, (hfv (1, x)).trans h1, fun t => (hfv (t.val, x)) ▸ ht t⟩
  let base : C(↥(Set.Ioi (0 : I)) × Y, S.pt ℂ) := s.comp ContinuousMap.fst
  let p : C(↥(Set.Ioi (0 : I)) × Y, (PSpace (Fin 3)).pt ℂ) :=
    f.comp ⟨Prod.map Subtype.val id, by fun_prop⟩
  obtain ⟨g, hgπ, hgj, hgu⟩ := plane_point_lift Z base p fun q => (hf q.2).2.2 q.1
  refine ⟨g, f, fun t y => hgπ (t, y), fun y => ?_, fun t y => (hgj (t, y)).symm,
    fun y => (hf y).1⟩
  exact hgu (⟨1, by simp⟩, y) (start y) (covers y) (hf y).2.1.symm

end SectionConjecture.LogBound.PlaneAnchor.Smoothing
