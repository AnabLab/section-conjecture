import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Basic

/-!
# Gluing the radial homotopy

This file proves C2.16, point 4 of the finite comparison on the radial probe for issue #2721:
the exterior sweep and the neck fillings glue to a homotopy, as specified in issue #3409.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open scoped unitInterval

/-- Compare the two maps of the smooth surface into the total radial
probe by gluing the given exterior sweep and the fillings of the necks. -/
theorem radial_homotopy {E O Y T : Type} [Finite E] [TopologicalSpace O] [CompactSpace O]
    [TopologicalSpace Y] [T2Space Y] [TopologicalSpace T]
    (near : C(O, Y)) (neck : E → C(I × Circle, Y))
    (hi : Function.Injective near)
    (hn : Function.Injective (fun r : E × I × Circle => neck r.1 r.2))
    (cover : ∀ y, y ∈ Set.range near ∨ ∃ e, y ∈ Set.range (neck e))
    (edge : ∀ e r, neck e r ∈ Set.range near → r.1 = 0 ∨ r.1 = 1)
    (p q : C(Y, T)) (A : C(I × O, T)) (B : E → C(I × I × Circle, T))
    (pA : ∀ o, A (0, o) = p (near o)) (qA : ∀ o, A (1, o) = q (near o))
    (pB : ∀ e r, B e (0, r) = p (neck e r)) (qB : ∀ e r, B e (1, r) = q (neck e r))
    (lo : ∀ e z o, near o = neck e (0, z) → ∀ t, A (t, o) = B e (t, 0, z))
    (up : ∀ e z o, near o = neck e (1, z) → ∀ t, A (t, o) = B e (t, 1, z)) :
    p.Homotopic q := by
  classical
  -- Agreement along either end also gives agreement at every mixed overlap.
  have seam (t : I) (o : O) (e : E) (r : I × Circle)
      (h : near o = neck e r) : A (t, o) = B e (t, r) := by
    rcases r with ⟨s, z⟩
    rcases edge e (s, z) ⟨o, h⟩ with hs | hs
    · change s = 0 at hs
      subst s
      exact lo e z o h t
    · change s = 1 at hs
      subst s
      exact up e z o h t
  let X := (I × O) ⊕ (Σ _ : E, I × I × Circle)
  let f : X → I × Y := Sum.elim (fun a ↦ (a.1, near a.2))
    (fun b ↦ (b.2.1, neck b.1 b.2.2))
  let g : X → T := Sum.elim A (fun b ↦ B b.1 b.2)
  have cf : Continuous f :=
    (continuous_fst.prodMk (near.continuous.comp continuous_snd)).sumElim
      (continuous_sigma fun e ↦
        continuous_fst.prodMk ((neck e).continuous.comp continuous_snd))
  have cg : Continuous g :=
    A.continuous.sumElim (continuous_sigma fun e ↦ (B e).continuous)
  have sf : Function.Surjective f := by
    rintro ⟨t, y⟩
    rcases cover y with ⟨o, rfl⟩ | ⟨e, r, rfl⟩
    · exact ⟨Sum.inl (t, o), rfl⟩
    · exact ⟨Sum.inr ⟨e, t, r⟩, rfl⟩
  have quotient : Topology.IsQuotientMap f :=
    .of_surjective_continuous sf cf
  -- The piecewise map is constant on every fibre, including the two mixed cases.
  have fibres : ∀ a b, f a = f b → g a = g b := by
    rintro (⟨t, o⟩ | ⟨e, t, r⟩) (⟨s, o'⟩ | ⟨e', s, r'⟩) h
    · have ht : t = s := congrArg Prod.fst h
      have ho : o = o' := hi (congrArg Prod.snd h)
      subst s
      subst o'
      rfl
    · have ht : t = s := congrArg Prod.fst h
      subst s
      exact seam t o e' r' (congrArg Prod.snd h)
    · have ht : t = s := congrArg Prod.fst h
      subst s
      exact (seam t o' e r (congrArg Prod.snd h).symm).symm
    · have ht : t = s := congrArg Prod.fst h
      have hr : (e, r) = (e', r') := hn (congrArg Prod.snd h)
      have he : e = e' := congrArg Prod.fst hr
      have hrr : r = r' := congrArg Prod.snd hr
      subst s
      subst e'
      subst r'
      rfl
  let H : I × Y → T := g ∘ Function.surjInv sf
  have on_piece (a : X) : H (f a) = g a :=
    fibres _ _ (Function.surjInv_eq sf (f a))
  have cH : Continuous H := by
    apply quotient.continuous_iff.mpr
    have heq : H ∘ f = g := funext on_piece
    rw [heq]
    exact cg
  refine ⟨{
    toFun := H
    continuous_toFun := cH
    map_zero_left := ?_
    map_one_left := ?_ }⟩
  · intro y
    rcases cover y with ⟨o, rfl⟩ | ⟨e, r, rfl⟩
    · exact (on_piece (Sum.inl (0, o))).trans (pA o)
    · exact (on_piece (Sum.inr ⟨e, 0, r⟩)).trans (pB e r)
  · intro y
    rcases cover y with ⟨o, rfl⟩ | ⟨e, r, rfl⟩
    · exact (on_piece (Sum.inl (1, o))).trans (qA o)
    · exact (on_piece (Sum.inr ⟨e, 1, r⟩)).trans (qB e r)

end SectionConjecture.LogBound.PlaneAnchor.Smoothing
