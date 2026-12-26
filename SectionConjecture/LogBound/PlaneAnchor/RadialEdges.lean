import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Separation.Hausdorff

/-!
# Lift radial boundary families to a node box

This file proves C2.16, point 4 of the finite comparison on the radial probe for issue #2721
(issue #3439). Both end cylinders and both seam tracks lift continuously to one node box,
with matching corners.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open scoped unitInterval

/-- A continuous map with values in an embedding's range lifts continuously. -/
private theorem exists_lift {X Y W : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace W] (g : C(Y, W)) (hg : Topology.IsEmbedding g) (f : C(X, W))
    (h : ∀ x, f x ∈ Set.range g) : ∃ f' : C(X, Y), ∀ x, g (f' x) = f x := by
  let f' : X → Y := fun x ↦ Classical.choose (h x)
  have he : ∀ x, g (f' x) = f x := fun x ↦ Classical.choose_spec (h x)
  refine ⟨⟨f', hg.continuous_iff.mpr ?_⟩, he⟩
  have heq : g ∘ f' = f := funext he
  rw [heq]
  exact f.continuous

/-- Lift both end cylinders and both seam tracks to one node box. The
lifts are continuous in the angular parameter and meet at the four corners. -/
theorem radial_edges {O Y Z U T : Type} [TopologicalSpace O] [CompactSpace O]
    [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z]
    [TopologicalSpace U] [TopologicalSpace T]
    (near : C(O, Y)) (hi : Function.Injective near) (neck : C(I × Z, Y))
    (ends : ∀ s z, s = 0 ∨ s = 1 → neck (s, z) ∈ Set.range near)
    (p q : C(Y, T)) (A : C(I × O, T))
    (pA : ∀ o, A (0, o) = p (near o)) (qA : ∀ o, A (1, o) = q (near o))
    (box : C(U, T)) (hb : Topology.IsEmbedding box)
    (hp : ∀ x, p (neck x) ∈ Set.range box)
    (hq : ∀ x, q (neck x) ∈ Set.range box)
    (seam : ∀ s z o, s = 0 ∨ s = 1 → near o = neck (s, z) →
      ∀ t, A (t, o) ∈ Set.range box) :
    ∃ p' q' l r : C(I × Z, U),
      (∀ x, box (p' x) = p (neck x)) ∧ (∀ x, box (q' x) = q (neck x)) ∧
      (∀ z o, near o = neck (0, z) → ∀ t, box (l (t, z)) = A (t, o)) ∧
      (∀ z o, near o = neck (1, z) → ∀ t, box (r (t, z)) = A (t, o)) ∧
      (∀ z, p' (0, z) = l (0, z)) ∧ (∀ z, p' (1, z) = r (0, z)) ∧
      (∀ z, q' (0, z) = l (1, z)) ∧ ∀ z, q' (1, z) = r (1, z) := by
  have hn : Topology.IsEmbedding near := (near.continuous.isClosedEmbedding hi).isEmbedding
  obtain ⟨p', hp'⟩ := exists_lift box hb (p.comp neck) hp
  obtain ⟨q', hq'⟩ := exists_lift box hb (q.comp neck) hq
  change ∀ x, box (p' x) = p (neck x) at hp'
  change ∀ x, box (q' x) = q (neck x) at hq'
  have lift_seam (s : I) (hs : s = 0 ∨ s = 1) :
      ∃ b : C(I × Z, U), ∀ z o, near o = neck (s, z) →
        ∀ t, box (b (t, z)) = A (t, o) := by
    let endCurve : C(Z, Y) :=
      ⟨fun z ↦ neck (s, z), neck.continuous.comp (continuous_const.prodMk continuous_id)⟩
    obtain ⟨e, he⟩ := exists_lift near hn endCurve (fun z ↦ ends s z hs)
    let sweep : C(I × Z, T) :=
      ⟨fun x ↦ A (x.1, e x.2),
        A.continuous.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd))⟩
    obtain ⟨b, hb'⟩ := exists_lift box hb sweep
      (fun x ↦ seam s x.2 (e x.2) hs (he x.2) x.1)
    refine ⟨b, ?_⟩
    intro z o ho t
    have heo : e z = o := hi ((he z).trans ho.symm)
    rw [← heo]
    exact hb' (t, z)
  obtain ⟨l, hl⟩ := lift_seam 0 (Or.inl rfl)
  obtain ⟨r, hr⟩ := lift_seam 1 (Or.inr rfl)
  refine ⟨p', q', l, r, hp', hq', hl, hr, ?_, ?_, ?_, ?_⟩
  · intro z
    obtain ⟨o, ho⟩ := ends 0 z (Or.inl rfl)
    apply hb.injective
    rw [hp', hl z o ho 0, pA, ho]
  · intro z
    obtain ⟨o, ho⟩ := ends 1 z (Or.inr rfl)
    apply hb.injective
    rw [hp', hr z o ho 0, pA, ho]
  · intro z
    obtain ⟨o, ho⟩ := ends 0 z (Or.inl rfl)
    apply hb.injective
    rw [hq', hl z o ho 1, qA, ho]
  · intro z
    obtain ⟨o, ho⟩ := ends 1 z (Or.inr rfl)
    apply hb.injective
    rw [hq', hr z o ho 1, qA, ho]

end SectionConjecture.LogBound.PlaneAnchor.Smoothing
