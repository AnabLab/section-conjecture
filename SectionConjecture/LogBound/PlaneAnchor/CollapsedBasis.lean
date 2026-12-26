import OAI.NumberTheory.Transcendence.Geo.Betti.Path
import OAI.NumberTheory.Transcendence.Geo.Betti.PullH
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Integral descent of the collapsed basis

This file proves the waist restriction test and descends the marked basis columns
integrally, compatibly with all coefficient maps. It formalizes C2 step 5 of the
plan on issue #2721, as specified in issue #3344.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open OAI.NumberTheory.Transcendence Betti Module

namespace CollapsedBasis

/-- Coefficient change commutes with pullback on degree-one cohomology. -/
theorem post_pull_apply {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : C(X, Y)) (φ : A →+ B) (u : cohom A Y 1) :
    (pull B f).H 1 ((post Y φ).H 1 u) = (post X φ).H 1 ((pull A f).H 1 u) := by
  have h := congrArg (fun g ↦ g.H 1 u) (post_pull φ f)
  simpa only [Cx.Hom.comp_H, AddMonoidHom.comp_apply] using h.symm

/-- Rationalization is injective on integral degree-one cohomology of any space. -/
theorem rationalize_injective {X : Type} [TopologicalSpace X] :
    Function.Injective ((post X (Int.castRingHom ℚ).toAddMonoidHom).H 1) := by
  intro u v h
  apply loopValue_ext
  intro x p
  apply (Int.cast_injective (α := ℚ))
  have hh := congrArg (loopValue p) h
  rw [loopValue_post, loopValue_post] at hh
  exact hh

end CollapsedBasis

/-- Read the restriction to the union W of the collapsing circles. The
circle labelled none is the tree waist. Its value is redundant. -/
theorem waist_test {Y W : Type} [TopologicalSpace Y] [TopologicalSpace W]
    {I K : Type} [Fintype I]
    (j : C(W, Y)) (b : Basis (I ⊕ K) ℚ (cohom ℚ Y 1))
    (x : Option I → W) (p : ∀ e, Path (x e) (x e))
    (cover : ∀ z : W, ∃ e, Joined (x e) z)
    (gen : ∀ e (q : Path (x e) (x e)), ∃ k : ℤ, loopClass q = k • loopClass (p e))
    (read : ∀ i u, loopValue ((p (some i)).map j.continuous) u = b.repr u (.inl i))
    (a : I → ℤ)
    (tree : ∀ u : cohom ℚ Y 1, loopValue ((p none).map j.continuous) u =
      -∑ i, (a i : ℚ) * b.repr u (.inl i)) :
    ∀ u : cohom ℚ Y 1, (pull ℚ j).H 1 u = 0 ↔ ∀ i, b.repr u (.inl i) = 0 := by
  intro u
  constructor
  · intro h i
    rw [← read i u, ← loopValue_pull j, h, map_zero]
  · intro hu
    have hp : ∀ e, loopValue (p e) ((pull ℚ j).H 1 u) = 0 := by
      intro e
      rw [loopValue_pull]
      cases e with
      | none =>
        rw [tree]
        simp only [hu, mul_zero, Finset.sum_const_zero, neg_zero]
      | some i => exact (read i u).trans (hu i)
    have hq : ∀ e (q : Path (x e) (x e)), loopValue q ((pull ℚ j).H 1 u) = 0 := by
      intro e q
      obtain ⟨k, hk⟩ := gen e q
      rw [← character_class, hk, map_zsmul, character_class, hp, smul_zero]
    apply loopValue_ext
    intro z q
    obtain ⟨e, he⟩ := cover z
    rw [← loopValue_conj he.some q, hq, map_zero]

/-- Descend the component and graph columns to the nodal fibre, with the
same integral lifts before every change of coefficients. -/
theorem central_basis {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace W] (f : C(Y, X)) (j : C(W, Y))
    (he : ∀ A : Type, ∀ [AddCommGroup A],
      Function.Injective ((pull A f).H 1) ∧
        ∀ u : cohom A Y 1, (∃ v, (pull A f).H 1 v = u) ↔ (pull A j).H 1 u = 0)
    {I K : Type} [Fintype I] [Fintype K]
    (b : Basis (I ⊕ K) ℚ (cohom ℚ Y 1))
    (hb : ∀ u : cohom ℚ Y 1, (pull ℚ j).H 1 u = 0 ↔ ∀ i, b.repr u (.inl i) = 0)
    (d : K → cohom ℤ Y 1)
    (hd : ∀ k, (post Y (Int.castRingHom ℚ).toAddMonoidHom).H 1 (d k) = b (.inr k)) :
    ∃ (c : Basis K ℚ (cohom ℚ X 1)) (a : K → cohom ℤ X 1),
      (∀ k, (pull ℚ f).H 1 (c k) = b (.inr k)) ∧
      (∀ k, (post X (Int.castRingHom ℚ).toAddMonoidHom).H 1 (a k) = c k) ∧
      ∀ k, (pull ℤ f).H 1 (a k) = d k ∧
        ∀ A : Type, ∀ [AddCommGroup A], ∀ φ : ℤ →+ A,
          (pull A f).H 1 ((post X φ).H 1 (a k)) = (post Y φ).H 1 (d k) := by
  classical
  have hker (k : K) : (pull ℤ j).H 1 (d k) = 0 := by
    apply CollapsedBasis.rationalize_injective
    rw [map_zero, ← CollapsedBasis.post_pull_apply, hd]
    apply (hb _).2
    intro i
    simp only [Basis.repr_self, Finsupp.single_apply, Sum.inr_ne_inl, ↓reduceIte]
  choose a ha using fun k ↦ (he ℤ).2 (d k) |>.2 (hker k)
  let v : K → cohom ℚ X 1 := fun k ↦
    (post X (Int.castRingHom ℚ).toAddMonoidHom).H 1 (a k)
  have hv (k : K) : pullH ℚ f 1 (v k) = b (.inr k) := by
    change (pull ℚ f).H 1 ((post X (Int.castRingHom ℚ).toAddMonoidHom).H 1 (a k)) = _
    rw [CollapsedBasis.post_pull_apply, ha, hd]
  have hli : LinearIndependent ℚ v := by
    apply LinearIndependent.of_comp (pullH ℚ f 1)
    have hcomp : pullH ℚ f 1 ∘ v = b ∘ Sum.inr := funext hv
    rw [hcomp]
    exact b.linearIndependent.comp _ Sum.inr_injective
  have hspan : ⊤ ≤ Submodule.span ℚ (Set.range v) := by
    intro u _
    have hbu : ∀ i, b.repr ((pull ℚ f).H 1 u) (.inl i) = 0 :=
      (hb _).1 ((he ℚ).2 _ |>.1 ⟨u, rfl⟩)
    have hexp : u = ∑ k, b.repr ((pull ℚ f).H 1 u) (.inr k) • v k := by
      apply (he ℚ).1
      change pullH ℚ f 1 u = pullH ℚ f 1 (∑ k, _ • v k)
      rw [map_sum]
      simp only [map_smul, hv]
      have h := b.sum_repr ((pull ℚ f).H 1 u)
      rw [Fintype.sum_sum_type] at h
      simpa only [hbu, zero_smul, Finset.sum_const_zero, zero_add, pullH_apply] using h.symm
    rw [hexp]
    exact Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  let c : Basis K ℚ (cohom ℚ X 1) := Basis.mk hli hspan
  have hc (k : K) : c k = v k := Basis.mk_apply hli hspan k
  refine ⟨c, a, ?_, ?_, ?_⟩
  · intro k
    rw [hc]
    exact hv k
  · intro k
    exact (hc k).symm
  · intro k
    refine ⟨ha k, ?_⟩
    intro A _ φ
    rw [CollapsedBasis.post_pull_apply, ha]

end SectionConjecture.LogBound.PlaneAnchor.Smoothing
