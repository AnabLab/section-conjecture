import SectionConjecture.LogBound.LocalSplitting.CommonConnector
import SectionConjecture.LogBound.LocalSplitting.ProjectorCompact

/-!
# Uniform paths in a chart above a rational point

Use the product description of the analytic pullback with the space
of extensions of the ground embedding. The finite tests compare each
point with the origin at its own embedding. The embedding is constant
on the path, so the comparison is with the prescribed initial point.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LocalSplitting.Receiver.Pullback

open AlgebraicGeometry CategoryTheory Limits Filter Topology OAI.NumberTheory.Transcendence

variable {F k : Type} [Field F] [Field k] [Algebra F k] [Algebra.IsAlgebraic F k]
  (σ : F →+* ℂ)
  {X Z : Scheme.{0}} {π : X ⟶ Sp F} {f : Z ⟶ X} {g : Z ⟶ Sp k}
  (h : IsPullback f g π (Sp.map (algebraMap F k)))
  {A : Type} [CommRing A] [Algebra k A] [Algebra F A] [IsScalarTower F k A]
  (j : Sp A ⟶ Z) [IsOpenImmersion j] (hj : j ≫ g = Sp.map (algebraMap k A))
  (p : A →ₐ[k] k) (c : Sp F ⟶ X)
  (hp : Sp.map p.toRingHom ≫ j ≫ f = Sp.map (algebraMap F k) ≫ c)

include h hj hp in
/-- Closeness of the projected point suffices, uniformly over all
extensions of the ground embedding. The path ends at the given lift. -/
theorem chart_connector [LocallyPathConnectedSpace (π.An (Sp.pt σ))]
    (y : π.An (Sp.pt σ)) (hy : y.val = c.pt (Sp.pt σ))
    (S : Finset A) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ u in 𝓝 y, ∀ b : Sol σ A, b.pt.hom ≫ j ≫ f = u.val.hom →
      ∃ q : C(unitInterval, Sol σ A),
        q 0 = (b.restrict k).comp (p.restrictScalars F) ∧ q 1 = b ∧
        ∀ t, (q t).restrict k = b.restrict k ∧
          ∀ a ∈ S, dist (q t a) (b (algebraMap k A (p a))) < ε := by
  have w : j ≫ g ≫ Sp.map (algebraMap F k) = Sp.map (algebraMap F A) := by
    rw [← Category.assoc, hj, ← Sp.map_comp, ← IsScalarTower.algebraMap_eq]
  let e := h.anProdHomeomorph (s := Sp.pt σ) h.w
  let i := (j.an (s := Sp.pt σ) w) ∘ (Sol.ptHomeo σ A)
  have emb : IsOpenEmbedding i :=
    (j.isOpenEmbedding_an w).comp (Sol.ptHomeo σ A).isOpenEmbedding
  let anchor (t : Sol σ k) := t.comp (p.restrictScalars F)
  have fst (t : Sol σ k) : (e (i (anchor t))).1 = y := by
    apply Subtype.ext
    change f.pt (j.pt (anchor t).pt) = y.val
    rw [hy, show (anchor t).pt = (Sp.map p.toRingHom).pt t.pt from Sol.pt_comp t _,
      ← Scheme.pt.pt_comp, ← Scheme.pt.pt_comp, hp, Scheme.pt.pt_comp, t.pt_over]
  have snd (a : Sol σ A) : (e (i a)).2 = Sol.ptHomeo σ k (a.restrict k) := by
    apply Subtype.ext
    change g.pt (j.pt a.pt) = (a.restrict k).pt
    rw [← Scheme.pt.pt_comp, hj]
    exact (Sol.pt_comp a (IsScalarTower.toAlgHom F k A)).symm
  have same (t : Sol σ k) : (anchor t).restrict k = t :=
    Sol.ext fun r => congrArg t (p.commutes r)
  let W := {b : Sol σ A | ∀ a ∈ S, dist (b a) (b (algebraMap k A (p a))) < ε}
  have hw : IsOpen W := by
    rw [show W = ⋂ a ∈ S, {b : Sol σ A | dist (b a) (b (algebraMap k A (p a))) < ε}
      from by ext; simp [W]]
    exact isOpen_biInter_finset fun a _ => isOpen_lt
      ((Sol.continuous_apply a).dist (Sol.continuous_apply _)) continuous_const
  have cover (z) (hz : (e z).1 = y) : ∃ a ∈ W, i a = z := by
    let t := (Sol.ptHomeo σ k).symm (e z).2
    refine ⟨anchor t, ?_, e.injective (Prod.ext ((fst t).trans hz.symm) ?_)⟩
    · intro a _
      change dist (t (p a)) (t (p (algebraMap k A (p a)))) < ε
      rw [p.commutes, Algebra.algebraMap_self_apply, dist_self]
      exact pos
    · rw [snd, same]
      exact (Sol.ptHomeo σ k).apply_symm_apply _
  filter_upwards [common_connector e (proper_forget σ h).isClosedMap emb hw y cover]
    with u connect b hb
  have endpt : (e (i b)).1 = u :=
    Subtype.ext (Scheme.pt.ext ((Category.assoc _ _ _).trans hb))
  obtain ⟨q, start, finish, path⟩ := connect (anchor (b.restrict k)) b
    (fst _) endpt (by rw [snd, same, snd])
  refine ⟨q, start, finish, fun t => ?_⟩
  have keep : (q t).restrict k = b.restrict k :=
    (Sol.ptHomeo σ k).injective ((snd _).symm.trans ((path t).2.trans (snd _)))
  refine ⟨keep, fun a ha => ?_⟩
  have eq : q t (algebraMap k A (p a)) = b (algebraMap k A (p a)) :=
    DFunLike.congr_fun keep (p a)
  rw [← eq]
  exact (path t).1 a ha

end SectionConjecture.LogBound.LocalSplitting.Receiver.Pullback
