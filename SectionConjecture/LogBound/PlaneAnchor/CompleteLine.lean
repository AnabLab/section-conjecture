import SectionConjecture.LogBound.PlaneAnchor.InfinityPoints
import SectionConjecture.LogBound.PlaneAnchor.PlaneNodes
import OAI.NumberTheory.Transcendence.Geo.An.CP

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open AlgebraicGeometry MvPolynomial OAI.NumberTheory.Transcendence.Analytic

/-- C2.5 of #2721, trperiod, Lemma `lem:gen`. Complete the affine line
inside the projective curve. The point at infinity must belong to the
joining component and the curve allows no isolated extra points. -/
theorem complete_line {T : Scheme.{0}} (t : T.pt ℂ) {d : ℕ} (a : Terms d → ℂ)
    (monic : eval ![1, 0, 0] (form a) ≠ 0) {X : Type}
    [TopologicalSpace X] [CompactSpace X] [ConnectedSpace X]
    (f : C(X, CP (Fin 3))) (inj : Function.Injective f)
    (inside : ∀ x, f x ∈ (model a).image (Sp.pt (RingHom.id ℂ)))
    (affine : ∀ z : Fin 2 → ℂ, (∃ x, PSpace.Rep (f x) ![z 1, 1, z 0]) ↔ z 1 = 0) :
    Nonempty (X ≃ₜ (PSpace.rel (Fin 2) T).pt t) := by
  classical
  let e : Fin 2 ↪ Fin 3 := Fin.succEmb 2
  have hlift : Continuous (PSpace.relPtLift t (ι := Fin 2)) := by
    apply Continuous.subtype_mk
    apply (PSpace.rel_pb (Fin 2) T).isEmbedding_pt.continuous_iff.mpr
    apply Continuous.prodMk
    · simp only [CategoryTheory.IsPullback.ptLift_fst]; exact continuous_const
    · simp only [CategoryTheory.IsPullback.ptLift_snd]; exact continuous_id
  have hrelPt {ι : Type} [Finite ι] :
      Continuous (PSpace.relPt (ι := ι) (S := T) (s := t)) :=
    (Scheme.Hom.continuous_pt _).comp continuous_subtype_val
  -- The standard line `[0 : u : v]` of the plane.
  let ℓ : CP (Fin 2) → CP (Fin 3) := fun p =>
    PSpace.relPt ((PSpace.relEmb T e).pt (PSpace.relPtLift t p))
  have hemb : Continuous fun y : (PSpace.rel (Fin 2) T).pt t => (PSpace.relEmb T e).pt y := by
    apply Continuous.subtype_mk
    exact (Scheme.Hom.continuous_pt _).comp continuous_subtype_val
  have hℓc : Continuous ℓ := hrelPt.comp (hemb.comp hlift)
  have hℓi : Function.Injective ℓ := by
    have := PSpace.isClosedImmersion_relEmb T e
    intro p q h
    exact (PSpace.relPtEquiv (Fin 2) t).symm.injective
      (SFT.Hom.injective_pt _ (PSpace.relPt_injective h))
  have hvec (v : Fin 2 → ℂ) : (PSpace.embMat ℂ e).mulVec v = ![0, v 0, v 1] := by
    funext j
    fin_cases j
    · exact PSpace.embMat_mulVec_out e v (by simp [e, Fin.range_succ])
    · exact PSpace.embMat_mulVec_at e v 0
    · exact PSpace.embMat_mulVec_at e v 1
  have hrep (p : CP (Fin 2)) (v : Fin 2 → ℂ) (hv : PSpace.Rep p v) :
      PSpace.Rep (ℓ p) ![0, v 0, v 1] := by
    rw [← hvec v]
    exact PSpace.Rep.relEmb e (x := PSpace.relPtLift t p) (by rwa [PSpace.relPt_lift])
  -- Affine points of the image lie on the line.
  have hA (x : X) (hx : PSpace.InChart (f x) 1) : f x ∈ Set.range ℓ := by
    set w := PSpace.normVec 1 (f x) with hw_def
    have hw : PSpace.Rep (f x) w := hx.rep
    have h1 : w 1 = 1 := hx.normVec_self
    have hw' : PSpace.Rep (f x) ![w 0, 1, w 2] := by
      convert hw using 1
      funext j
      fin_cases j <;> simp [h1]
    have h0 : w 0 = 0 := by
      have h := (affine ![w 2, w 0]).mp ⟨x, by simpa using hw'⟩
      simpa using h
    have hne : (![1, w 2] : Fin 2 → ℂ) ≠ 0 := fun h => by simpa using congrFun h 0
    refine ⟨CP.proj ![1, w 2], ?_⟩
    have := hrep _ _ (CP.rep_proj hne)
    rw [h0] at hw'
    exact this.unique (by simpa using hw')
  -- The affine part of the line lies in the image.
  have hB (p : CP (Fin 2)) (hp : PSpace.InChart p 0) : ℓ p ∈ Set.range f := by
    have hv := hrep p _ hp.rep
    rw [hp.normVec_self] at hv
    obtain ⟨x, hx⟩ := (affine ![PSpace.normVec 0 p 1, 0]).mpr (by simp)
    exact ⟨x, hx.unique (by simpa using hv)⟩
  have hfc : IsClosed (Set.range f) := (isCompact_range f.continuous).isClosed
  have hC : Set.range ℓ ⊆ Set.range f := by
    rintro _ ⟨p, rfl⟩
    have hp : p ∈ closure {q : CP (Fin 2) | PSpace.InChart q 0} := CP.dense_inChart 0 p
    exact closure_minimal (by rintro _ ⟨q, hq, rfl⟩; exact hB q hq) hfc
      (image_closure_subset_closure_image hℓc ⟨p, hp, rfl⟩)
  -- Only finitely many image points are off the line.
  have hS : (Set.range f \ Set.range ℓ).Finite := by
    refine ((infinity_points a monic).image fun z => (model a).j.pt z.val).subset ?_
    rintro _ ⟨⟨x, rfl⟩, hxl⟩
    obtain ⟨z, hz⟩ := inside x
    refine ⟨z, fun hmem => hxl (hA x ?_), hz⟩
    rw [← hz]
    exact PSpace.inChart_iff.mpr hmem
  have hE : Set.range f ⊆ Set.range ℓ := by
    intro y hy
    by_contra hyl
    have hCl : IsClosed (Set.range ℓ ∪ ((Set.range f \ Set.range ℓ) \ {y})) :=
      (isCompact_range hℓc).isClosed.union (hS.subset Set.sdiff_subset).isClosed
    have hyC : y ∉ Set.range ℓ ∪ ((Set.range f \ Set.range ℓ) \ {y}) := by
      rintro (h | h)
      · exact hyl h
      · exact h.2 rfl
    have hsub : Set.range f ⊆ {y} ∪ (Set.range ℓ ∪ ((Set.range f \ Set.range ℓ) \ {y})) := by
      intro z hz
      by_cases hzy : z = y
      · exact Or.inl hzy
      · by_cases hzl : z ∈ Set.range ℓ
        · exact Or.inr (Or.inl hzl)
        · exact Or.inr (Or.inr ⟨⟨hz, hzl⟩, hzy⟩)
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp
        (isPreconnected_range f.continuous) _ _ isClosed_singleton hCl hsub
        (by
          ext z
          simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
            iff_false, not_and]
          rintro - rfl h
          exact hyC h) with h | h
    · obtain ⟨p⟩ : Nonempty (CP (Fin 2)) := inferInstance
      exact hyl ⟨p, h (hC ⟨p, rfl⟩)⟩
    · exact hyC (h hy)
  have hEq : Set.range f = Set.range ℓ := hE.antisymm hC
  have hfe : Topology.IsClosedEmbedding f := f.continuous.isClosedEmbedding inj
  have hℓe : Topology.IsClosedEmbedding ℓ := hℓc.isClosedEmbedding hℓi
  let e4 : CP (Fin 2) ≃ₜ (PSpace.rel (Fin 2) T).pt t :=
    { toEquiv := (PSpace.relPtEquiv (Fin 2) t).symm
      continuous_toFun := hlift
      continuous_invFun := hrelPt }
  exact ⟨hfe.isEmbedding.toHomeomorph.trans ((Homeomorph.setCongr hEq).trans
    (hℓe.isEmbedding.toHomeomorph.symm.trans e4))⟩

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
