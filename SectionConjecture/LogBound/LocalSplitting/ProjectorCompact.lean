import SectionConjecture.LogBound.Extension.Geometric
import SectionConjecture.LogBound.LocalSplitting.ReceiverCompact
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.Geo.An.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Integral

/-!
# Working neighbourhoods over an algebraic extension

Trmark 119–141 and trchoice 46–60. The projection forgetting the extension
of the ground embedding is proper on complex points. When an open chart
over the extension contains the origin, a single compact in this chart
therefore contains the points projecting sufficiently near the origin.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LocalSplitting.Receiver.Pullback

open AlgebraicGeometry CategoryTheory Limits Topology OAI.NumberTheory.Transcendence

variable {F k : Type} [Field F] [Field k] [Algebra F k] [Algebra.IsAlgebraic F k]
  (σ : F →+* ℂ)
  {X Z : Scheme.{0}} {π : X ⟶ Sp F} {f : Z ⟶ X} {g : Z ⟶ Sp k}
  (h : IsPullback f g π (Sp.map (algebraMap F k)))

/-- Forgetting the choice of extension of the given embedding is proper.
The extension need not be finite. -/
theorem proper_forget :
    IsProperMap (f.an (s := Sp.pt σ) h.w) := by
  have hi : IsIntegralHom (Sp.map (algebraMap F k)) :=
    (IsIntegralHom.SpecMap_iff (φ := CommRingCat.ofHom (algebraMap F k))).mpr
      (fun a => Algebra.IsIntegral.isIntegral (R := F) a)
  have : IsIntegralHom f := MorphismProperty.of_isPullback h.flip hi
  exact f.isProperMap_an h.w

variable {A : Type} [CommRing A] [Algebra k A] [Algebra F A] [IsScalarTower F k A]
  (j : Sp A ⟶ Z) [IsOpenImmersion j] (hj : j ≫ g = Sp.map (algebraMap k A))
  (p : A →ₐ[k] k) (c : Sp F ⟶ X)
  (hp : Sp.map p.toRingHom ≫ j ≫ f = Sp.map (algebraMap F k) ≫ c)

omit [Algebra.IsAlgebraic F k] [IsOpenImmersion j] in
include h hj hp in
/-- Every conjugate over the given base point lies in the chart.
The point over the extension is determined by its two projections. -/
theorem origin_fibre (z : Z.pt ℂ) (hg : (Sp.map (algebraMap F k)).pt (g.pt z) = Sp.pt σ)
    (hz : f.pt z = c.pt (Sp.pt σ)) :
    ∃ b : Sol σ A, j.pt b.pt = z := by
  let t : Sol σ k := Sol.ofPt (g.pt z) hg
  refine ⟨t.comp (p.restrictScalars F), ?_⟩
  have ht : t.pt = g.pt z := Sol.pt_ofPt _ _
  rw [Sol.pt_comp, ht]
  change j.pt ((Sp.map p.toRingHom).pt (g.pt z)) = z
  apply Scheme.pt.ext
  apply h.hom_ext
  · rw [← Scheme.pt.hom_pt, ← Scheme.pt.hom_pt, ← Scheme.pt.pt_comp,
      ← Scheme.pt.pt_comp, hp, Scheme.pt.pt_comp, hg, hz]
  · have he : p.toRingHom.comp (algebraMap k A) = RingHom.id k := p.comp_algebraMap
    rw [← Scheme.pt.hom_pt, ← Scheme.pt.hom_pt, ← Scheme.pt.pt_comp,
      ← Scheme.pt.pt_comp, hj, ← Sp.map_comp, he, Sp.map_id, Scheme.pt.pt_id]

include h hj hp in
/-- On a proper model the whole inverse image of a neighbourhood of
the given rational origin is captured by one compact in the chart. -/
theorem compact_near_origin [IsProper π] (y : π.An (Sp.pt σ)) (hy : y.val = c.pt (Sp.pt σ)) :
    ∃ P : Set (Sol σ A), IsCompact P ∧
      ∀ᶠ u in 𝓝 y, ∀ b : Sol σ A, b.pt.hom ≫ j ≫ f = u.val.hom → b ∈ P := by
  have w : j ≫ g ≫ Sp.map (algebraMap F k) = Sp.map (algebraMap F A) := by
    rw [← Category.assoc, hj, ← Sp.map_comp, ← IsScalarTower.algebraMap_eq]
  let e := (j.an (s := Sp.pt σ) w) ∘ (Sol.ptHomeo σ A)
  have he : IsOpenEmbedding e :=
    (j.isOpenEmbedding_an w).comp (Sol.ptHomeo σ A).isOpenEmbedding
  have hr : (f.an h.w) ⁻¹' {y} ⊆ Set.range e := by
    intro z hz
    have hz' : f.pt z.val = y.val := congrArg Subtype.val (show f.an h.w z = y from hz)
    obtain ⟨b, hb⟩ := origin_fibre σ h j hj p c hp z.val
      ((Scheme.pt.pt_comp _ _ _).symm.trans z.property) (hz'.trans hy)
    exact ⟨b, Subtype.ext hb⟩
  obtain ⟨P, hP, hw⟩ := compact_patch σ he (proper_forget σ h) y hr
  refine ⟨P, hP, ?_⟩
  filter_upwards [hw] with u hu b hb
  have hbu : f.an h.w (e b) = u := by
    apply Subtype.ext
    apply Scheme.pt.ext
    exact (Category.assoc _ _ _).trans hb
  obtain ⟨b', hb', eq⟩ := hu (e b) hbu
  exact he.injective eq ▸ hb'

omit [Algebra.IsAlgebraic F k] in
include h in
private theorem pair_square :
    IsPullback (pullback.map g g π π f f (Sp.map (algebraMap F k)) h.w.symm h.w.symm)
      (pullback.snd g g ≫ g) (pullback.snd π π ≫ π) (Sp.map (algebraMap F k)) := by
  refine IsPullback.paste_vert ?_ h
  exact IsPullback.paste_twist_right h (.of_hasPullback π π) g f h.w.symm _ _
    (.of_hasPullback g g) (pullback.lift_fst ..) (pullback.lift_snd ..)

include h in
/-- In the two-argument chart, keep the second model point at the
origin. All chart points with the prescribed projections are captured
by the same compact, before selecting any of the complex embeddings. -/
theorem compact_pair [IsProper π] (J : Sp A ⟶ pullback g g) [IsOpenImmersion J]
    (hJ : J ≫ pullback.snd g g ≫ g = Sp.map (algebraMap k A))
    (p : A →ₐ[k] k) (c : Sp F ⟶ X) (hc : c ≫ π = 𝟙 _)
    (hL : Sp.map p.toRingHom ≫ J ≫ pullback.fst g g ≫ f = Sp.map (algebraMap F k) ≫ c)
    (hR : Sp.map p.toRingHom ≫ J ≫ pullback.snd g g ≫ f = Sp.map (algebraMap F k) ≫ c)
    (y : π.An (Sp.pt σ)) (hy : y.val = c.pt (Sp.pt σ)) :
    ∃ P : Set (Sol σ A), IsCompact P ∧
      ∀ᶠ u in 𝓝 y, ∀ b : Sol σ A,
        b.pt.hom ≫ J ≫ pullback.fst g g ≫ f = u.val.hom →
        b.pt.hom ≫ J ≫ pullback.snd g g ≫ f = y.val.hom → b ∈ P := by
  let δ := pullback.lift (𝟙 X) (π ≫ c) (by simp [hc] : 𝟙 X ≫ π = (π ≫ c) ≫ π)
  have hδ : δ ≫ pullback.snd π π ≫ π = π := by simp [δ, pullback.lift_snd_assoc, hc]
  let q := pullback.map g g π π f f (Sp.map (algebraMap F k)) h.w.symm h.w.symm
  have hp : Sp.map p.toRingHom ≫ J ≫ q = Sp.map (algebraMap F k) ≫ c ≫ δ := by
    apply pullback.hom_ext
    · simpa [q, δ, pullback.map, pullback.lift_fst] using hL
    · simp only [q, δ, pullback.map, Category.assoc, pullback.lift_snd]
      rw [← Category.assoc c π c, hc, Category.id_comp, hR]
  have hy' : (δ.an hδ y).val = (c ≫ δ).pt (Sp.pt σ) := by
    rw [Scheme.Hom.an_val, Scheme.pt.pt_comp, hy]
  obtain ⟨P, hP, hnear⟩ :=
    compact_near_origin σ (pair_square h) J hJ p (c ≫ δ) hp (δ.an hδ y) hy'
  refine ⟨P, hP, ?_⟩
  filter_upwards [((δ.continuous_an hδ).tendsto y).eventually hnear] with u hu b hb hk
  apply hu b
  change b.pt.hom ≫ J ≫ q = u.val.hom ≫ δ
  apply pullback.hom_ext
  · simpa [q, δ, pullback.map, pullback.lift_fst] using hb
  · have e : u.val.hom ≫ π = (Sp.pt σ).hom := congrArg Scheme.pt.hom u.property
    have ey : y.val.hom = (Sp.pt σ).hom ≫ c := congrArg Scheme.pt.hom hy
    simpa [q, δ, pullback.map, pullback.lift_snd, ← e, ey] using hk

section Model

open SAV AV Vertical Projection Projection.Geometry Counterexample.Coordinates
attribute [local instance] completedAlgebra

private theorem zero_left {E : Type} [Field E] (B : AbVar E) {L : Type} [Field L] [Algebra E L] :
    (Additive.toMul (0 : B.Point L)).left =
      Sp.map (algebraMap E L) ≫ (Additive.toMul (0 : B.Point E)).left := by
  have e := (B.map (Algebra.ofId E L)).map_zero
  exact congrArg (fun z : B.Point L => (Additive.toMul z).left) e.symm

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} (P : Projector G p)
  {A : Type} [CommRing A] [Algebra k A]

/-- The projection of the geometric origin is the model origin over the inclusion. -/
theorem projected_zero :
    (Additive.toMul (0 : (target P).Point k)).left ≫
        pullback.fst P.A.sch.hom (Projection.Geometry.ground P) =
      Sp.map P.incl ≫ (Additive.toMul (0 : P.A.Point P.F)).left := by
  have : Epi (Sp.map (algebraMap k ℂ_[p])) := by unfold Sp.map; infer_instance
  apply (cancel_epi (Sp.map (algebraMap k ℂ_[p]))).mp
  have e : (algebraMap k ℂ_[p]).comp P.incl = algebraMap P.F ℂ_[p] := RingHom.ext P.compatible
  rw [← Category.assoc, ← zero_left (target P), ← down_left, map_zero,
    ← Category.assoc, ← Sp.map_comp, e, ← zero_left P.A]

/-- The working compact for the arithmetic model and its actual origin.
The first projection is evaluated at the selected complex embedding. -/
theorem compact_projector_pair [Algebra P.F ℂ] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    (J : Sp A ⟶ pullback (target P).sch.hom (target P).sch.hom) [IsOpenImmersion J]
    (hJ : J ≫ pullback.snd _ _ ≫ (target P).sch.hom = Sp.map (algebraMap k A))
    (a : A →ₐ[k] k)
    (hL : Sp.map a.toRingHom ≫ J ≫ pullback.fst _ _ =
      (Additive.toMul (0 : (target P).Point k)).left)
    (hR : Sp.map a.toRingHom ≫ J ≫ pullback.snd _ _ =
      (Additive.toMul (0 : (target P).Point k)).left) :
    letI : Algebra P.F A := ((algebraMap k A).comp P.incl).toAlgebra
    ∃ K : Set (Sol (algebraMap P.F ℂ) A), IsCompact K ∧
      ∀ᶠ u in 𝓝 (0 : (model P.A).pt (Vertical.base P.F ℂ)), ∀ b : Sol (algebraMap P.F ℂ) A,
        b.pt.hom ≫ J ≫ pullback.fst _ _ ≫ pullback.fst P.A.sch.hom (Projection.Geometry.ground P) =
          (Additive.toMul ((points P.A ℂ).symm u)).left →
        b.pt.hom ≫ J ≫ pullback.snd _ _ ≫ pullback.fst P.A.sch.hom (Projection.Geometry.ground P) =
          (Additive.toMul (0 : P.A.Point ℂ)).left → b ∈ K := by
  let : Algebra P.F k := P.incl.toAlgebra
  let : Algebra P.F A := ((algebraMap k A).comp P.incl).toAlgebra
  have : IsScalarTower P.F k A := .of_algebraMap_eq' rfl
  have : IsScalarTower ℚ P.F k := .of_algebraMap_eq' (RingHom.ext_rat _ _)
  have := Algebra.IsAlgebraic.tower_top (K := ℚ) (A := k) P.F
  let c := (Additive.toMul (0 : P.A.Point P.F)).left
  have hc : c ≫ P.A.sch.hom = 𝟙 _ :=
    (Over.w (Additive.toMul (0 : P.A.Point P.F))).trans (Spec.map_id _)
  let y : (model P.A).pt (Vertical.base P.F ℂ) := 0
  have hy : y.val = c.pt (Sp.pt (algebraMap P.F ℂ)) := by
    apply Scheme.pt.ext
    change (Additive.toMul ((points P.A ℂ).symm 0)).left = _
    rw [map_zero]
    exact zero_left P.A
  have h : IsPullback (pullback.fst P.A.sch.hom (Projection.Geometry.ground P)) (target P).sch.hom
      P.A.sch.hom (Sp.map (algebraMap P.F k)) := IsPullback.of_hasPullback ..
  obtain ⟨K, hK, H⟩ := compact_pair (algebraMap P.F ℂ) h J hJ a c hc
    (by rw [← Category.assoc J, ← Category.assoc, hL]; exact projected_zero P)
    (by rw [← Category.assoc J, ← Category.assoc, hR]; exact projected_zero P) y hy
  refine ⟨K, hK, ?_⟩
  filter_upwards [H] with u hu b h₁ h₂
  apply hu b h₁
  change _ = (Additive.toMul ((points P.A ℂ).symm 0)).left
  rw [map_zero]
  exact h₂

end Model

end SectionConjecture.LogBound.LocalSplitting.Receiver.Pullback
