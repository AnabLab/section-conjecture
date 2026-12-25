import SectionConjecture.AbelianVarieties.GoodReduction
import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

/-!
# Translating an open subset over every point of the special fibre

Let `G` be a smooth group scheme with geometrically connected fibres over a strictly henselian
local ring `R`, and let `U` be an open subset that meets the special fibre. For every point `z` of
the special fibre there is a section `a` of `G` such that `U` contains both translates `z * a` and
`z * a⁻¹` (`exists_translate_mem`): over the residue field `κ(z)`, the conditions define a nonempty
open subset of `G ×_R κ(z)`, whose image in the special fibre is open, so that it contains the
reduction of a section by Hensel's lemma.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace SectionConjecture.Standard.GoodReductionDescent

variable {R : Type} [CommRing R] {G : Over (Spec (.of R))}

open IsLocalRing

/-- Translation by a section `a` of `G`. -/
def translate [GrpObj G] (a : 𝟙_ (Over (Spec (.of R))) ⟶ G) : G ⟶ G := lift (𝟙 G) (toUnit G ≫ a) ≫ μ

variable [GrpObj G] [Smooth G.hom] [GeometricallyConnected G.hom]

omit [Smooth G.hom] [GeometricallyConnected G.hom] in
theorem translate_eq (a : 𝟙_ (Over (Spec (.of R))) ⟶ G) :
    translate a = 𝟙 G * (toUnit G ≫ a) := rfl

/-- A morphism from the spectrum of a field `K` to the closed point of a local scheme factors
through the residue field. -/
theorem exists_fac_residue [IsLocalRing R] {K : Type} [Field K] (t : Spec (.of K) ⟶ Spec (.of R))
    (ht : ∀ x, t x = closedPoint R) :
    ∃ s : Spec (.of K) ⟶ Spec (.of (ResidueField R)),
      s ≫ Spec.map (CommRingCat.ofHom (residue R)) = t := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective t
  have : IsLocalHom φ.hom := by
    refine ((local_hom_TFAE φ.hom).out 1 5).mpr ?_
    exact congrArg PrimeSpectrum.asIdeal (ht (closedPoint K))
  refine ⟨Spec.map (CommRingCat.ofHom (ResidueField.lift φ.hom)), ?_⟩
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ResidueField.lift_comp_residue]
  rfl

/-- The image in `G` of an open subset of `G ×_R K`, for a field `K` over the residue field of `R`,
is the intersection of the special fibre with an open subset of `G`. -/
theorem exists_isOpen_image [IsLocalRing R] {K : Type} [Field K] (t : Spec (.of K) ⟶ Spec (.of R))
    (ht : ∀ x, t x = closedPoint R) {X : Scheme.{0}} (f : X ⟶ Spec (.of R))
    (W : (pullback f t).Opens) :
    ∃ O : X.Opens, ∀ x, x ∈ pullback.fst f t '' W ↔ x ∈ O ∧ f x = closedPoint R := by
  obtain ⟨s, hs⟩ := exists_fac_residue t ht
  let i := Spec.map (CommRingCat.ofHom (residue R))
  have hi : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective _ residue_surjective
  have hir (x) : i x = closedPoint R := by
    have : x = closedPoint (ResidueField R) := Subsingleton.elim _ _
    rw [this]
    exact comap_closedPoint (residue R)
  let q : pullback f t ⟶ pullback f i := pullback.lift (pullback.fst f t) (pullback.snd f t ≫ s) (by
    rw [Category.assoc, hs, pullback.condition])
  have hq1 : q ≫ pullback.fst f i = pullback.fst f t := pullback.lift_fst _ _ _
  have hq2 : q ≫ pullback.snd f i = pullback.snd f t ≫ s := pullback.lift_snd _ _ _
  have hsq : IsPullback q (pullback.snd f t) (pullback.snd f i) s := by
    refine IsPullback.of_right (h₁₂ := pullback.fst f i) (h₂₂ := i) (v₁₃ := f) ?_ hq2
      (IsPullback.of_hasPullback f i).flip.flip
    rw [hq1, hs]
    exact IsPullback.of_hasPullback f t
  have : UniversallyOpen s := inferInstance
  have : UniversallyOpen q := MorphismProperty.of_isPullback hsq.flip this
  have hopen := q.isOpenMap _ W.isOpen
  obtain ⟨O, hO, hOq⟩ := (pullback.fst f i).isClosedEmbedding.isInducing.isOpen_iff.mp hopen
  refine ⟨⟨O, hO⟩, fun x ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨w, hw, rfl⟩
    have h1 : q w ∈ (pullback.fst f i) ⁻¹' O := hOq ▸ ⟨w, hw, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← hq1]
      exact h1
    · rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
      exact ht _
  · rintro ⟨hx, hfx⟩
    obtain ⟨y, hy, -⟩ := Scheme.exists_preimage_of_isPullback (IsPullback.of_hasPullback f i) x
      (closedPoint (ResidueField R)) (hfx.trans (hir _).symm)
    have h1 : y ∈ (pullback.fst f i) ⁻¹' O := by
      change (pullback.fst f i) y ∈ O
      exact hy ▸ hx
    rw [hOq] at h1
    obtain ⟨w, hw, hwy⟩ := h1
    refine ⟨w, hw, ?_⟩
    rw [← hq1, Scheme.Hom.comp_apply, hwy]
    exact hy

/-- **Translating an open subset to a point of the special fibre and to its inverse.** -/
theorem exists_translate_mem [HenselianLocalRing R] [IsSepClosed (ResidueField R)]
    (U : G.left.Opens) {u : G.left} (hu : u ∈ U) (hu0 : G.hom u = closedPoint R)
    {z : G.left} (hz : G.hom z = closedPoint R) :
    ∃ a : 𝟙_ (Over (Spec (.of R))) ⟶ G,
      (translate a).left z ∈ U ∧ (translate a⁻¹).left z ∈ U := by
  let κz : Type := G.left.residueField z
  let c₀ : Spec (.of κz) ⟶ G.left := G.left.fromSpecResidueField z
  let pt : Spec (.of κz) := closedPoint κz
  have hc₀ (x : Spec (.of κz)) : c₀ x = z := G.left.fromSpecResidueField_apply z x
  let t₀ : Spec (.of κz) ⟶ Spec (.of R) := c₀ ≫ G.hom
  have ht₀ (x : Spec (.of κz)) : t₀ x = closedPoint R := by
    rw [Scheme.Hom.comp_apply, hc₀, hz]
  -- the fibre of `G` over `κ(z)`
  let pr : pullback G.hom t₀ ⟶ G.left := pullback.fst _ _
  let sn : pullback G.hom t₀ ⟶ Spec (.of κz) := pullback.snd _ _
  have hE : pr ≫ G.hom = sn ≫ t₀ := pullback.condition
  let E : Over (Spec (.of R)) := Over.mk (pr ≫ G.hom)
  let p : E ⟶ G := Over.homMk pr
  let K : Over (Spec (.of R)) := Over.mk t₀
  let c' : K ⟶ G := Over.homMk c₀
  let sK : E ⟶ K := Over.homMk sn hE.symm
  have : Smooth sn := inferInstanceAs (Smooth (pullback.snd G.hom t₀))
  have : ConnectedSpace ↥(pullback G.hom t₀) := inferInstance
  have : IsIntegral (pullback G.hom t₀) := Scheme.Hom.isIntegral_of_smooth sn
  let α : E ⟶ G := (sK ≫ c') * p
  let β : E ⟶ G := (sK ≫ c') * p⁻¹
  -- `α` and `β` meet `U`, as they become `p` after an automorphism of `E` over `κ(z)`
  have hdom (δ : E ⟶ G) (γ : E ⟶ G)
      (h : ∀ θ : E ⟶ E, θ ≫ sK = sK → θ ≫ p = γ → θ ≫ δ = p) :
      ∃ x : ↥(pullback G.hom t₀), δ.left x ∈ U := by
    let θ : E ⟶ E := Over.homMk (pullback.lift γ.left sn (by
      rw [Over.w γ]
      exact hE)) (by
        change _ ≫ pr ≫ G.hom = _
        rw [← Category.assoc, show pullback.lift γ.left sn _ ≫ pr = γ.left from
          pullback.lift_fst _ _ _]
        exact Over.w γ)
    have h1 := h θ (Over.OverMorphism.ext (pullback.lift_snd _ _ _))
      (Over.OverMorphism.ext (pullback.lift_fst _ _ _))
    obtain ⟨x, hx, -⟩ := Scheme.exists_preimage_of_isPullback (IsPullback.of_hasPullback G.hom t₀)
      u pt (hu0.trans (ht₀ _).symm)
    refine ⟨θ.left x, ?_⟩
    have h2 : θ.left ≫ δ.left = pr := congrArg Over.Hom.left h1
    rw [← Scheme.Hom.comp_apply]
    change (θ.left ≫ δ.left) x ∈ U
    rw [h2]
    exact hx ▸ hu
  obtain ⟨x₁, hx₁⟩ := hdom α ((sK ≫ c')⁻¹ * p) fun θ h1 h2 ↦ by
    rw [MonObj.comp_mul, reassoc_of% h1, h2, mul_inv_cancel_left]
  obtain ⟨x₂, hx₂⟩ := hdom β (p⁻¹ * (sK ≫ c')) fun θ h1 h2 ↦ by
    rw [MonObj.comp_mul, reassoc_of% h1, GrpObj.comp_inv, h2, mul_inv_rev, inv_inv,
      mul_inv_cancel_left]
  let W : (pullback G.hom t₀).Opens := α.left ⁻¹ᵁ U ⊓ β.left ⁻¹ᵁ U
  obtain ⟨x, hx⟩ : (W : Set ↥(pullback G.hom t₀)).Nonempty :=
    nonempty_preirreducible_inter (α.left ⁻¹ᵁ U).isOpen (β.left ⁻¹ᵁ U).isOpen ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
  obtain ⟨O, hO⟩ := exists_isOpen_image t₀ ht₀ G.hom W
  -- a section of `G` through the image of `W`
  have : OAI.NumberTheory.Transcendence.StrictHenselian R :=
    { toHenselianLocalRing := inferInstance, sepClosed := inferInstance }
  obtain ⟨hxO, hxR⟩ := (hO _).mp ⟨x, hx, rfl⟩
  obtain ⟨v, hv⟩ := OAI.NumberTheory.Transcendence.Hensel.smooth_strict_lift (O.ι ≫ G.hom)
    (𝟙 (Spec (.of R))) ⟨⟨_, hxO⟩, hxR⟩
  let a' : Spec (.of R) ⟶ G.left := v ≫ O.ι
  have ha : a' ≫ G.hom = 𝟙 _ := (Category.assoc _ _ _).trans hv
  let a : 𝟙_ (Over (Spec (.of R))) ⟶ G := Over.homMk a' ha
  obtain ⟨w, hw, hwa⟩ := (hO (a' (closedPoint R))).mpr ⟨by
    change O.ι (v (closedPoint R)) ∈ O
    exact (v (closedPoint R)).2, by
    exact congrArg (fun f : Spec (.of R) ⟶ Spec (.of R) ↦ f (closedPoint R)) ha⟩
  -- the point `(a, z)` of the fibre lies in `W`
  let a₀ : Spec (.of κz) ⟶ pullback G.hom t₀ := pullback.lift (t₀ ≫ a') (𝟙 _) (by
    rw [Category.assoc, ha, Category.comp_id, Category.id_comp])
  have ha₁ : a₀ ≫ pr = t₀ ≫ a' := pullback.lift_fst _ _ _
  have ha₂ : a₀ ≫ sn = 𝟙 _ := pullback.lift_snd _ _ _
  have hsq : IsPullback a₀ t₀ pr a' := by
    refine (IsPullback.of_right (h₁₂ := sn) (h₂₂ := G.hom) (v₁₃ := t₀) ?_ ha₁
      (IsPullback.of_hasPullback G.hom t₀).flip)
    rw [ha₂, ha]
    exact IsPullback.of_horiz_isIso ⟨by simp⟩
  obtain ⟨y, hy, -⟩ := Scheme.exists_preimage_of_isPullback hsq w (closedPoint R) hwa
  let A₀ : K ⟶ E := Over.homMk a₀ (by
    change a₀ ≫ pr ≫ G.hom = t₀
    rw [reassoc_of% ha₁, ha, Category.comp_id])
  have hA₁ : A₀ ≫ sK = 𝟙 K := Over.OverMorphism.ext ha₂
  have hA₂ : A₀ ≫ p = c' ≫ toUnit G ≫ a := by
    rw [← Category.assoc, toUnit_unique (c' ≫ toUnit G) (toUnit K)]
    exact Over.OverMorphism.ext ha₁
  have hα : A₀ ≫ α = c' ≫ translate a := by
    rw [translate_eq, MonObj.comp_mul, MonObj.comp_mul, reassoc_of% hA₁, hA₂, Category.comp_id]
  have hβ : A₀ ≫ β = c' ≫ translate a⁻¹ := by
    rw [translate_eq, MonObj.comp_mul, MonObj.comp_mul, reassoc_of% hA₁, GrpObj.comp_inv, hA₂,
      Category.comp_id, ← GrpObj.comp_inv, ← GrpObj.comp_inv]
  have fin {δ : E ⟶ G} {τ : G ⟶ G} (h : A₀ ≫ δ = c' ≫ τ) (hδ : δ.left w ∈ U) :
      τ.left z ∈ U := by
    have h1 : a₀ ≫ δ.left = c₀ ≫ τ.left := congrArg Over.Hom.left h
    have h2 : τ.left z = δ.left w := by
      rw [← hc₀ y, ← hy, ← Scheme.Hom.comp_apply, ← h1, Scheme.Hom.comp_apply]
    rwa [h2]
  exact ⟨a, fin hα hw.1, fin hβ hw.2⟩

end SectionConjecture.Standard.GoodReductionDescent
