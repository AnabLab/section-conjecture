import OAI.NumberTheory.Transcendence.Modularity.LLC.BVolume
import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields
import Mathlib.AlgebraicGeometry.Morphisms.FlatRank

/-!
# Finite étale covers of a proper scheme are determined by the closed fibre

Let `R` be a strictly henselian local ring, `X → Spec R` proper and `X₀` its fibre over a
separably closed field `κ` under `R → κ` local. By étale proper base change in degree zero, the
clopen subsets of `X` and `X₀` agree. Applied to the graph of a morphism, this shows that
morphisms between finite étale covers of `X₀` lift uniquely to `X` (the full faithfulness in the
Stacks Project, Tag 0A48).
-/

namespace SectionConjecture.Standard.CoverSpecialization

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence (StrictHenselian EtProperBaseChange Et.lcEquiv Et.pull_lcEquiv
  isStrictCenter_closedPoint)

variable {R κ : Type} [CommRing R] [StrictHenselian R] [Field κ] [IsSepClosed κ]
  (ρ : R →+* κ) [IsLocalHom ρ]

/-- Clopen subsets of the closed fibre of a proper scheme over a strictly henselian local ring
lift to clopen subsets of the whole scheme. -/
theorem exists_isClopen_preimage_eq {X X₀ : Scheme.{0}} (f : X ⟶ Spec (.of R)) [IsProper f]
    {i : X₀ ⟶ X} {f₀ : X₀ ⟶ Spec (.of κ)}
    (h : IsPullback i f₀ f (Spec.map (CommRingCat.ofHom ρ))) {S : Set X₀} (hS : IsClopen S) :
    ∃ T : Set X, IsClopen T ∧ i ⁻¹' T = S := by
  have : EtProperBaseChange.{0} := .assembled
  have hq := EtProperBaseChange.qiso (A := ZMod 2) h (isStrictCenter_closedPoint R)
    (isStrictCenter_closedPoint κ) (IsLocalRing.comap_closedPoint ρ) isOfFinAddOrder_of_finite 0
  obtain ⟨a, ha⟩ := hq.surjective (Et.lcEquiv X₀ (ZMod 2) (.charFn _ hS))
  obtain ⟨t, rfl⟩ := (Et.lcEquiv X (ZMod 2)).surjective a
  rw [Et.pull_lcEquiv] at ha
  have ht := (Et.lcEquiv X₀ (ZMod 2)).injective ha
  refine ⟨t ⁻¹' {1}, t.isLocallyConstant.isClopen_fiber 1, ?_⟩
  ext x
  rw [← LocallyConstant.charFn_eq_one (ZMod 2) x hS, ← ht]
  rfl

omit [IsSepClosed κ] in
/-- Every point of a proper scheme over a local ring specializes to a point of the closed
fibre. -/
theorem exists_specializes_closedFiber {X X₀ : Scheme.{0}} (f : X ⟶ Spec (.of R)) [IsProper f]
    {i : X₀ ⟶ X} {f₀ : X₀ ⟶ Spec (.of κ)}
    (h : IsPullback i f₀ f (Spec.map (CommRingCat.ofHom ρ))) (x : X) : ∃ x₀, x ⤳ i x₀ := by
  obtain ⟨y, hy, hxy⟩ := (Scheme.Hom.isClosedMap f).specializingMap
    (IsLocalRing.specializes_closedPoint (f x))
  obtain ⟨x₀, hx₀, -⟩ := Scheme.exists_preimage_of_isPullback h y (IsLocalRing.closedPoint κ)
    (hxy.trans (IsLocalRing.comap_closedPoint ρ).symm)
  exact ⟨x₀, hx₀ ▸ hy⟩

omit [IsSepClosed κ] in
/-- Finite étale covers of `X` and their clopen subsets are controlled by their pullbacks along
`i : X₀ ⟶ X`. -/
structure ControlsCovers {X X₀ : Scheme.{0}} (i : X₀ ⟶ X) : Prop where
  exists_specializes {Z Z₀ : Scheme.{0}} (g : Z ⟶ X) [IsFinite g] [Etale g] {k : Z₀ ⟶ Z}
    {g₀ : Z₀ ⟶ X₀} (h : IsPullback k g₀ g i) (z : Z) : ∃ z₀, z ⤳ k z₀
  exists_isClopen {Z Z₀ : Scheme.{0}} (g : Z ⟶ X) [IsFinite g] [Etale g] {k : Z₀ ⟶ Z}
    {g₀ : Z₀ ⟶ X₀} (h : IsPullback k g₀ g i) {S : Set Z₀} (hS : IsClopen S) :
    ∃ T : Set Z, IsClopen T ∧ k ⁻¹' T = S

/-- The closed fibre of a proper scheme over a strictly henselian ring controls its finite étale
covers. -/
theorem controlsCovers_closedFiber {X X₀ : Scheme.{0}} (f : X ⟶ Spec (.of R)) [IsProper f]
    {i : X₀ ⟶ X} {f₀ : X₀ ⟶ Spec (.of κ)}
    (h : IsPullback i f₀ f (Spec.map (CommRingCat.ofHom ρ))) : ControlsCovers i where
  exists_specializes g _ _ _ _ hg :=
    exists_specializes_closedFiber ρ (g ≫ f) (hg.paste_vert h)
  exists_isClopen g _ _ _ _ hg _ hS :=
    exists_isClopen_preimage_eq ρ (g ≫ f) (hg.paste_vert h) hS

/-- A finite étale morphism to `X` is an isomorphism if its pullback along `i : X₀ ⟶ X` is one,
where every point of `X` specializes to a point of `X₀`. -/
theorem isIso_of_specializes {X X₀ Z Z₀ : Scheme.{0}} {i : X₀ ⟶ X} (hi : ∀ x, ∃ x₀, x ⤳ i x₀)
    (g : Z ⟶ X) [IsFinite g] [Etale g] {k : Z₀ ⟶ Z} {g₀ : Z₀ ⟶ X₀} (hg : IsPullback k g₀ g i)
    [IsIso g₀] : IsIso g := by
  rw [Scheme.Hom.isIso_iff_finrank_eq]
  ext x
  obtain ⟨x₀, hx⟩ := hi x
  have hc := (Scheme.Hom.isLocallyConstant_finrank g).isOpen_fiber (g.finrank (i x₀))
  have h₁ : g.finrank x = g.finrank (i x₀) := hx.mem_open hc rfl
  rw [h₁, ← Scheme.Hom.finrank_of_isPullback _ _ _ _ hg, Scheme.Hom.finrank_eq_one_of_isIso]
  rfl

/-- **Morphisms of finite étale covers lift.** -/
theorem ControlsCovers.exists_hom {X X₀ Y₁ Y₂ Z₁ Z₂ : Scheme.{0}} {i : X₀ ⟶ X}
    (hi : ControlsCovers i)
    (q₁ : Y₁ ⟶ X) (q₂ : Y₂ ⟶ X) [IsFinite q₁] [Etale q₁] [IsFinite q₂] [Etale q₂]
    {j₁ : Z₁ ⟶ Y₁} {r₁ : Z₁ ⟶ X₀} (h₁ : IsPullback j₁ r₁ q₁ i)
    {j₂ : Z₂ ⟶ Y₂} {r₂ : Z₂ ⟶ X₀} (h₂ : IsPullback j₂ r₂ q₂ i)
    (e : Z₁ ⟶ Z₂) (he : e ≫ r₂ = r₁) :
    ∃ g : Y₁ ⟶ Y₂, g ≫ q₂ = q₁ ∧ j₁ ≫ g = e ≫ j₂ := by
  -- The closed fibre of `W = Y₁ ×_X Y₂` is `W₀ = Z₁ ×_{X₀} Z₂`.
  let W := pullback q₁ q₂
  have : IsFinite r₂ := MorphismProperty.of_isPullback (P := @IsFinite) h₂ inferInstance
  have : Etale r₂ := MorphismProperty.of_isPullback (P := @Etale) h₂ inferInstance
  let k : pullback r₁ r₂ ⟶ W := pullback.map r₁ r₂ q₁ q₂ j₁ j₂ i h₁.w.symm h₂.w.symm
  have hk : IsPullback k (pullback.fst r₁ r₂) (pullback.fst q₁ q₂) j₁ := by
    have hr : IsPullback (pullback.snd r₁ r₂ ≫ j₂) (pullback.fst r₁ r₂) q₂ (r₁ ≫ i) :=
      (IsPullback.of_hasPullback r₁ r₂).flip.paste_horiz h₂
    refine IsPullback.of_right (h₁₂ := pullback.snd q₁ q₂) (h₂₂ := q₁) (v₁₃ := q₂) ?_ ?_
      (IsPullback.of_hasPullback q₁ q₂).flip
    · rw [← h₁.w] at hr
      convert hr using 1
      exact pullback.lift_snd ..
    · exact pullback.lift_fst ..
  let γ : Z₁ ⟶ pullback r₁ r₂ := pullback.lift (𝟙 _) e (by simp [he])
  have hγ : γ ≫ pullback.fst r₁ r₂ = 𝟙 _ := pullback.lift_fst ..
  have : IsOpenImmersion γ :=
    OAI.NumberTheory.Transcendence.isOpenImmersion_of_section (pullback.fst r₁ r₂) γ hγ
  have hcl : IsClosed (Set.range γ) := by
    have : IsClosedImmersion (γ ≫ pullback.fst r₁ r₂) := by rw [hγ]; infer_instance
    have : IsClosedImmersion γ := .of_comp γ (pullback.fst r₁ r₂)
    exact γ.isClosedEmbedding.isClosed_range
  have hW := hk.paste_vert h₁
  obtain ⟨T, hT, hTγ⟩ := hi.exists_isClopen (pullback.fst q₁ q₂ ≫ q₁) hW
    ⟨hcl, γ.isOpenEmbedding.isOpen_range⟩
  let U : W.Opens := ⟨T, hT.isOpen⟩
  have : IsClosedImmersion U.ι := by
    refine ⟨?_⟩
    refine ⟨U.ι.isOpenEmbedding.isEmbedding, ?_⟩
    rw [Scheme.Opens.range_ι]
    exact hT.isClosed
  let g₁ : (U : Scheme) ⟶ Y₁ := U.ι ≫ pullback.fst q₁ q₂
  have hkγ : Set.range (γ ≫ k) ⊆ Set.range U.ι := by
    rintro _ ⟨x, rfl⟩
    have : γ x ∈ k ⁻¹' T := hTγ ▸ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact this
  let l : Z₁ ⟶ U := IsOpenImmersion.lift U.ι (γ ≫ k) hkγ
  have hl : l ≫ U.ι = γ ≫ k := IsOpenImmersion.lift_fac ..
  have hU : IsPullback l γ U.ι k := by
    refine IsOpenImmersion.isPullback _ _ _ _ hl.symm ?_
    rw [Scheme.Opens.opensRange_ι]
    exact SetLike.coe_injective hTγ
  have hg : IsPullback l (𝟙 Z₁) g₁ j₁ := by
    simpa only [hγ] using hU.paste_vert hk
  have : Etale g₁ := inferInstance
  have : IsIso g₁ := isIso_of_specializes (hi.exists_specializes q₁ h₁) g₁ hg
  refine ⟨inv g₁ ≫ U.ι ≫ pullback.snd q₁ q₂, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, ← pullback.condition, IsIso.inv_comp_eq]
    simp [g₁]
  · have : j₁ ≫ inv g₁ = l := by
      rw [IsIso.comp_inv_eq, hg.w, Category.id_comp]
    rw [reassoc_of% this, reassoc_of% hl]
    rw [show k ≫ pullback.snd q₁ q₂ = pullback.snd r₁ r₂ ≫ j₂ from pullback.lift_snd ..,
      ← Category.assoc, show γ ≫ pullback.snd r₁ r₂ = e from pullback.lift_snd ..]

/-- **Isomorphisms of finite étale covers lift.** -/
theorem ControlsCovers.exists_iso {X X₀ Y₁ Y₂ Z₁ Z₂ : Scheme.{0}} {i : X₀ ⟶ X}
    (hi : ControlsCovers i)
    (q₁ : Y₁ ⟶ X) (q₂ : Y₂ ⟶ X) [IsFinite q₁] [Etale q₁] [IsFinite q₂] [Etale q₂]
    {j₁ : Z₁ ⟶ Y₁} {r₁ : Z₁ ⟶ X₀} (h₁ : IsPullback j₁ r₁ q₁ i)
    {j₂ : Z₂ ⟶ Y₂} {r₂ : Z₂ ⟶ X₀} (h₂ : IsPullback j₂ r₂ q₂ i)
    (e : Z₁ ≅ Z₂) (he : e.hom ≫ r₂ = r₁) :
    ∃ g : Y₁ ≅ Y₂, g.hom ≫ q₂ = q₁ ∧ j₁ ≫ g.hom = e.hom ≫ j₂ := by
  obtain ⟨g, hg, hj⟩ := hi.exists_hom q₁ q₂ h₁ h₂ e.hom he
  have : IsFinite (g ≫ q₂) := hg ▸ inferInstance
  have : Etale (g ≫ q₂) := hg ▸ inferInstance
  have : IsFinite g := .of_comp g q₂
  have : Etale g := .of_comp g q₂
  have hp : IsPullback j₁ e.hom g j₂ := by
    refine IsPullback.of_bot (v₂₁ := r₂) (v₂₂ := q₂) (h₃₁ := i) ?_ hj h₂
    rwa [he, hg]
  have : IsIso g := isIso_of_specializes (hi.exists_specializes q₂ h₂) g hp
  exact ⟨asIso g, hg, hj⟩

end SectionConjecture.Standard.CoverSpecialization
