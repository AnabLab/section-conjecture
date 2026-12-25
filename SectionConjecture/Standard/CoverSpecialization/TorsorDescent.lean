import SectionConjecture.Standard.CoverSpecialization.Torsor
import OAI.ArithmeticGeometry.Models.SpreadingOut.TensorDomain

/-!
# Descent of torsors along extensions of algebraically closed fields

A flat, surjective, open morphism with geometrically connected fibres controls the finite étale covers
of its target. This applies to base change along an extension of algebraically closed fields.
Torsors descend along such morphisms as soon as the underlying cover does.
-/

open OAI.ArithmeticGeometry.Models.SpreadingOut.TensorDomain.Construction
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

namespace SectionConjecture.Standard.CoverSpecialization

/-- Clopen subsets descend along open surjections with connected fibres. -/
theorem exists_isClopen_preimage_of_isConnected {Z Z₀ : Type*} [TopologicalSpace Z]
    [TopologicalSpace Z₀] {k : Z₀ → Z} (ho : IsOpenMap k)
    (hs : ∀ z, _root_.IsConnected (k ⁻¹' {z})) {S : Set Z₀} (hS : IsClopen S) :
    ∃ T : Set Z, IsClopen T ∧ k ⁻¹' T = S := by
  have hpre : k ⁻¹' (k '' S) = S := by
    refine Set.Subset.antisymm ?_ (Set.subset_preimage_image k S)
    rintro x ⟨y, hy, hxy⟩
    exact (hs (k x)).isPreconnected.subset_isClopen hS ⟨y, hxy, hy⟩ rfl
  have hpre' : k ⁻¹' (k '' Sᶜ) = Sᶜ := by
    refine Set.Subset.antisymm ?_ (Set.subset_preimage_image k Sᶜ)
    rintro x ⟨y, hy, hxy⟩
    exact (hs (k x)).isPreconnected.subset_isClopen hS.compl ⟨y, hxy, hy⟩ rfl
  have hcompl : (k '' S)ᶜ = k '' Sᶜ := by
    have hsurj : Function.Surjective k := fun z ↦ (hs z).nonempty
    rw [← (Set.preimage_injective.mpr hsurj).eq_iff, Set.preimage_compl, hpre, hpre']
  exact ⟨k '' S, ⟨⟨hcompl ▸ ho _ hS.compl.isOpen⟩, ho _ hS.isOpen⟩, hpre⟩

/-- An open morphism with geometrically connected fibres controls the finite étale covers of its
target. -/
theorem controlsCovers_of_geometricallyConnected {X X₀ : Scheme.{0}} (i : X₀ ⟶ X)
    [UniversallyOpen i] [GeometricallyConnected i] : ControlsCovers i where
  exists_specializes g _ _ k _ h z := by
    have : GeometricallyConnected k :=
      MorphismProperty.of_isPullback (P := @GeometricallyConnected) h.flip inferInstance
    obtain ⟨z₀, rfl⟩ := k.surjective z
    exact ⟨z₀, specializes_rfl⟩
  exists_isClopen g _ _ k _ h _ hS := by
    have : GeometricallyConnected k :=
      MorphismProperty.of_isPullback (P := @GeometricallyConnected) h.flip inferInstance
    have : UniversallyOpen k :=
      MorphismProperty.of_isPullback (P := @UniversallyOpen) h.flip inferInstance
    exact exists_isClopen_preimage_of_isConnected k.isOpenMap
      k.isConnected_preimage_singleton hS

/-- Extensions of algebraically closed fields are geometrically connected. -/
theorem geometricallyConnected_of_isAlgClosed {K L : Type} [Field K] [IsAlgClosed K] [Field L]
    (φ : K →+* L) : GeometricallyConnected (Spec.map (CommRingCat.ofHom φ)) := by
  algebraize [φ]
  refine ⟨geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms.mpr fun M _ _ ↦ ?_⟩
  have := tensor_domain_over_algClosed K L M
  exact (pullbackSpecIso K L M).hom.homeomorph.symm.surjective.connectedSpace
    (Scheme.Hom.homeomorph _).symm.continuous

variable {X X' P P₀ : Scheme.{0}} {b : X' ⟶ X} {r₀ : P₀ ⟶ X} {r : P ⟶ X'} {j : P ⟶ P₀}

/-- Field-valued points lift along surjections after an extension of the field. -/
theorem exists_field_lift [Surjective b] {k : Type} [Field k] (x : Spec (.of k) ⟶ X) :
    ∃ (k' : Type) (_ : Field k') (u : Spec (.of k') ⟶ Spec (.of k)) (v : Spec (.of k') ⟶ X'),
      Epi u ∧ u ≫ x = v ≫ b := by
  obtain ⟨z, -⟩ := (pullback.fst x b).surjective (IsLocalRing.closedPoint k)
  let t := (pullback x b).fromSpecResidueField z
  refine ⟨(pullback x b).residueField z, inferInstance, t ≫ pullback.fst x b,
    t ≫ pullback.snd x b, ?_, by rw [Category.assoc, Category.assoc, pullback.condition]⟩
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (t ≫ pullback.fst x b)
  rw [← hφ]
  algebraize [φ.hom]
  have : Flat (Spec.map φ) := Flat.SpecMap_iff.mpr (inferInstanceAs (Module.Flat k _))
  have : Surjective (Spec.map φ) := ⟨fun y ↦ ⟨IsLocalRing.closedPoint _, Subsingleton.elim _ _⟩⟩
  exact Flat.epi_of_flat_of_surjective _

/-- **Descent of torsors.** -/
theorem IsTorsorAction.exists_descent (hb : ControlsCovers b) [Flat b] [Surjective b]
    [IsFinite r₀] [Etale r₀] (h : IsPullback j r r₀ b) {G : Type} [Group G]
    {a : G → (P ⟶ P)} (ht : IsTorsorAction r a) :
    ∃ a₀ : G → (P₀ ⟶ P₀), IsTorsorAction r₀ a₀ := by
  choose a₀ ha₀ hj using fun g ↦ hb.exists_hom r₀ r₀ h h (a g) (ht.comp g)
  have : Flat j := MorphismProperty.of_isPullback (P := @Flat) h.flip inferInstance
  have : Surjective j := MorphismProperty.of_isPullback (P := @Surjective) h.flip inferInstance
  have : Epi j := Flat.epi_of_flat_of_surjective j
  refine ⟨a₀, ha₀, ?_, fun g g' ↦ ?_, fun k _ p₁ p₂ hp ↦ ?_, fun k _ p g hp ↦ ?_⟩
  · rw [← cancel_epi j, hj, ht.map_one, Category.id_comp, Category.comp_id]
  · rw [← cancel_epi j, hj, ht.map_mul, reassoc_of% hj g', hj, Category.assoc]
  · obtain ⟨k', _, u, v, _, huv⟩ := exists_field_lift (b := b) (p₁ ≫ r₀)
    let q₁ := h.lift (u ≫ p₁) v (by rw [Category.assoc, huv])
    let q₂ := h.lift (u ≫ p₂) v (by rw [Category.assoc, ← hp, huv])
    obtain ⟨g, hg⟩ := ht.exists_eq k' q₁ q₂ (by rw [h.lift_snd, h.lift_snd])
    refine ⟨g, ?_⟩
    have h₁ := congrArg (· ≫ j) hg
    simp only [Category.assoc, ← hj, q₁, q₂, h.lift_fst, h.lift_fst_assoc] at h₁
    rwa [cancel_epi] at h₁
  · obtain ⟨k', _, u, v, _, huv⟩ := exists_field_lift (b := b) (p ≫ r₀)
    let q := h.lift (u ≫ p) v (by rw [Category.assoc, huv])
    refine ht.eq_one k' q g (h.hom_ext ?_ ?_)
    · rw [Category.assoc, ← hj, h.lift_fst_assoc, h.lift_fst, Category.assoc, hp]
    · rw [Category.assoc, ht.comp]

end SectionConjecture.Standard.CoverSpecialization
