import SectionConjecture.Standard.CoverSpecialization.FieldExtension
import OAI.NumberTheory.Transcendence.PeriodRelations.Proper.Spread

/-!
# Noetherian models of smooth proper schemes

A smooth proper scheme over a ring `A` is defined, as a smooth proper scheme, over a finitely
generated subring of `A`.
-/

open CategoryTheory Limits AlgebraicGeometry

namespace SectionConjecture.Standard.CoverSpecialization

open OAI.NumberTheory.Transcendence.Spread OAI.NumberTheory.Transcendence

/-- A smooth proper scheme over `A` is defined over a Noetherian subring of `A`. -/
theorem exists_smooth_proper_model {A : Type} [CommRing A] {X : Scheme.{0}} (f : X ⟶ Spec (.of A))
    [IsProper f] [Smooth f] : ∃ (A₀ : Subring A) (_ : IsNoetherianRing A₀) (X₀ : Scheme.{0})
      (f₀ : X₀ ⟶ Spec (.of A₀)) (_ : IsProper f₀) (_ : Smooth f₀) (b : X ⟶ X₀),
      IsPullback b f f₀ (Spec.map (CommRingCat.ofHom A₀.subtype)) := by
  classical
  have : BasicFacts.{0} := .assembled
  have hsft : IsSFT f := { }
  have hfp' : IsFP f := { }
  let R : Finset A → Subring A := fun t ↦ Subring.closure t
  have hR : Monotone R := fun t t' h ↦ Subring.closure_mono (Finset.coe_subset.mpr h)
  let S := RingTower.union R hR
  have : S.Good := RingTower.good_union R hR fun x ↦
    ⟨{x}, Subring.subset_closure (Finset.mem_coe.mpr (Finset.mem_singleton_self x))⟩
  let Z : SFT (S.spec.obj ⊤) := { X := X, π := f, sft := hsft }
  have hfp : IsFP Z.π := hfp'
  have hs : Spreads (@IsProper.{0} ⊓ @Smooth.{0} : MorphismProperty Scheme.{0}) :=
    ⟨fun hf hl hp ↦ (hf.spread _ hl hp.1).and (hf.spread _ hl hp.2)⟩
  obtain ⟨c, Y, hY, ⟨e⟩⟩ := (sft_descends S.spec Z hfp
    (@IsProper.{0} ⊓ @Smooth.{0} : MorphismProperty Scheme.{0})
    ⟨‹IsProper f›, ‹Smooth f›⟩).exists
  refine ⟨R c, is_noetherian_subring_closure _ c.finite_toSet, Y.X, Y.π, hY.1, hY.2,
    e.hom.hom ≫ pullback.fst _ _, ?_⟩
  refine .of_iso (IsPullback.of_hasPullback Y.π (S.spec.map le_top))
    ((SFT.forget _).mapIso e).symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · exact (SFT.inv_hom_hom_assoc e _).symm
  · exact (Category.comp_id _).trans e.inv.over.symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

end SectionConjecture.Standard.CoverSpecialization
