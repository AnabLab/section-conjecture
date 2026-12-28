import SectionConjecture.Foundations.BaseChangeHom
import SectionConjecture.AbelianVarieties.Subvariety.Image
import SectionConjecture.Standard.EndomorphismRing
import SectionConjecture.Standard.RationalEndomorphisms
import OAI.ArithmeticGeometry.Models.SpreadingOut.GeometricFieldComponents

/-!
# Abelian subvarieties and extension of algebraically closed fields

Poincaré reducibility realizes every abelian subvariety in characteristic zero as the range of
a group endomorphism. Rigidity then descends these ranges, as needed in the passage from
Habegger and Pila, Proposition 6.1, to the field of algebraic numbers.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry SAV
open scoped MonObj CategoryTheory.Obj
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Abelian.Schemes
open OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.FieldEndomorphismDescent.FieldDescent
open OAI.ArithmeticGeometry.Models.FoundationsPullback.Constructions
open OAI.ArithmeticGeometry.Models.SpreadingOut.GeometricFieldComponents.Construction

namespace SectionConjecture.AV

variable {k L : Type} [Field k] [Field L] [Algebra k L] {G : AbVar k}

/-- An abelian subvariety is the geometric image of a group endomorphism. The retraction
up to a positive integer from Poincaré reducibility is already surjective on points. -/
theorem Subvariety.exists_monoidEnd_range [CharZero k] [IsAlgClosed k] (H : Subvariety G) :
    ∃ f : G.sch ⟶ G.sch, IsMonHom f ∧ Set.range f.left = H.carrier := by
  obtain ⟨ρ, n, hn, ⟨r, hr⟩, hretract⟩ := Standard.exists_retraction H
  have hρ : Function.Surjective ρ := by
    intro z
    obtain ⟨x, hx⟩ := PowAPI.surj H.variety k hn z
    exact ⟨H.embed x, (hretract x).trans hx⟩
  have hrSurj := Standard.IsogenyFactor.surjective_of_points hr hρ
  have : IsMonHom r := Standard.IsogenyFactor.isMonHom_of_points hr
  refine ⟨r ≫ H.varietyInclusion, inferInstance, ?_⟩
  change Set.range (H.varietyInclusion.left ∘ r.left) = H.carrier
  rw [Set.range_comp, Set.range_eq_univ.mpr hrSurj.surj, Set.image_univ]
  exact H.range_inclusion

/-- A group endomorphism of an abelian variety descends through a field extension
of an algebraically closed field, by rigidity. -/
theorem exists_endomorphism_of_baseChange [IsAlgClosed k]
    (f : (G.baseChange L).sch ⟶ (G.baseChange L).sch) (hf : IsMonHom f) :
    ∃ g : G.sch ⟶ G.sch, IsMonHom g ∧ (Over.pullback (baseMap k L)).map g = f := by
  have : Smooth G.sch.hom := Standard.AbVar.smooth G
  have : ConnectedSpace G.sch.left :=
    GeometricallyConnected.connectedSpace_of_subsingleton G.sch.hom
  let x := image (0 : G.Point k)
  let d := G.sch.hom.rdim x
  have hd : SmoothOfRelativeDimension d G.sch.hom := by
    refine Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr ⟨inferInstance, fun y => ?_⟩
    have h := (G.sch.hom.rdim_eq_dim y).trans (G.sch.hom.rdim_eq_dim x).symm
    exact_mod_cast h
  let B : AbelianScheme d (Spec (.of k)) :=
    ⟨G.sch, inferInstance, inferInstance, inferInstance, hd, inferInstance⟩
  exact @field_endomorphism_descends k L _ _ _ _ d B f hf

/-- Base change takes the image of an endomorphism to the inverse image of
its range under the projection on underlying spaces. -/
theorem range_baseChange_endomorphism (g : G.sch ⟶ G.sch) :
    Set.range ((Over.pullback (baseMap k L)).map g).left =
      (pullback.fst G.sch.hom (baseMap k L)) ⁻¹' Set.range g.left :=
  pullback_square_range_fst (pullback_over_map_isPullback (baseMap k L) g)

/-- The range of a group endomorphism is the carrier of an abelian subvariety. -/
theorem exists_subvariety_of_monoidEnd [IsAlgClosed k] (g : G.sch ⟶ G.sch) [IsMonHom g] :
    ∃ H : Subvariety G, H.carrier = Set.range g.left := by
  let p : G.Point k →+ G.Point k := AddMonoidHom.mk'
    (fun x => Additive.ofMul (Additive.toMul x ≫ g)) fun x y =>
    congrArg Additive.ofMul (MonObj.mul_comp (Additive.toMul x) (Additive.toMul y) g)
  exact image_subgroup (f := p) g (fun _ => rfl)

variable [IsAlgClosed k] [IsAlgClosed L]

/-- Every abelian subvariety lifts along the field extension. -/
theorem Subvariety.exists_preimage_baseChange [CharZero k] (H : Subvariety G) :
    ∃ H' : Subvariety (G.baseChange L),
      H'.carrier = (pullback.fst G.sch.hom (baseMap k L)) ⁻¹' H.carrier := by
  obtain ⟨f, hf, hH⟩ := H.exists_monoidEnd_range
  obtain ⟨H', hH'⟩ := exists_subvariety_of_monoidEnd (G := G.baseChange L)
    (baseChangeHom (k := L) f)
  exact ⟨H', hH'.trans ((range_baseChange_endomorphism f).trans (congrArg _ hH))⟩

/-- Abelian subvarieties over the extension are already defined over the base field. -/
theorem Subvariety.exists_of_baseChange [CharZero L] (H' : Subvariety (G.baseChange L)) :
    ∃ H : Subvariety G,
      H'.carrier = (pullback.fst G.sch.hom (baseMap k L)) ⁻¹' H.carrier := by
  obtain ⟨f, hf, hH'⟩ := H'.exists_monoidEnd_range
  obtain ⟨g, hg, rfl⟩ := exists_endomorphism_of_baseChange (G := G) (L := L) f hf
  obtain ⟨H, hH⟩ := exists_subvariety_of_monoidEnd (G := G) g
  exact ⟨H, hH'.symm.trans ((range_baseChange_endomorphism g).trans (congrArg _ hH.symm))⟩

end SectionConjecture.AV
