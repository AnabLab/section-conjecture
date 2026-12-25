import Mathlib.AlgebraicGeometry.Geometrically.Reduced
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-!
# Descent of geometric reducedness along field extensions

If a scheme over a field becomes geometrically reduced after a field extension, it is geometrically
reduced (`geometricallyReduced_of_isPullback`); see [Stacks, Tag 0384].
-/

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace SectionConjecture.Standard.ConnectedFibres

/-- A scheme with a flat surjection from a reduced scheme is reduced. -/
theorem isReduced_of_flat_surjective {X Y : Scheme.{u}} (g : Y ⟶ X) [Flat g] [Surjective g]
    [IsReduced Y] : IsReduced X := by
  have (x : X) : _root_.IsReduced (X.presheaf.stalk x) := by
    obtain ⟨y, rfl⟩ := g.surjective x
    have h1 : (g.stalkMap y).hom.Flat := Flat.stalkMap g y
    let : Algebra (X.presheaf.stalk (g y)) (Y.presheaf.stalk y) := (g.stalkMap y).hom.toAlgebra
    have h2 : Module.Flat (X.presheaf.stalk (g y)) (Y.presheaf.stalk y) := h1
    have h3 : IsLocalHom (algebraMap (X.presheaf.stalk (g y)) (Y.presheaf.stalk y)) :=
      inferInstanceAs (IsLocalHom (g.stalkMap y).hom)
    have h4 : Module.FaithfullyFlat (X.presheaf.stalk (g y)) (Y.presheaf.stalk y) :=
      Module.FaithfullyFlat.of_flat_of_isLocalHom
    exact isReduced_of_injective (algebraMap (X.presheaf.stalk (g y)) (Y.presheaf.stalk y))
      (FaithfulSMul.algebraMap_injective _ _)
  exact isReduced_of_isReduced_stalk X

/-- Two field extensions have a common extension. -/
theorem exists_common_field {K L E : Type u} [Field K] [Field L] [Field E] (i : K →+* L)
    (j : K →+* E) : ∃ (F : Type u) (_ : Field F) (a : L →+* F) (b : E →+* F),
      a.comp i = b.comp j := by
  let := i.toAlgebra
  let := j.toAlgebra
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (TensorProduct K L E)
  let := Ideal.Quotient.field M
  refine ⟨_ ⧸ M, inferInstance,
    (Ideal.Quotient.mk M).comp Algebra.TensorProduct.includeLeftRingHom,
    (Ideal.Quotient.mk M).comp Algebra.TensorProduct.includeRight.toRingHom, ?_⟩
  ext x
  exact congrArg (Ideal.Quotient.mk M) ((Algebra.TensorProduct.includeLeft (R := K) (S := K)
    (A := L) (B := E)).commutes x |>.trans
      ((Algebra.TensorProduct.includeRight (R := K) (A := L) (B := E)).commutes x).symm)

theorem flat_spec_field {K L : Type u} [Field K] [Field L] (i : K →+* L) :
    Flat (Spec.map (CommRingCat.ofHom i)) := by
  rw [Flat.SpecMap_iff]
  let := i.toAlgebra
  exact (inferInstance : Module.Flat K L)

theorem geometricallyReduced_of_isPullback {K L : Type u} [Field K] [Field L] (i : K →+* L)
    {X Y : Scheme.{u}} {f : X ⟶ Spec (.of K)} {g : Y ⟶ Spec (.of L)} {a : Y ⟶ X}
    (h : IsPullback a g f (Spec.map (CommRingCat.ofHom i))) [GeometricallyReduced g] :
    GeometricallyReduced f := by
  constructor
  intro E _ y Z fst snd hZ
  obtain ⟨φ, rfl⟩ := Spec.map_surjective y
  obtain ⟨F, _, u, v, huv⟩ := exists_common_field i φ.hom
  let u' := Spec.map (CommRingCat.ofHom u)
  let v' := Spec.map (CommRingCat.ofHom v)
  have hw : u' ≫ Spec.map (CommRingCat.ofHom i) = v' ≫ Spec.map φ := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (fun q => Spec.map (CommRingCat.ofHom q)) huv
  have h1 := IsPullback.of_hasPullback g u'
  have hW : IsReduced (pullback g u') := GeometricallyReduced.geometrically_isReduced _ _ _ h1
  have h2 := h1.paste_horiz h
  rw [hw] at h2
  have h3 := IsPullback.of_right' h2 hZ
  have : Flat v' := flat_spec_field v
  have : Surjective v' :=
    ⟨fun x => ⟨Nonempty.some inferInstance, Subsingleton.elim _ _⟩⟩
  let l := hZ.lift (pullback.fst g u' ≫ a) (pullback.snd g u' ≫ v')
    (h2.w.trans (Category.assoc _ _ _).symm)
  have : Flat l := MorphismProperty.of_isPullback h3.flip ‹Flat v'›
  have : Surjective l := MorphismProperty.of_isPullback h3.flip ‹Surjective v'›
  exact isReduced_of_flat_surjective l

end SectionConjecture.Standard.ConnectedFibres
