import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import SectionConjecture.AbelianVarieties.Points
import SectionConjecture.Foundations.AbVarBaseChange
import SectionConjecture.PartI.AbelPoint
import SectionConjecture.PartI.ConstantCentre
import SectionConjecture.PartI.Defect
import SectionConjecture.PartI.LocalCoverCurve
import SectionConjecture.PartI.LocalGoodModels

/-!
# The image of the projection of a local cover to the Jacobian

For Lemma 2.5 in §2, properness makes the image closed. In positive genus the
Albanese map separates field-valued points, so the projection is universally
injective. In characteristic zero this gives lifts over the field of definition.
The genus-zero case uses the unique point of a zero-dimensional abelian variety.
-/

namespace SectionConjecture.AV

open AlgebraicGeometry

/-- A zero-dimensional abelian variety has a unique point over every extension field.
The base-changed scheme is irreducible and has dimension zero, so every point is
generic and two rational sections have the same centre. -/
theorem subsingleton_point_of_dimNat_eq_zero {k L : Type} [Field k] [Field L] [Algebra k L]
    (A : SAV.AbVar k) (hA : A.dimNat = 0) : Subsingleton (A.Point L) := by
  have hdim : A.dim = 0 := by
    have ht := A.toTC.finrank_tangentSpace_eq_dim
    have hn : Module.finrank k A.toTC.TangentSpace = 0 := by
      simpa only [SAV.AbVar.dimNat, ← ht, WithBot.unbotD_natCast, ENat.toNat_natCast] using hA
    change A.toTC.dim = 0
    rw [← ht, hn, Nat.cast_zero]
  let B := A.baseChange L
  have hB : topologicalKrullDim B.sch.left ≤ 0 := by
    change (A.baseChange L).dim ≤ 0
    rw [baseChange_dim, hdim]
  let : IsIntegral B.sch.left := B.toTC.isIntegral
  have hgen (x : B.sch.left) : IsGenericPoint x Set.univ := by
    let C : TopologicalSpace.IrreducibleCloseds B.sch.left :=
      ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩
    let U : TopologicalSpace.IrreducibleCloseds B.sch.left :=
      ⟨Set.univ, IrreducibleSpace.isIrreducible_univ _, isClosed_univ⟩
    have hC : IsMax C := Order.krullDim_nonpos_iff_forall_isMax.mp hB C
    have hUC : U ≤ C := hC (show C ≤ U from Set.subset_univ _)
    exact (Set.subset_univ _).antisymm hUC
  refine ⟨fun x y ↦ toBaseChange_injective (k := L) (L := L) A ?_⟩
  apply Additive.toMul.injective
  apply ConstantExtension.eq_of_same_centre
  exact (hgen _).eq (hgen _)

end SectionConjecture.AV

namespace SectionConjecture.LocalCover

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj

variable {k : Type} [Field k] [CharZero k] {X : SmoothProjCurve k}
  (𝒥 : X.AbelJacobiSystem) (z : X.Point k)

/-- The Abel map of the given system separates points over every extension in
positive genus. Factor a separating Abel morphism through the Albanese map. -/
theorem abelEmbedding_injective {F : Type} [Field F] [Algebra k F] (hF : IsCurveFunctionField k F)
    (ξ : SAV.spec k F ⟶ X.toOver) (hflat : Flat ξ.left) (hmono : Mono ξ.left)
    (hg : genus k F ≠ 0) (E : Type) [Field E] [Algebra k E] :
    Function.Injective (fun a : SAV.spec k E ⟶ X.baseChange k ↦ a ≫ abelEmbedding 𝒥 z) := by
  let i : SAV.spec k k ≅ 𝟙_ (Over (Spec (.of k))) :=
    Over.isoMk (Iso.refl _) (by
      change 𝟙 _ ≫ 𝟙 _ = Spec.map (CommRingCat.ofHom (algebraMap k k))
      rw [spec_algebraMap_self, Category.id_comp])
  obtain ⟨A, a, hq, ha⟩ :=
    X.exists_abel_injective hF hg ξ hflat hmono (i.hom ≫ z ≫ curveSelfIso.hom)
  let b : X.baseChange k ⟶ A.toTC.toOver := curveSelfIso.hom ≫ a
  have hb : z ≫ b = η[A.toTC.toOver] := by
    apply (cancel_epi i.hom).mp
    change (i.hom ≫ z ≫ curveSelfIso.hom) ≫ a = (1 : SAV.spec k k ⟶ A.sch) at hq
    have hi : toUnit (SAV.spec k k) = i.hom := Subsingleton.elim _ _
    simp only [Category.assoc, Hom.one_def, hi] at hq
    exact hq
  have hfac := (𝒥.isAlbanese k z).fac b hb
  intro u v huv
  change u ≫ abelEmbedding 𝒥 z = v ≫ abelEmbedding 𝒥 z at huv
  apply (cancel_mono (curveSelfIso (X := X)).hom).mp
  apply ha E
  apply Additive.ofMul.injective
  change (u ≫ curveSelfIso.hom) ≫ a = (v ≫ curveSelfIso.hom) ≫ a
  rw [Category.assoc, Category.assoc]
  change u ≫ b = v ≫ b
  rw [← hfac, ← Category.assoc, ← Category.assoc, huv]

end SectionConjecture.LocalCover

noncomputable section

open AlgebraicGeometry CategoryTheory Limits
open IsLocalRing (closedPoint)

namespace SectionConjecture.LocalCover

private theorem universallyInjective_of_injective_field_points {k : Type} [Field k]
    {U V : Over (Spec (.of k))} (i : U ⟶ V)
    (hi : ∀ (E : Type) [Field E] [Algebra k E],
      Function.Injective (fun r : SAV.spec k E ⟶ U ↦ r ≫ i)) :
    UniversallyInjective i.left := by
  apply ((tfae_universallyInjective i.left).out 1 2).mpr
  intro E _ u v huv
  change u ≫ i.left = v ≫ i.left at huv
  let a := Spec.preimage (u ≫ U.hom)
  let : Algebra k E := a.hom.toAlgebra
  have hu : u ≫ U.hom = (SAV.spec k E).hom := (Spec.map_preimage _).symm
  have hv : v ≫ U.hom = (SAV.spec k E).hom := by
    rw [← hu, ← Over.w i, ← Category.assoc, ← Category.assoc, huv]
  let u' : SAV.spec k E ⟶ U := Over.homMk u hu
  let v' : SAV.spec k E ⟶ U := Over.homMk v hv
  have he : u' ≫ i = v' ≫ i := Over.OverMorphism.ext huv
  exact congrArg (fun r : SAV.spec k E ⟶ U ↦ r.left) (hi E he)

private theorem exists_lift_of_mem_range {U V : Scheme} (f : U ⟶ V)
    [UniversallyInjective f] {L : Type} [Field L] [CharZero L]
    (q : Spec (.of L) ⟶ V) (hq : q (closedPoint L) ∈ Set.range f) :
    ∃ r : Spec (.of L) ⟶ U, r ≫ f = q := by
  obtain ⟨x, hx⟩ := hq
  let C := V.residueField (f x)
  let r := f.residueFieldMap x
  have hfac : ∃ t : C ⟶ CommRingCat.of L, Spec.map t ≫ V.fromSpecResidueField (f x) = q := by
    change f x = q (closedPoint L) at hx
    dsimp [C]
    rw [hx]
    exact ⟨_, Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField L V q⟩
  obtain ⟨t, ht⟩ := hfac
  let : Algebra C (U.residueField x) := r.hom.toAlgebra
  have : CharZero C := RingHom.charZero t.hom
  have hf : Function.Injective f ∧ ∀ x, (f.residueFieldMap x).hom.IsPurelyInseparable :=
    ((tfae_universallyInjective f).out 1 3).mp (inferInstance : UniversallyInjective f)
  have : IsPurelyInseparable C (U.residueField x) := hf.2 x
  have : IsIso r := (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨r.hom.injective, IsPurelyInseparable.surjective_algebraMap_of_isSeparable C (U.residueField x)⟩
  refine ⟨Spec.map (inv r ≫ t) ≫ U.fromSpecResidueField x, ?_⟩
  rw [Category.assoc, ← f.SpecMap_residueFieldMap_fromSpecResidueField x, ← Spec.map_comp_assoc]
  change Spec.map (r ≫ inv r ≫ t) ≫ V.fromSpecResidueField (f x) = q
  rw [IsIso.hom_inv_id_assoc, ht]

variable {k : Type} [Field k] {X : SmoothProjCurve k} (𝒥 : X.AbelJacobiSystem) (z : X.Point k)

/-- The projection of the level cover to the Jacobian has closed image. It is
obtained by base change from the proper Abel map in draft §2, `lem:bounded`. -/
theorem isClosed_range_toJac (N : ℕ) :
    IsClosed (Set.range ((toJac 𝒥 z N ≫ (jacSelfIso 𝒥).hom).left)) := by
  have hX : IsProper (X.baseChange k).hom := (X.baseChangeModel k).proper
  have hcomp : IsProper ((abelEmbedding 𝒥 z).left ≫ (jac 𝒥 k).toOver.hom) := by
    rw [Over.w]
    exact hX
  have hAbel : IsProper (abelEmbedding 𝒥 z).left :=
    IsProper.of_comp _ (jac 𝒥 k).toOver.hom
  have hJac : IsProper (toJac 𝒥 z N).left :=
    MorphismProperty.of_isPullback (isPullback_left 𝒥 z N).flip hAbel
  have hIso : IsIso (jacSelfIso 𝒥).hom.left :=
    (Over.forget (Spec (.of k))).map_isIso (jacSelfIso 𝒥).hom
  rw [Over.comp_left]
  exact ((toJac 𝒥 z N).left ≫ (jacSelfIso 𝒥).hom.left).isClosedMap.isClosed_range

/-- A point in the image of the projection of the level cover lifts over its
field of definition when the Abel map is injective on field-valued points.
Universal injectivity gives purely inseparable residue-field extensions, which
are trivial in characteristic zero. This supplies the generic point lift in
draft §2, `lem:bounded`. -/
theorem exists_jacCoord_of_mem_range [CharZero k]
    (hinj : ∀ (E : Type) [Field E] [Algebra k E],
      Function.Injective (fun r : SAV.spec k E ⟶ X.baseChange k ↦ r ≫ abelEmbedding 𝒥 z))
    {N : ℕ} {L : Type} [Field L] [Algebra k L] (y : (ofTC 𝒥.J).Point L)
    (hy : AV.image y ∈ Set.range ((toJac 𝒥 z N ≫ (jacSelfIso 𝒥).hom).left)) :
    ∃ Q : SAV.spec k L ⟶ cover 𝒥 z N,
      Additive.ofMul (Q ≫ toJac 𝒥 z N ≫ (jacSelfIso 𝒥).hom) = y := by
  let i := toJac 𝒥 z N ≫ (jacSelfIso 𝒥).hom
  have hAbel : UniversallyInjective (abelEmbedding 𝒥 z).left :=
    universallyInjective_of_injective_field_points _ hinj
  have hJac : UniversallyInjective (toJac 𝒥 z N).left :=
    MorphismProperty.of_isPullback (isPullback_left 𝒥 z N).flip hAbel
  have hIso : IsIso (jacSelfIso 𝒥).hom.left :=
    (Over.forget (Spec (.of k))).map_isIso (jacSelfIso 𝒥).hom
  have : UniversallyInjective i.left := by
    change UniversallyInjective ((toJac 𝒥 z N).left ≫ (jacSelfIso 𝒥).hom.left)
    exact MorphismProperty.comp_mem @UniversallyInjective _ _ hJac inferInstance
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have hy' : (Additive.toMul y).left (closedPoint L) ∈ Set.range i.left := by
    rw [show (closedPoint L) = (default : PrimeSpectrum L) from Subsingleton.elim _ _]
    exact hy
  obtain ⟨Q, hQ⟩ := exists_lift_of_mem_range i.left (Additive.toMul y).left hy'
  refine ⟨Over.homMk Q ?_, ?_⟩
  · rw [← Over.w i, ← Category.assoc, hQ, Over.w]
  · apply Additive.toMul.injective
    apply Over.OverMorphism.ext
    exact hQ

end SectionConjecture.LocalCover
