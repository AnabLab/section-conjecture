/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

import SectionConjecture.Ported.TauCeti.ClassFieldTheory.ClassFields.RayClassField
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Global.PrincipalIdeal
import SectionConjecture.Ported.TauCeti.NumberField.InfinitePlace.Transport
import TauCeti.FieldTheory.IntermediateField.ScalarTower
import TauCeti.NumberTheory.NumberField.AlgEquiv

/-!
# The Hilbert tower and transfer

Ported from the TauCetiProject/TauCeti repository at
`946f51ba1a8d53a65af9af53956768254531a388`, file
`TauCeti/NumberTheory/ClassFieldTheory/ClassFields/HilbertTower.lean`.
Excerpts for the ordinary Hilbert class field and the idelic principal ideal theorem.
Compute the preimage of the commutator directly using the quotient map.
Identify the fixed fields of open normal subgroups with their class fields by definition.
For finite primes, transport unramifiedness using restriction of scalars and the pinned
algebra equivalence lemma. Uses earlier ports without the module system.
-/

noncomputable section

open IntermediateField NumberField IsDedekindDomain

namespace TauCeti.ClassFieldTheory

open GlobalNumberFields

section Transfer

/-- The inverse image of the finite commutator is the open subgroup cutting out
the maximal abelian subextension. -/
private theorem subgroupGround_eq_maximalAbelianLayer
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] (V : OpenNormalSubgroup G) :
    (NormalLayer.ofOpenNormal V).subgroupGround (commutator (NormalLayer.ofOpenNormal V).Gal) =
      V.maximalAbelianLayer.toSubgroup := by
  let e := NormalLayer.galOfOpenNormalEquiv V
  let π := e.symm.toMonoidHom.comp (QuotientGroup.mk' V.toSubgroup)
  have hπ : Function.Surjective π :=
    e.symm.surjective.comp (QuotientGroup.mk'_surjective V.toSubgroup)
  have hker : π.ker = V.toSubgroup := by
    ext g
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      map_eq_one_iff _ e.symm.injective]
    exact QuotientGroup.eq_one_iff _
  have hcomm : (commutator G).map π = commutator (NormalLayer.ofOpenNormal V).Gal := by
    rw [map_commutator_eq, MonoidHom.range_eq_top.mpr hπ, commutator_def]
  have hpre : (NormalLayer.ofOpenNormal V).subgroupGround
      (commutator (NormalLayer.ofOpenNormal V).Gal) =
      (commutator (NormalLayer.ofOpenNormal V).Gal).comap π := by
    ext g
    have hg : g ∈ (NormalLayer.ofOpenNormal V).ground := by simp
    have hq : π g = QuotientGroup.mk ⟨g, hg⟩ := by
      exact e.symm_apply_apply (QuotientGroup.mk ⟨g, hg⟩)
    rw [NormalLayer.mem_subgroupGround, Subgroup.mem_comap, hq]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hg, h⟩⟩
  rw [hpre, ← hcomm, Subgroup.comap_map_eq, hker, OpenNormalSubgroup.toSubgroup_maximalAbelianLayer]
  have hopen : IsOpen ((commutator G ⊔ V.toSubgroup : Subgroup G) : Set G) :=
    Subgroup.isOpen_mono (H₁ := V.toSubgroup) le_sup_right V.toOpenSubgroup.isOpen
  exact le_antisymm (sup_le ((Subgroup.le_topologicalClosure _).trans le_sup_right) le_sup_left)
    (sup_le le_sup_right (Subgroup.topologicalClosure_minimal _ le_sup_left
      (Subgroup.isClosed_of_isOpen _ hopen)))

variable {K : Type} [Field K] [NumberField K]

/-! ### Maximal abelian subextension and transfer in unramified extensions -/

/-- The maximal abelian subextension of an everywhere-unramified finite Galois extension
containing the Hilbert class field is the Hilbert class field itself. -/
theorem classField_maximalAbelianLayer_eq_hilbertClassField
    (V : OpenNormalSubgroup (AbsoluteGaloisGroup K))
    (hH : hilbertClassField K ≤ classField K V)
    (hur : ∀ w : HeightOneSpectrum (𝓞 (classField K V)),
      Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal)
    [IsUnramifiedAtInfinitePlaces K (classField K V)] :
    classField K V.maximalAbelianLayer = hilbertClassField K := by
  let M := classField K V.maximalAbelianLayer
  have hML : M ≤ classField K V :=
    (classField_le_classField_iff K V V.maximalAbelianLayer).2 V.le_maximalAbelianLayer
  let : Algebra M (classField K V) := (IntermediateField.inclusion hML).toAlgebra
  have : IsScalarTower K M (classField K V) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsAbelianGalois K M :=
    isAbelianGalois_classField_iff.2 V.isAbelianClassFieldLayer_maximalAbelianLayer
  apply le_antisymm
  · have hMinf : IsUnramifiedAtInfinitePlaces K M :=
      IsUnramifiedAtInfinitePlaces.bot K M (classField K V)
    have hMfin (w : HeightOneSpectrum (𝓞 M)) :
        Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal := by
      obtain ⟨Q, _, _⟩ := (inferInstance : Nonempty (w.asIdeal.primesOver (𝓞 (classField K V))))
      have : Algebra.IsUnramifiedAt (𝓞 K) Q :=
        hur ⟨Q, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q⟩
      exact Algebra.IsUnramifiedAt.of_liesOver (𝓞 K) w.asIdeal Q
    simpa only [fieldRange_val] using
      (fieldRange_le_hilbertClassField_iff M.val).2 ⟨hMfin, hMinf⟩
  · rw [hilbertClassField, rayClassField_def] at hH ⊢
    exact (classField_le_classField_iff K V.maximalAbelianLayer _).2
      (OpenNormalSubgroup.maximalAbelianLayer_le
        ((classField_le_classField_iff K V _).1 hH)
        (globalClassField (rayNormSubgroup (Modulus.one K))).property)

/-- In an everywhere-unramified finite Galois extension containing the Hilbert class field,
the preimage of the finite Galois group's commutator fixes exactly the Hilbert class field.
This is the field identification required by the idelic transfer theorem. -/
theorem fixedField_commutator_eq_hilbertClassField
    (V : OpenNormalSubgroup (AbsoluteGaloisGroup K))
    (hH : hilbertClassField K ≤ classField K V)
    (hur : ∀ w : HeightOneSpectrum (𝓞 (classField K V)),
      Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal)
    [IsUnramifiedAtInfinitePlaces K (classField K V)] :
    fixedField ((NormalLayer.ofOpenNormal V).subgroupLayer
      (commutator (NormalLayer.ofOpenNormal V).Gal)).ground.toSubgroup = hilbertClassField K := by
  rw [NormalLayer.ground_subgroupLayer, subgroupGround_eq_maximalAbelianLayer]
  exact classField_maximalAbelianLayer_eq_hilbertClassField V hH hur

/-- Every idele class of `K`, extended to its Hilbert class field, is a norm from any
everywhere-unramified finite Galois extension containing that field. The relative algebra
and scalar tower are the caller's compatible choices. -/
theorem ideleClassExtension_mem_range_ideleClassNormMap_of_unramified
    (V : OpenNormalSubgroup (AbsoluteGaloisGroup K))
    [Algebra (hilbertClassField K) (classField K V)]
    [IsScalarTower (hilbertClassField K) (classField K V) (SeparableClosure K)]
    (hur : ∀ w : HeightOneSpectrum (𝓞 (classField K V)),
      Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal)
    [IsUnramifiedAtInfinitePlaces K (classField K V)]
    (c : IdeleClassGroup (𝓞 K) K) :
    ideleClassExtension K (hilbertClassField K) c ∈
      (ideleClassNormMap (hilbertClassField K) (classField K V) :
        IdeleClassGroup (𝓞 (classField K V)) (classField K V) →*
          IdeleClassGroup (𝓞 (hilbertClassField K)) (hilbertClassField K)).range :=
  ideleClassExtension_mem_range_ideleClassNormMap_commutator_ofOpenNormal V
    (fixedField_commutator_eq_hilbertClassField V
      IntermediateField.le_of_isScalarTower hur)
    (L := classField K V) rfl c

/-- Intermediate-field form of `ideleClassExtension_mem_range_ideleClassNormMap_of_unramified`:
every idele class of `K`, extended to `hilbertClassField K`, is a norm from any
everywhere-unramified finite Galois intermediate field `E` of `Kˢ / K` containing
`hilbertClassField K`. -/
theorem ideleClassExtension_mem_range_ideleClassNormMap_of_isGalois_of_unramified
    (E : IntermediateField K (SeparableClosure K)) [NumberField E]
    [IsGalois K E] [Algebra (hilbertClassField K) E]
    [IsScalarTower (hilbertClassField K) E (SeparableClosure K)]
    (hur : ∀ w : HeightOneSpectrum (𝓞 E), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal)
    [IsUnramifiedAtInfinitePlaces K E]
    (c : IdeleClassGroup (𝓞 K) K) :
    ideleClassExtension K (hilbertClassField K) c ∈
      (ideleClassNormMap (hilbertClassField K) E :
        IdeleClassGroup (𝓞 E) E →*
          IdeleClassGroup (𝓞 (hilbertClassField K)) (hilbertClassField K)).range := by
  obtain ⟨V, rfl⟩ := (exists_classField_eq_iff E).2 ⟨inferInstance, inferInstance⟩
  exact ideleClassExtension_mem_range_ideleClassNormMap_of_unramified V hur c

end Transfer

/-! ### Relative Hilbert class fields in the separable closure of the base -/

section RelativeHilbertClassFields

variable (K : Type) [Field K]
  {L : Type} [Field L] [NumberField L] [Algebra K L]
  [Algebra L (SeparableClosure K)] [IsScalarTower K L (SeparableClosure K)]

variable (L) in
/-- **The Hilbert class field of `L`, realized inside `SeparableClosure K`.** -/
abbrev hilbertClassFieldOver : IntermediateField K (SeparableClosure K) :=
  rayClassFieldOver K (Modulus.one L)

variable (L) in
/-- `hilbertClassFieldOver K L` is unramified over `L` at all infinite places. -/
instance isUnramifiedAtInfinitePlaces_hilbertClassFieldOver_tower_top
    [Algebra L (hilbertClassFieldOver K L)]
    [IsScalarTower L (hilbertClassFieldOver K L) (SeparableClosure K)] :
    IsUnramifiedAtInfinitePlaces L (hilbertClassFieldOver K L) :=
  (isAdmissibleModulus_one_iff.1 (isAdmissibleModulus_rayClassFieldOver K (Modulus.one L))).2

variable (L) in
/-- Any prime `w` of `hilbertClassFieldOver K L` lying over a prime of `𝓞 L` unramified over `𝓞 K`
is itself unramified over `𝓞 K`. -/
theorem isUnramifiedAt_hilbertClassFieldOver_of_isUnramifiedAt
    [Algebra L (hilbertClassFieldOver K L)]
    [IsScalarTower L (hilbertClassFieldOver K L) (SeparableClosure K)]
    {w : HeightOneSpectrum (𝓞 (hilbertClassFieldOver K L))}
    (hL : Algebra.IsUnramifiedAt (𝓞 K) (w.under (𝓞 L)).asIdeal) :
    Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal :=
  isUnramifiedAt_rayClassFieldOver_of_notMem_support_of_isUnramifiedAt K (Modulus.one L)
    (by simp) hL

variable (L) in
/-- If `L/K` is unramified at all infinite places, then so is `hilbertClassFieldOver K L / K`. -/
instance isUnramifiedAtInfinitePlaces_hilbertClassFieldOver [IsUnramifiedAtInfinitePlaces K L] :
    IsUnramifiedAtInfinitePlaces K (hilbertClassFieldOver K L) := by
  let _ := algebraRayClassFieldOver K (Modulus.one L)
  have := isScalarTower_left_rayClassFieldOver K (Modulus.one L)
  have := isScalarTower_right_rayClassFieldOver K (Modulus.one L)
  exact IsUnramifiedAtInfinitePlaces.trans K L (hilbertClassFieldOver K L)

/-- A compatible pair of ring isomorphisms preserves unramifiedness at all nonzero primes.
We first view the top isomorphism as an equivalence over the source base ring. -/
private theorem unramifiedAt_of_equiv_equiv
    {R S R' S' : Type*} [CommRing R] [CommRing S] [CommRing R'] [CommRing S']
    [Algebra R S] [Algebra R' S'] (f : R ≃+* R') (g : S ≃+* S')
    (h : ∀ a, g (algebraMap R S a) = algebraMap R' S' (f a))
    (hur : ∀ (p : Ideal S) [p.IsPrime], p ≠ ⊥ → Algebra.IsUnramifiedAt R p)
    (q : Ideal S') [q.IsPrime] (hq : q ≠ ⊥) : Algebra.IsUnramifiedAt R' q := by
  let : Algebra R R' := f.toRingHom.toAlgebra
  let : Algebra R S' := ((algebraMap R' S').comp f.toRingHom).toAlgebra
  have : IsScalarTower R R' S' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let ψ : S ≃ₐ[R] S' := AlgEquiv.ofRingEquiv (f := g) h
  have hp : q.comap ψ ≠ ⊥ := by
    intro heq
    apply hq
    rw [← Ideal.map_comap_of_surjective _ ψ.surjective q, heq, Ideal.map_bot]
  have : Algebra.IsUnramifiedAt R (q.comap ψ) := hur _ hp
  have heq : (q.comap ψ).comap ψ.symm = q := Ideal.comap_of_equiv ψ.symm.toRingEquiv
  have : Algebra.IsUnramifiedAt R q := ψ.symm.isUnramifiedAt_of_eq_comap heq.symm
  exact Algebra.FormallyUnramified.of_restrictScalars R R' _

variable (L) in
/-- **The Hilbert class field of a Galois subextension `L/K` is Galois over `K`.** Every conjugate
of `hilbertClassFieldOver K L` over `K` is an everywhere-unramified abelian extension of `L`, hence
lies in `hilbertClassFieldOver K L` by maximality of the Hilbert class field. -/
instance isGalois_hilbertClassFieldOver [IsGalois K L] :
    IsGalois K (hilbertClassFieldOver K L) :=
  isGalois_rayClassFieldOver_of_forall_isAdmissibleModulus K (Modulus.one L)
    fun f g hcomp ↦ isAdmissibleModulus_one_iff.mpr
      ⟨fun w ↦ unramifiedAt_of_equiv_equiv (RingOfIntegers.mapRingEquiv f.toRingEquiv)
          (RingOfIntegers.mapRingEquiv g)
          (fun a ↦ RingOfIntegers.ext (RingHom.congr_fun hcomp (a : L)).symm)
          (fun p _ hp ↦ isUnramifiedAt_hilbertClassField L ⟨p, inferInstance, hp⟩)
          w.asIdeal w.ne_bot,
        IsUnramifiedAtInfinitePlaces.of_equiv_equiv f.toRingEquiv g hcomp⟩

end RelativeHilbertClassFields

end TauCeti.ClassFieldTheory
