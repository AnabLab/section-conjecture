import SectionConjecture.Standard.IdeleClassFormation.FiniteProjection
import SectionConjecture.Standard.IdeleClassFormation.UnramifiedLayers

/-!
# The finite-layer kernel of the projection

The kernel of projection on restricted idèles consists of the integral unit
components away from S. At a layer E/F group the finite places of E over those
of F, so the product decomposition is equivariant under Gal(E/F).
-/

noncomputable section

namespace SectionConjecture.Standard

open NumberField IsDedekindDomain HeightOneSpectrum TauCeti TauCeti.GlobalNumberFields
  Semilocal
open scoped TensorProduct AdicCompletionExtension AdeleGaloisAction

attribute [local instance] fact_prime_of_mem_filter_prime completionAlgebra

variable (S : Finset ℕ) (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E]

local notation "J" => IdeleGroup (𝓞 E) E
local notation "finitePart" => IdeleGroup.toFiniteIdele (𝓞 E) E
local notation "T" => placesAboveS F S

/-- Test triviality on the places over a given rational support, or its complement,
using semilocal components for any base field. -/
theorem trivialOnPlaces_iff (P : Prop → Prop) (x : J) :
    (∀ v, P (v ∈ T) → finiteIdeleSemilocalHom E v (finitePart x) = 1) ↔
      ∀ w, P (w ∈ placesAboveS E S) → x.val.2 w = 1 := by
  rw [← primesAbove_placesAboveS F S E]
  constructor
  · intro h w hw
    rw [mem_primesAbove_iff] at hw
    change ((finitePart x).val w) = _
    rw [← semilocalEquiv_finiteIdeleSemilocalHom (v := w.under (𝓞 F)) (finitePart x)
      ⟨w, inferInstance⟩, h _ hw, Units.val_one, map_one]
    rfl
  · intro h v hv
    apply Units.ext
    apply (semilocalEquiv E v).injective
    funext w
    rw [semilocalEquiv_finiteIdeleSemilocalHom, Units.val_one, map_one]
    apply h
    rw [mem_primesAbove_iff, under_eq_of_liesOver w.2]
    exact hv

private theorem finiteProjection_eq_one_iff (x : J) :
    (∀ p : S.filter Nat.Prime, finiteAdeleProjection E p x.val.2 = 1) ↔
      ∀ w ∈ placesAboveS E S, x.val.2 w = 1 := by
  rw [← trivialOnPlaces_iff S ℚ E (fun a ↦ a), placesAboveS_rat]
  have key (p : S.filter Nat.Prime) :
      finiteAdeleProjection E p x.val.2 = 1 ↔
        finiteIdeleSemilocalHom E (padicPrime p) (finitePart x) = 1 := by
    rw [← Units.val_inj, ← (finiteProjectionEquiv E p).injective.eq_iff,
      finiteProjectionEquiv_apply, Units.val_one, map_one]
    rfl
  exact ⟨fun h _ ⟨p, hp⟩ ↦ hp ▸ (key p).mp (h p),
    fun h p ↦ (key p).mpr (h _ ⟨p, rfl⟩)⟩

/-- Projection of an idèle is 1 precisely when all its infinite components and
the finite components above S are 1. -/
theorem adeleProjection_eq_one_iff (x : J) :
    adeleProjection S E x = 1 ↔
      x.val.1 = 1 ∧ ∀ w ∈ placesAboveS E S, x.val.2 w = 1 := by
  rw [← finiteProjection_eq_one_iff, ← (infiniteProjectionEquiv E).injective.eq_iff,
    infiniteProjectionEquiv_apply, map_one]
  exact ⟨fun h ↦ ⟨congrArg Prod.snd h, fun p ↦ congrFun (congrArg Prod.fst h) p⟩,
    fun h ↦ Prod.ext (funext h.2) h.1⟩

/-- Units outside S in the finite layer E, viewed as full idèles. -/
def unitsOutsideAt : Subgroup J :=
  sIdeles E (placesAboveS ℚ S) ⊓ (Units.map (adeleProjection S E).toMonoidHom).ker

/-- Membership in the kernel at a finite layer, using any base number field. -/
theorem mem_unitsOutsideAt_iff (x : J) :
    x ∈ unitsOutsideAt S E ↔ x ∈ sIdeles E T ∧ adeleProjection S E x = 1 := by
  rw [sIdeles_placesAboveS S E F]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ congrArg Units.val
    (show Units.map (adeleProjection S E).toMonoidHom x = 1 from h), fun h ↦ Units.ext h⟩

private theorem integralAway_iff (x : J) :
    x ∈ sIdeles E T ↔
      ∀ v ∉ T, finiteIdeleSemilocalHom E v (finitePart x) ∈ semilocalIntegralUnits E v := by
  simp only [mem_sIdeles_iff, mem_semilocalIntegralUnits_iff,
    semilocalEquiv_finiteIdeleSemilocalHom, coe_ideleFiniteCoord, IdeleGroup.coe_toFiniteIdele]
  refine ⟨fun h v hv w ↦ h w.1 ?_, fun h w hw ↦ h _ hw ⟨w, inferInstance⟩⟩
  rwa [under_eq_of_liesOver w.2]

/-- Membership expressed by the semilocal components over F. -/
theorem mem_unitsOutsideAt_iff_semilocal (x : J) :
    x ∈ unitsOutsideAt S E ↔ x.val.1 = 1 ∧
      (∀ v ∈ T, finiteIdeleSemilocalHom E v (finitePart x) = 1) ∧
      ∀ v ∉ T, finiteIdeleSemilocalHom E v (finitePart x) ∈ semilocalIntegralUnits E v := by
  rw [mem_unitsOutsideAt_iff S F, adeleProjection_eq_one_iff, trivialOnPlaces_iff S F E (fun a ↦ a),
    integralAway_iff]
  exact ⟨fun h ↦ ⟨h.2.1, h.2.2, h.1⟩, fun h ↦ ⟨h.2.2, h.1, h.2.1⟩⟩

private theorem smul_mem_unitsOutsideAt (g : Gal(E/F)) (x : J) (hx : x ∈ unitsOutsideAt S E) :
    g • x ∈ unitsOutsideAt S E := by
  obtain ⟨ha, hb⟩ := (mem_unitsOutsideAt_iff S F E x).mp hx
  refine (mem_unitsOutsideAt_iff S F E _).mpr ⟨smul_mem_sIdeles g ha, ?_⟩
  rw [coe_idele_smul, adeleGaloisAction_apply, adeleProjection_equiv, hb, map_one]

/-- The action of the Galois group on the finite-layer kernel. -/
instance unitsOutsideAtMulDistribMulAction : MulDistribMulAction Gal(E/F) (unitsOutsideAt S E) :=
  letI : SMul Gal(E/F) (unitsOutsideAt S E) :=
    ⟨fun g x ↦ ⟨g • x.1, smul_mem_unitsOutsideAt S F E g _ x.2⟩⟩
  Subtype.coe_injective.mulDistribMulAction (unitsOutsideAt S E).subtype fun _ _ ↦ rfl

open CategoryTheory Limits

local notation "A" => Rep.ofMulDistribMulAction Gal(E/F) (unitsOutsideAt S E)
local notation "B" => Rep.Pointwise.pi fun v : {v : HeightOneSpectrum (𝓞 F) // v ∉ T} ↦
  semilocalIntegralUnitsRep E (Subtype.val v)

private def outsideComponent (v : {v : HeightOneSpectrum (𝓞 F) // v ∉ T}) :
    A ⟶ semilocalIntegralUnitsRep E v.1 :=
  let f : unitsOutsideAt S E →* semilocalIntegralUnits E v.1 :=
    ((finiteIdeleSemilocalHom E v.1).comp
      ((finitePart).comp (unitsOutsideAt S E).subtype)).codRestrict _
        fun x ↦ ((mem_unitsOutsideAt_iff_semilocal S F E x.1).mp x.2).2.2 v.1 v.2
  Rep.ofHom (LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    f.toAdditive.toIntLinearMap fun g x ↦ by
      apply Additive.toMul.injective
      apply Subtype.ext
      change finiteIdeleSemilocalHom E v.1 (finitePart (g • x.toMul.1)) = _
      rw [toFiniteIdele_smul, finiteIdeleSemilocalHom_map_finiteAdeleGaloisAction]
      rfl)

private def outsideComponents : A ⟶ B :=
  Rep.Pointwise.piLift (outsideComponent S F E)

private theorem outsideComponents_injective :
    Function.Injective (outsideComponents S F E).hom := by
  intro x y h
  obtain ⟨hx, hx', _⟩ := (mem_unitsOutsideAt_iff_semilocal S F E _).mp x.toMul.2
  obtain ⟨hy, hy', _⟩ := (mem_unitsOutsideAt_iff_semilocal S F E _).mp y.toMul.2
  have hf : finitePart x.toMul.1 = finitePart y.toMul.1 := by
    apply eq_of_forall_finiteIdeleSemilocalHom_eq (K := F)
    intro v
    by_cases hv : v ∈ T
    · rw [hx' v hv, hy' v hv]
    · have he : Additive.ofMul ((finiteIdeleSemilocalHom E v) (finitePart x.toMul.1)) =
          Additive.ofMul ((finiteIdeleSemilocalHom E v) (finitePart y.toMul.1)) :=
        congrArg (fun a : Additive (semilocalIntegralUnits E v) ↦ Additive.ofMul a.toMul.1)
          (congrFun h ⟨v, hv⟩)
      exact Additive.ofMul.injective he
  exact Additive.toMul.injective (Subtype.ext (Units.ext
    (Prod.ext (hx.trans hy.symm) (congrArg Units.val hf))))

private theorem outsideComponents_surjective :
    Function.Surjective (outsideComponents S F E).hom := by
  classical
  intro y
  let z (v : HeightOneSpectrum (𝓞 F)) : (v.adicCompletion F ⊗[F] E)ˣ :=
    if hv : v ∈ T then 1
    else (Additive.toMul (y ⟨v, hv⟩ : Additive (semilocalIntegralUnits E v))).1
  have hz (v) : z v ∈ semilocalIntegralUnits E v := by
    unfold z
    split
    · exact one_mem _
    · exact Subtype.property _
  let a := finiteIdeleOfSemilocalUnits z (Filter.Eventually.of_forall hz)
  let x := IdeleGroup.ofFiniteIdele (𝓞 E) E a
  have hx (v : HeightOneSpectrum (𝓞 F)) : finiteIdeleSemilocalHom E v (finitePart x) = z v := by
    rw [show finitePart x = a from IdeleGroup.toFiniteIdele_ofFiniteIdele _ _ _]
    exact finiteIdeleSemilocalHom_finiteIdeleOfSemilocalUnits _ _
  have h : x ∈ unitsOutsideAt S E := by
    rw [mem_unitsOutsideAt_iff_semilocal S F]
    refine ⟨rfl, fun v hv ↦ ?_, fun v _ ↦ ?_⟩
    · rw [hx, show z v = 1 from dite_eq_left hv]
    · rw [hx]
      exact hz v
  refine ⟨Additive.ofMul ⟨x, h⟩, funext fun v ↦ ?_⟩
  apply Additive.toMul.injective
  apply Subtype.ext
  change finiteIdeleSemilocalHom E v.1 (finitePart x) = _
  rw [hx]
  exact dite_eq_right v.2

/-- Grouping components by the prime of F gives an equivariant isomorphism of the
finite-layer kernel with the product of semilocal units at the primes outside S. -/
def unitsOutsideAtIso : A ≅ B :=
  Rep.mkIso ((outsideComponents S F E).hom.ofBijective
    ⟨outsideComponents_injective S F E, outsideComponents_surjective S F E⟩)

/-- Positive cohomology of the finite-layer kernel vanishes if the layer is fixed
by the ramification kernel. -/
theorem isZero_groupCohomology_unitsOutsideAt
    {K L : Type} [Field K] [Field L] [NumberField K] [Algebra K L] [IsAlgClosure K L]
    (M : IntermediateField K L) [NumberField M] [Algebra K F] [Algebra F M]
    [IsScalarTower K F M] [IsGalois F M] (hM : PartI.ramKernel K L S ≤ M.fixingSubgroup)
    (n : ℕ) [NeZero n] :
    IsZero (groupCohomology (Rep.ofMulDistribMulAction Gal(M/F) (unitsOutsideAt S M)) n) :=
  (isZero_groupCohomology_unitsOutside_of_ramKernel_le M S F hM n).of_iso
    ((groupCohomology.functor ℤ Gal(M/F) n).mapIso (unitsOutsideAtIso S F M))

end SectionConjecture.Standard
