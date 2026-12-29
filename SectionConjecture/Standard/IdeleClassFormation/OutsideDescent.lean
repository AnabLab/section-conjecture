import SectionConjecture.Standard.IdeleClassFormation.ClassProjection
import SectionConjecture.Standard.IdeleClassFormation.FiniteUnitsOutside

/-!
# Descent of the kernel of projection

An idèle that becomes a unit away from S was already a unit away from S,
since ramification indices are nonzero. Thus membership in the kernel of
projection can be checked in any finite layer containing the idèle. The
finite-layer kernel then identifies with the fixed points in the limit.
-/

noncomputable section

namespace SectionConjecture.Standard

open NumberField IsDedekindDomain HeightOneSpectrum PartI TauCeti TauCeti.ClassFieldTheory
  TauCeti.GlobalNumberFields

variable {K : Type} [Field K] [NumberField K] (S : Finset ℕ)

local notation "Γ" => AbsoluteGaloisGroup K
local notation "Ω" => IntermediateField K (SeparableClosure K)
local notation "Nₛ" => ramKernel K (SeparableClosure K) S
local notation "J" => ClassFieldTheory.IdeleCoeff K
local notation "T" => placesAboveS K S

omit [NumberField K] in
/-- Unit valuations outside a set of primes can be checked after extension. -/
theorem ideleExtension_mem_sIdeles_iff {F E : Type} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra K F] [Algebra K E] [Algebra F E] [IsScalarTower K F E]
    {U : Set (HeightOneSpectrum (𝓞 K))} (a : IdeleGroup (𝓞 F) F) :
    ideleExtension F E a ∈ sIdeles E U ↔ a ∈ sIdeles F U := by
  refine ⟨fun ha ↦ mem_sIdeles_iff.mpr fun v hv ↦ ?_, ideleExtension_mem_sIdeles⟩
  obtain ⟨w, rfl⟩ := under_surjective (𝓞 F) (𝓞 E) v
  have he : (w.under (𝓞 F)).under (𝓞 K) = w.under (𝓞 K) :=
    HeightOneSpectrum.ext (Ideal.under_under w.asIdeal)
  have h := mem_sIdeles_iff.mp ha w (by rwa [he] at hv)
  rw [ideleFiniteCoord_ideleExtension, Units.coe_map] at h
  change Valued.v (adicCompletionExtension F E (w.under (𝓞 F)) w _) = 1 at h
  rw [valued_adicCompletionExtension] at h
  exact (pow_eq_one_iff_of_nonneg zero_le
    (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal
      (w.under (𝓞 F)).ne_bot)).mp h

variable (E : IntermediateField K (SeparableClosure K)) [NumberField E]

private theorem exists_galois_layer (hE : Nₛ ≤ E.fixingSubgroup) :
    ∃ (M : Ω) (_ : NumberField M) (_ : IsGalois K M), Nₛ ≤ M.fixingSubgroup ∧ E ≤ M := by
  have hc : IsClopen (E.fixingSubgroup : Set Γ) :=
    ⟨InfiniteGalois.fixingSubgroup_isClosed E, E.fixingSubgroup_isOpen⟩
  obtain ⟨U, hu⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one
    hc E.fixingSubgroup.one_mem
  let V : OpenNormalSubgroup Γ :=
    { toSubgroup := U.toSubgroup ⊔ Nₛ
      isOpen' := Subgroup.isOpen_mono le_sup_left U.toOpenSubgroup.isOpen }
  refine ⟨classField K V, inferInstance, inferInstance, ?_, ?_⟩
  · rw [fixingSubgroup_classField]
    exact le_sup_right
  · exact (IntermediateField.le_iff_le _ _).mpr (sup_le hu hE : V.toSubgroup ≤ E.fixingSubgroup)

/-- For a finite layer inside the extension unramified outside S, the condition
on valuations in the limit is equivalent to the one in this layer. -/
theorem mem_restrictedIdeles_of_ideleCoeffOf (hE : Nₛ ≤ E.fixingSubgroup)
    (x : FixedPoints.addSubgroup Nₛ J) (a : IdeleGroup (𝓞 E) E)
    (ha : ideleCoeffOfIntermediateField K E (.ofMul a) = x.1) :
    x ∈ restrictedIdeles (S : Set ℕ) T ↔ a ∈ sIdeles E T := by
  constructor
  · rintro ⟨F, _, _, _, b, hb, hbx⟩
    let M := E ⊔ F
    have : NumberField M := .of_module_finite K M
    have he : E ≤ M := le_sup_left
    let := (IntermediateField.inclusion he).toRingHom.toAlgebra
    have : IsScalarTower K E M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have : IsScalarTower E M (SeparableClosure K) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    obtain ⟨c, hc, hcb⟩ := exists_sIdeles_of_le (E := M) le_sup_right hb
    have heq : ideleExtension E M a = c := by
      apply Additive.ofMul.injective
      apply ideleCoeffOfIntermediateField_injective (E := M)
      rw [ideleCoeffOfIntermediateField_ideleExtension, hcb, hbx, ha]
    rw [← ideleExtension_mem_sIdeles_iff (E := M), heq]
    exact hc
  · intro h
    obtain ⟨M, _, _, hM, he⟩ := exists_galois_layer S E hE
    obtain ⟨b, hb, hba⟩ := exists_sIdeles_of_le he h
    exact ⟨M, inferInstance, inferInstance, hM, b, hb, hba.trans ha⟩

/-- Triviality of the S-projection can be checked in a finite layer. -/
theorem projectIdeleAt_eq_zero_iff (a : IdeleGroup (𝓞 E) E) :
    projectIdeleAt S E (.ofMul a) = 0 ↔ adeleProjection S E a = 1 := by
  let f := (algebraMap E (SeparableClosure K)).toRatAlgHom
  have he : projectAdeleAt S E a = 1 ↔ adeleProjection S E a = 1 := by
    change sAdeleMap S f _ = 1 ↔ _
    rw [← map_one (sAdeleMap S f), (sAdeleMap_injective S f).eq_iff]
  rw [← he]
  exact ⟨fun h ↦ congrArg Units.val (congrArg Additive.toMul h),
    fun h ↦ Additive.toMul.injective (Units.ext h)⟩

variable (K) in
/-- Read the components of a unit away from S in the full idèle module. -/
def unitsOutsideIncl : unitsOutsideLimit K S →+ J :=
  ((FixedPoints.addSubgroup Nₛ J).subtype.comp
    (restrictedIdeles (S : Set ℕ) T).subtype).comp (unitsOutsideLimit K S).subtype

variable (K) in
/-- Reading all the components is injective. -/
theorem unitsOutsideIncl_injective : Function.Injective (unitsOutsideIncl K S) :=
  fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.ext h))

variable (K) in
/-- The inclusion is equivariant for the quotient homomorphism. -/
theorem unitsOutsideIncl_smul (σ : Γ) (x : unitsOutsideLimit K S) :
    unitsOutsideIncl K S ((σ : Γ ⧸ Nₛ) • x) = σ • unitsOutsideIncl K S x := rfl

private def outsideOf (hE : Nₛ ≤ E.fixingSubgroup) (a : unitsOutsideAt S E) :
    unitsOutsideLimit K S := by
  let x : FixedPoints.addSubgroup Nₛ J :=
    ⟨ideleCoeffOfIntermediateField K E (.ofMul a.1), fun g ↦
      smul_ideleCoeffOfIntermediateField_of_mem_fixingSubgroup (hE g.2) a.1⟩
  have h := (mem_unitsOutsideAt_iff S K E _).mp a.2
  let y : restrictedIdeles (S : Set ℕ) T :=
    ⟨x, (mem_restrictedIdeles_of_ideleCoeffOf S E hE x a.1 rfl).mpr h.1⟩
  refine ⟨y, ?_⟩
  change restrictedProjection K S y = 0
  apply Subtype.ext
  change ideleProjection K S (ideleCoeffOfIntermediateField K E (.ofMul a.1)) = 0
  rw [ideleProjection_of, projectIdeleAt_eq_zero_iff]
  exact h.2

private def outsideAtIncl : Additive (unitsOutsideAt S E) →+ J :=
  (ideleCoeffOfIntermediateField K E).comp (unitsOutsideAt S E).subtype.toAdditive

private theorem outsideOf_incl (hE : Nₛ ≤ E.fixingSubgroup) (x : Additive (unitsOutsideAt S E)) :
    unitsOutsideIncl K S (outsideOf S E hE x.toMul) = outsideAtIncl S E x := rfl

/-- Pass a unit outside S from a finite layer to the limit. -/
def unitsOutsideOf (hE : Nₛ ≤ E.fixingSubgroup) :
    Additive (unitsOutsideAt S E) →+ unitsOutsideLimit K S :=
  AddMonoidHom.mk' (fun x ↦ outsideOf S E hE x.toMul) fun x y ↦ by
    apply unitsOutsideIncl_injective K S
    exact (outsideOf_incl S E hE (x + y)).trans ((map_add (outsideAtIncl S E) x y).trans
      ((congrArg₂ (· + ·) (outsideOf_incl S E hE x) (outsideOf_incl S E hE y)).symm.trans
        (map_add (unitsOutsideIncl K S) _ _).symm))

/-- Passing to the limit commutes with the inclusion in the full idèles. -/
theorem unitsOutsideIncl_of (hE : Nₛ ≤ E.fixingSubgroup) (x : Additive (unitsOutsideAt S E)) :
    unitsOutsideIncl K S (unitsOutsideOf S E hE x) =
      ideleCoeffOfIntermediateField K E (.ofMul x.toMul.1) := rfl

/-- Passing to the limit is injective. -/
theorem unitsOutsideOf_injective (hE : Nₛ ≤ E.fixingSubgroup) :
    Function.Injective (unitsOutsideOf S E hE) := by
  intro x y h
  have he := congrArg (unitsOutsideIncl K S) h
  rw [unitsOutsideIncl_of, unitsOutsideIncl_of] at he
  exact Additive.toMul.injective
    (Subtype.ext (Additive.ofMul.injective (ideleCoeffOfIntermediateField_injective he)))

/-- The finite-layer kernel is precisely the part of the limit kernel fixed
by the subgroup fixing E. -/
theorem mem_range_unitsOutsideOf_iff (hE : Nₛ ≤ E.fixingSubgroup) (x : unitsOutsideLimit K S) :
    x ∈ (unitsOutsideOf S E hE).range ↔
      ∀ g ∈ E.fixingSubgroup, (g : Γ ⧸ Nₛ) • x = x := by
  suffices x ∈ (unitsOutsideOf S E hE).range ↔
      unitsOutsideIncl K S x ∈ (ideleCoeffOfIntermediateField K E).range by
    rw [this, mem_range_ideleCoeffOfIntermediateField_iff]
    exact forall_congr' fun g ↦ forall_congr' fun _ ↦
      (unitsOutsideIncl_injective K S).eq_iff (a := (g : Γ ⧸ Nₛ) • x) (b := x)
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨.ofMul a.toMul.1, rfl⟩
  · rintro ⟨a, ha⟩
    have hr := (mem_restrictedIdeles_of_ideleCoeffOf S E hE x.1.1 a.toMul ha).mp x.1.2
    have hp : ideleProjection K S (unitsOutsideIncl K S x) = 0 :=
      congrArg Subtype.val (show restrictedProjection K S x.1 = 0 from x.2)
    change ideleCoeffOfIntermediateField K E (.ofMul a.toMul) = _ at ha
    rw [← ha, ideleProjection_of, projectIdeleAt_eq_zero_iff] at hp
    exact ⟨.ofMul ⟨a.toMul, (mem_unitsOutsideAt_iff S K E _).mpr ⟨hr, hp⟩⟩,
      unitsOutsideIncl_injective K S ha⟩

open scoped AdeleGaloisAction in
/-- An absolute automorphism lifting a relative one acts through the latter on
the finite-layer kernel. -/
theorem unitsOutsideOf_smul (hE : Nₛ ≤ E.fixingSubgroup)
    {F : Type} [Field F] [NumberField F] [Algebra F E]
    (g : Γ) (σ : Gal(E/F)) (hg : ∀ a : E, ((σ a : E) : SeparableClosure K) = g a)
    (x : Additive (unitsOutsideAt S E)) :
    unitsOutsideOf S E hE (σ • x) = (g : Γ ⧸ Nₛ) • unitsOutsideOf S E hE x := by
  apply unitsOutsideIncl_injective K S
  change ideleCoeffOfIntermediateField K E (.ofMul (σ • x.toMul.1)) =
    g • ideleCoeffOfIntermediateField K E (.ofMul x.toMul.1)
  exact (congrArg (fun a ↦ ideleCoeffOfIntermediateField K E (.ofMul a))
    (idele_smul_def σ x.toMul.1)).trans
      (smul_ideleCoeffOfIntermediateField g σ.toRingEquiv hg x.toMul.1).symm

end SectionConjecture.Standard
