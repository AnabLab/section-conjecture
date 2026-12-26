import SectionConjecture.PartI.HermiteMinkowski
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.ClassFields.PrincipalIdeal
import SectionConjecture.Ported.TauCeti.NumberField.Global.Ideles.GaloisAction
import TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup

/-!
# Principalization in the extension unramified outside S

In the proof of Milne, *Arithmetic Duality Theorems*, I.4.3, the first Hilbert class field
of a finite Galois layer of the extension unramified outside S is again such a layer.

The inertia calculation applies to any extension of the layer that is unramified at
all finite primes and Galois over the original base field. Applying the idèlic principal
ideal theorem to the Hilbert extension then gives a representative that is a unit at all
finite places. In `exists_sIdeles_ideleClassMk_of_ramKernel` we descend a fixed idèle
class through the normal core of its stabilizer before applying this construction.
-/

namespace SectionConjecture.Standard

open PartI IsDedekindDomain
open scoped NumberField

variable {K Kb : Type} [Field K] [Field Kb] [Algebra K Kb] [IsGalois K Kb]

omit [IsGalois K Kb] in
/-- Inertia away from `S` fixes a Galois extension of `F` unramified away from `S`,
provided the ramification kernel already fixes `F`. -/
theorem inertiaOutside_subset_fixingSubgroup
    (S : Set ℕ) (F : Type) [Field F] [NumberField F] [Algebra F Kb]
    (E : IntermediateField K Kb) [NumberField E]
    [Algebra F E] [IsScalarTower F E Kb] [IsGalois F E]
    (hF : ∀ σ ∈ ramKernel K Kb S, ∀ x : F, σ (algebraMap F Kb x) = algebraMap F Kb x)
    (hur : ∀ Q : HeightOneSpectrum (𝓞 E), (∀ p ∈ S, p.Prime → (p : 𝓞 E) ∉ Q.asIdeal) →
      Algebra.IsUnramifiedAt (𝓞 F) Q.asIdeal) :
    inertiaOutside K Kb S ⊆ E.fixingSubgroup := by
  rintro _ ⟨W, hW, τ, hτ, rfl⟩
  have hmem : (τ : Gal(Kb/K)) ∈ ramKernel K Kb S :=
    Subgroup.le_topologicalClosure _ <| Subgroup.subset_normalClosure ⟨W, hW, τ, hτ, rfl⟩
  let σ : Gal(Kb/F) := { (τ : Gal(Kb/K)).toRingEquiv with commutes' := hF _ hmem }
  -- Reduce integral elements of E in the residue field of W.
  let i : 𝓞 E →+* W := (algebraMap (𝓞 E) Kb).codRestrict W fun x ↦ by
    have hx : IsIntegral ℤ (algebraMap (𝓞 E) Kb x) :=
      IsIntegral.algebraMap (A := 𝓞 E) (B := Kb) (Algebra.IsIntegral.isIntegral x)
    obtain ⟨w, hw⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := W)
      (hx.tower_top (A := W))
    exact hw ▸ w.property
  let f := (IsLocalRing.residue W).comp i
  let Q := RingHom.ker f
  have : Q.IsPrime := RingHom.ker_isPrime f
  have hI : σ.restrictNormal E ∈ Q.inertia Gal(E/F) := by
    rw [Ideal.mem_inertia]
    intro x
    have hres : IsLocalRing.residue W (τ • i x) = IsLocalRing.residue W (i x) := by
      rw [IsLocalRing.ResidueField.residue_smul]
      change MulSemiringAction.toRingAut (ValuationSubring.decompositionSubgroup K W)
        (IsLocalRing.ResidueField W) τ (IsLocalRing.residue W (i x)) = _
      rw [MonoidHom.mem_ker.mp hτ]
      rfl
    have he : i (σ.restrictNormal E • x) = τ • i x := by
      apply Subtype.ext
      exact σ.restrictNormal_commutes E (x : E)
    change f (_ - _) = 0
    rw [map_sub, sub_eq_zero]
    exact (congrArg (IsLocalRing.residue W) he).trans hres
  have hbot : Q.inertia Gal(E/F) = ⊥ := by
    refine (Ideal.isUnramifiedAt_iff_inertia_eq_bot Q).1 ?_
    by_cases hQ : Q = ⊥
    · simpa only [hQ] using
        (Algebra.isUnramifiedAt_bot : Algebra.IsUnramifiedAt (𝓞 F) (⊥ : Ideal (𝓞 E)))
    apply hur ⟨Q, inferInstance, hQ⟩
    intro p hp hp' hpQ
    have hz : (p : IsLocalRing.ResidueField W) = 0 := by
      simpa only [map_natCast] using (RingHom.mem_ker.mp (show (p : 𝓞 E) ∈ RingHom.ker f from hpQ))
    exact hW ((CharP.ringChar_of_prime_eq_zero hp' hz).symm ▸ hp)
  rw [hbot, Subgroup.mem_bot] at hI
  apply (IntermediateField.mem_fixingSubgroup_iff E _).2
  intro y hy
  have h := σ.restrictNormal_commutes E (⟨y, hy⟩ : E)
  rw [hI] at h
  exact h.symm

/-- If `F` is fixed by the inertia groups outside `S`, then so is a Galois layer `E` over
`K` containing `F` and unramified over it at every finite place. -/
theorem ramKernel_le_fixingSubgroup_of_isUnramifiedAt
    (S : Set ℕ) (F : Type) [Field F] [NumberField F] [Algebra F Kb]
    (E : IntermediateField K Kb) [NumberField E] [IsGalois K E]
    [Algebra F E] [IsScalarTower F E Kb] [IsGalois F E]
    (hF : ∀ σ ∈ ramKernel K Kb S, ∀ x : F, σ (algebraMap F Kb x) = algebraMap F Kb x)
    (hur : ∀ Q : HeightOneSpectrum (𝓞 E), Algebra.IsUnramifiedAt (𝓞 F) Q.asIdeal) :
    ramKernel K Kb S ≤ E.fixingSubgroup := by
  apply Subgroup.topologicalClosure_minimal _ _ (InfiniteGalois.fixingSubgroup_isClosed E)
  apply Subgroup.normalClosure_le_normal
  exact inertiaOutside_subset_fixingSubgroup S F E hF (fun Q _ ↦ hur Q)

open NumberField IntermediateField TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields

variable [NumberField K]

/-- Extension preserves the condition that all finite components are units. -/
theorem ideleClassExtension_mem_raySubgroup_one {F E : Type} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] {c : IdeleClassGroup (𝓞 F) F}
    (hc : c ∈ raySubgroup (Modulus.one F)) :
    ideleClassExtension F E c ∈ raySubgroup (Modulus.one E) := by
  obtain ⟨x, hx, rfl⟩ := mem_raySubgroup_iff.1 hc
  refine mem_raySubgroup_iff.2 ⟨ideleExtension F E x, ?_, rfl⟩
  refine mem_ideleCongruenceSubgroup_one_iff.2 fun w ↦ ?_
  rw [ideleFiniteCoord_ideleExtension, Units.coe_map]
  change Valued.v (HeightOneSpectrum.adicCompletionExtension F E (w.under (𝓞 F)) w _) = 1
  rw [HeightOneSpectrum.valued_adicCompletionExtension,
    mem_ideleCongruenceSubgroup_one_iff.1 hx, one_pow]

/-- The idèlic principal ideal theorem holds in any realization of the Hilbert field. -/
theorem ideleClassExtension_mem_raySubgroup_of_hilbert {F E : Type} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] (e : hilbertClassField F ≃ₐ[F] E)
    (c : IdeleClassGroup (𝓞 F) F) :
    ideleClassExtension F E c ∈ raySubgroup (Modulus.one E) := by
  let H := hilbertClassField F
  let : Algebra H E := e.toAlgHom.toAlgebra
  have : IsScalarTower F H E := IsScalarTower.of_algebraMap_eq fun a ↦ (e.commutes a).symm
  rw [← ideleClassExtension_comp F H E, MonoidHom.comp_apply]
  exact ideleClassExtension_mem_raySubgroup_one
    (ideleClassExtension_hilbertClassField_mem_raySubgroup F c)

private theorem hilbertClassFieldOver_mem_raySubgroup (K F : Type) [Field K] [Field F]
    [NumberField F] [Algebra K F] [Algebra F (SeparableClosure K)]
    [IsScalarTower K F (SeparableClosure K)] [Algebra F (hilbertClassFieldOver K F)]
    [IsScalarTower F (hilbertClassFieldOver K F) (SeparableClosure K)]
    (c : IdeleClassGroup (𝓞 F) F) :
    ideleClassExtension F (hilbertClassFieldOver K F) c ∈
      raySubgroup (Modulus.one (hilbertClassFieldOver K F)) :=
  ideleClassExtension_mem_raySubgroup_of_hilbert
    (rayClassFieldOverEquivOfAlgHom K (Modulus.one F) IsSepClosed.lift) c

/-- Every idèle class of a finite Galois layer fixed by inertia outside `S` has an
S-idèle representative in a larger such layer. We can even require its finite
coordinates to be units at every prime of the larger field. -/
theorem exists_sIdeles_of_ramKernel_le (S : Set ℕ)
    (F : IntermediateField K (SeparableClosure K)) [NumberField F] [IsGalois K F]
    (hF : ramKernel K (SeparableClosure K) S ≤ F.fixingSubgroup)
    (c : IdeleClassGroup (𝓞 F) F) :
    ∃ (E : IntermediateField K (SeparableClosure K)) (_ : NumberField E) (_ : IsGalois K E)
      (_ : Algebra F E) (_ : IsScalarTower F E (SeparableClosure K)),
      ramKernel K (SeparableClosure K) S ≤ E.fixingSubgroup ∧
      ∃ x : IdeleGroup (𝓞 E) E, x ∈ sIdeles E (∅ : Set (HeightOneSpectrum (𝓞 K))) ∧
        (x : IdeleClassGroup (𝓞 E) E) = ideleClassExtension F E c := by
  let E := hilbertClassFieldOver K F
  let := algebraRayClassFieldOver K (Modulus.one F)
  have := isScalarTower_right_rayClassFieldOver K (Modulus.one F)
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · apply ramKernel_le_fixingSubgroup_of_isUnramifiedAt S F E
    · exact fun σ hσ x ↦ hF hσ x
    · exact (isAdmissibleModulus_one_iff.1
        (isAdmissibleModulus_rayClassFieldOver K (Modulus.one F))).1
  have hc := hilbertClassFieldOver_mem_raySubgroup K F c
  obtain ⟨x, hx, hxc⟩ := mem_raySubgroup_iff.1 hc
  exact ⟨x, mem_sIdeles_iff.2 fun w _ ↦ (mem_ideleCongruenceSubgroup_one_iff.1 hx) w, hxc⟩

/-- The class of an idèle of a finite subfield in the direct limit depends only
on its class over that subfield. -/
theorem ideleClassMk_eq_of_mk_eq (E : IntermediateField K (SeparableClosure K)) [NumberField E]
    {x y : IdeleGroup (𝓞 E) E}
    (h : (x : IdeleClassGroup (𝓞 E) E) = (y : IdeleClassGroup (𝓞 E) E)) :
    ideleClassMk K (ideleCoeffOfIntermediateField K E (.ofMul x)) =
      ideleClassMk K (ideleCoeffOfIntermediateField K E (.ofMul y)) := by
  let U : OpenSubgroup (AbsoluteGaloisGroup K) :=
    ⟨E.fixingSubgroup, E.fixingSubgroup_isOpen⟩
  have hU : fixedField U.toSubgroup = E := InfiniteGalois.fixedField_fixingSubgroup E
  apply (ideleClassCoeffEquivGlobalFormation K).injective
  rw [← ideleClassLevelEquiv_mk hU, ← ideleClassLevelEquiv_mk hU, h]

/-- Every class fixed by inertia outside `S` comes from a finite Galois layer
fixed by the same inertia groups. Take the normal core of the open stabilizer. -/
theorem exists_ideleClassMk_of_ramKernel (S : Set ℕ) (c : IdeleClassCoeff K)
    (hc : ∀ σ ∈ ramKernel K (SeparableClosure K) S, σ • c = c) :
    ∃ (F : IntermediateField K (SeparableClosure K)) (_ : NumberField F) (_ : IsGalois K F),
      ramKernel K (SeparableClosure K) S ≤ F.fixingSubgroup ∧
      ∃ a : IdeleGroup (𝓞 F) F,
        ideleClassMk K (ideleCoeffOfIntermediateField K F (.ofMul a)) = c := by
  let U : OpenSubgroup (AbsoluteGaloisGroup K) :=
    ⟨MulAction.stabilizer _ c, stabilizer_isOpen _ c⟩
  have : Finite (AbsoluteGaloisGroup K ⧸ U.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen _ U.isOpen
  have : U.toSubgroup.FiniteIndex := U.finiteIndex_of_finite_quotient
  let V : OpenNormalSubgroup (AbsoluteGaloisGroup K) :=
    { toSubgroup := U.toSubgroup.normalCore
      isOpen' := Subgroup.isOpen_of_isClosed_of_finiteIndex _ (U.normalCore_isClosed U.isClosed) }
  let F := classField K V
  have hF : ramKernel K (SeparableClosure K) S ≤ F.fixingSubgroup := by
    rw [fixingSubgroup_classField]
    exact Subgroup.normal_le_normalCore.mpr (show ramKernel K (SeparableClosure K) S ≤
      U.toSubgroup from fun σ h ↦ hc σ h)
  refine ⟨F, inferInstance, inferInstance, hF, ?_⟩
  have hV : ideleClassCoeffEquivGlobalFormation K c ∈
      (globalFormation K).level V.toOpenSubgroup := by
    apply (globalFormation K).mem_level.2
    intro σ hσ
    exact U.toSubgroup.normalCore_le hσ
  have hfix : fixedField V.toOpenSubgroup.toSubgroup = F := rfl
  obtain ⟨b, hb⟩ := (ideleClassLevelEquiv hfix).surjective ⟨_, hV⟩
  obtain ⟨a, rfl⟩ : ∃ a : IdeleGroup (𝓞 F) F,
      Additive.ofMul (a : IdeleClassGroup (𝓞 F) F) = b :=
    (QuotientGroup.mk_surjective b.toMul).imp fun _ ha ↦ congrArg Additive.ofMul ha
  exact ⟨a, congrArg Subtype.val hb⟩

/-- **Principalization in the extension unramified outside S** (Milne, ADT I.4.3).
Every idèle class fixed by the inertia groups outside `S` has a representative in a
finite Galois subextension fixed by those groups, integral and invertible outside
the primes above `T`. The proof works even for `T = ∅`. -/
theorem exists_sIdeles_ideleClassMk_of_ramKernel (S : Set ℕ)
    (T : Set (HeightOneSpectrum (𝓞 K))) (c : IdeleClassCoeff K)
    (hc : ∀ σ ∈ ramKernel K (SeparableClosure K) S, σ • c = c) :
    ∃ (E : IntermediateField K (SeparableClosure K)) (_ : NumberField E) (_ : IsGalois K E),
      ramKernel K (SeparableClosure K) S ≤ E.fixingSubgroup ∧
      ∃ x : IdeleGroup (𝓞 E) E, x ∈ sIdeles E T ∧
        ideleClassMk K (ideleCoeffOfIntermediateField K E (.ofMul x)) = c := by
  obtain ⟨F, _, _, hF, a, rfl⟩ := exists_ideleClassMk_of_ramKernel S c hc
  obtain ⟨E, _, _, _, _, hE, x, hx, hxa⟩ :=
    exists_sIdeles_of_ramKernel_le S F hF (a : IdeleClassGroup (𝓞 F) F)
  refine ⟨E, inferInstance, inferInstance, hE, x, sIdeles_mono (Set.empty_subset T) hx, ?_⟩
  rw [ideleClassExtension_mk] at hxa
  rw [ideleClassMk_eq_of_mk_eq E hxa, ideleCoeffOfIntermediateField_ideleExtension]

end SectionConjecture.Standard
