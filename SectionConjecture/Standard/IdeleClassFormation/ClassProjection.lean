import SectionConjecture.Standard.IdeleClassFormation.ProjectionSurjective

/-!
# The comparison exact sequence on idèle classes

Over the maximal extension unramified outside S we have the full idèle classes
fixed by the ramification kernel and the S-idèle classes of the project. Projecting
a restricted representative gives a surjection from the first to the second.
Since the unit terms are isomorphic, the kernel is just the kernel of the
projection on restricted idèles, the unit components away from S.
-/

noncomputable section

namespace SectionConjecture.Standard

open CategoryTheory CategoryTheory.Limits NumberField PartI TauCeti TauCeti.ClassFieldTheory

section Comparison

variable {C : Type*} [Category* C] [Abelian C]
  {X Y : ShortComplex C} {A : C} (hX : X.ShortExact) (hY : Y.ShortExact)
  (e : Y.X₁ ≅ X.X₁) (p : X.X₂ ⟶ Y.X₂) (w : e.hom ≫ X.f ≫ p = Y.f)

include w in
private theorem comparison_zero : X.f ≫ p ≫ Y.g = 0 := by
  rw [← cancel_epi e.hom, ← Category.assoc X.f, ← Category.assoc, w, Y.zero, comp_zero]

include hX hY w in
private theorem comparison_exact (i : A ⟶ X.X₂) (hi : i ≫ p = 0)
    (h : (ShortComplex.mk i p hi).ShortExact) (q : X.X₃ ⟶ Y.X₃) (hq : X.g ≫ q = p ≫ Y.g)
    (hz : (i ≫ X.g) ≫ q = 0) :
    (ShortComplex.mk (i ≫ X.g) q hz).ShortExact := by
  have : Mono X.f := hX.mono_f
  have : Mono Y.f := hY.mono_f
  have : Epi X.g := hX.epi_g
  have : Epi Y.g := hY.epi_g
  have : Mono i := h.mono_f
  have : Epi p := h.epi_g
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · rw [ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero]
    let t := cokernel.π (i ≫ X.g)
    change kernel.ι q ≫ t = 0
    obtain ⟨a, ha⟩ := h.exact.desc' (X.g ≫ t)
      (by exact (Category.assoc i X.g t).symm.trans (cokernel.condition _))
    change p ≫ a = X.g ≫ t at ha
    obtain ⟨b, hb⟩ := hY.exact.desc' a (by
      rw [← w, Category.assoc, Category.assoc, ha, ← Category.assoc X.f,
        X.zero, zero_comp, comp_zero])
    have ht : q ≫ b = t := by
      rw [← cancel_epi X.g, ← Category.assoc, hq, Category.assoc, hb, ha]
    rw [← ht, ← Category.assoc, kernel.condition, zero_comp]
  · change Mono (i ≫ X.g)
    apply Preadditive.mono_of_cancel_zero
    intro B u hu
    obtain ⟨a, ha⟩ := hX.exact.lift' (u ≫ i) (by rwa [Category.assoc])
    have hz' : (a ≫ e.inv) ≫ Y.f = 0 := by
      rw [← w, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc, ha, Category.assoc,
        hi, comp_zero]
    have ha' : a = 0 := by
      rw [← cancel_mono e.inv, ← cancel_mono Y.f, hz', zero_comp, zero_comp]
    rw [← cancel_mono i, ← ha, ha', zero_comp, zero_comp]
  · change Epi q
    have : Epi (X.g ≫ q) := hq.symm ▸ (inferInstance : Epi (p ≫ Y.g))
    exact epi_of_epi X.g q

end Comparison

variable (K : Type) [Field K] [NumberField K] (S : Finset ℕ)
local notation "G" => GalS K (SeparableClosure K) S
local notation "Nₛ" => ramKernel K (SeparableClosure K) S
local notation "Jₛ" => IdeleCoeff (SeparableClosure K) S
local notation "T" => placesAboveS K S
local notation "J" => restrictedIdeles (S : Set ℕ) T

/-- The unit coordinates away from S in the extension unramified outside S. -/
def unitsOutsideLimit : AddSubgroup J := (restrictedProjection K S).toAddMonoidHom.ker

private theorem unitsOutsideLimit_stable (g : G) (x : J) (hx : x ∈ unitsOutsideLimit K S) :
    g • x ∈ unitsOutsideLimit K S := by
  change restrictedProjection K S x = 0 at hx
  change restrictedProjection K S (g • x) = 0
  rw [map_smul, hx, smul_zero]

/-- The Galois action on the unit coordinates outside S. -/
instance distribMulActionUnitsOutside : DistribMulAction G (unitsOutsideLimit K S) :=
  (unitsOutsideLimit K S).restrictDistribMulAction (unitsOutsideLimit_stable K S)

/-- This is a discrete continuous Galois module. -/
instance continuousSMulUnitsOutside : ContinuousSMul G (unitsOutsideLimit K S) :=
  (unitsOutsideLimit K S).restrictDistribMulAction_continuousSMul (unitsOutsideLimit_stable K S)

/-- Projecting the restricted idèles onto the S-idèles has kernel the units
outside S. -/
def projectionShortExact :
    ContCohomology.DiscreteShortExact G (unitsOutsideLimit K S) J
      (FixedPoints.addSubgroup Nₛ Jₛ) where
  incl := (unitsOutsideLimit K S).subtype
  proj := (restrictedProjection K S).toAddMonoidHom
  incl_equivariant _ _ := rfl
  proj_equivariant := map_smul (restrictedProjection K S)
  incl_injective := (unitsOutsideLimit K S).subtype_injective
  proj_surjective := restrictedProjection_surjective K S
  exact x := ⟨fun h ↦ ⟨⟨x, h⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.2⟩

/-- Restricted idèles modulo restricted principal idèles give the full idèle classes
fixed by the inertia groups outside S. -/
def restrictedSequence : ShortComplex (DiscreteMod G) :=
  have := continuousSMul_quotient_fixedPoints_addSubgroup Nₛ (IdeleClassCoeff K)
  DiscreteMod.shortComplexOf (restrictedIdeleShortExact (S : Set ℕ) T)

/-- The restricted idèle sequence is short exact. -/
theorem restrictedSequence_exact : (restrictedSequence K S).ShortExact :=
  have := continuousSMul_quotient_fixedPoints_addSubgroup Nₛ (IdeleClassCoeff K)
  DiscreteMod.shortExact_shortComplexOf (restrictedIdeleShortExact (S : Set ℕ) T)

/-- The sequence of the projection on idèles as discrete Galois modules. -/
def projectionSequence : ShortComplex (DiscreteMod G) :=
  have := continuousSMul_quotient_fixedPoints_addSubgroup Nₛ Jₛ
  DiscreteMod.shortComplexOf (projectionShortExact K S)

/-- The projection sequence is short exact. -/
theorem projectionSequence_exact : (projectionSequence K S).ShortExact :=
  have := continuousSMul_quotient_fixedPoints_addSubgroup Nₛ Jₛ
  DiscreteMod.shortExact_shortComplexOf (projectionShortExact K S)

/-- The units comparison and the projection on idèles commute with the diagonals. -/
theorem projectionSequence_comm :
    (unitsSComparison K S).hom ≫ (restrictedSequence K S).f ≫ (projectionSequence K S).g =
      (ideleShortComplexS K (SeparableClosure K) S).f := by
  apply (DiscreteMod.smooth G).ι.map_injective
  ext u
  exact restrictedProjection_principalIdele K S u

local notation "fullSeq" => restrictedSequence K S
local notation "localSeq" => ideleShortComplexS K (SeparableClosure K) S
local notation "projSeq" => projectionSequence K S

/-- Projection on the full idèle classes fixed by inertia outside S, computed
using a restricted representative. -/
def classProjection : (fullSeq).X₃ ⟶ ideleClassesS K (SeparableClosure K) S :=
  have : Epi (fullSeq).g := (restrictedSequence_exact K S).epi_g
  (restrictedSequence_exact K S).exact.desc ((projSeq).g ≫ (localSeq).g)
    (comparison_zero (X := fullSeq) (Y := localSeq)
      (unitsSComparison K S) (projSeq).g (projectionSequence_comm K S))

/-- The class of a restricted idèle goes to the class of its S-projection. -/
theorem classProjection_mk : (fullSeq).g ≫ classProjection K S = (projSeq).g ≫ (localSeq).g := by
  have : Epi (fullSeq).g := (restrictedSequence_exact K S).epi_g
  unfold classProjection
  exact ShortComplex.Exact.g_desc _ _ _

/-- The unit components outside S embed into the full idèle classes. -/
def classProjectionSequence : ShortComplex (DiscreteMod G) :=
  ShortComplex.mk ((projSeq).f ≫ (fullSeq).g) (classProjection K S) (by
    refine (Category.assoc (projSeq).f (fullSeq).g (classProjection K S)).trans ?_
    refine (congrArg ((projSeq).f ≫ ·) (classProjection_mk K S)).trans ?_
    exact (Category.assoc (projSeq).f (projSeq).g (localSeq).g).symm.trans
      ((congrArg (· ≫ (localSeq).g) (projSeq).zero).trans zero_comp))

/-- The comparison on classes is surjective with kernel the same units outside S
as for the projection on idèles. -/
theorem classProjectionSequence_exact : (classProjectionSequence K S).ShortExact :=
  comparison_exact (restrictedSequence_exact K S)
    (shortExact_ideleClassesS K (SeparableClosure K) S) (unitsSComparison K S) (projSeq).g
    (projectionSequence_comm K S) (projSeq).f (projSeq).zero (projectionSequence_exact K S)
    (classProjection K S) (classProjection_mk K S) (classProjectionSequence K S).zero

end SectionConjecture.Standard
