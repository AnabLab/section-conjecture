import Mathlib.Algebra.Algebra.Hom.Rat
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Brauer.BrBaseChange
import SectionConjecture.Standard.BrauerReciprocity.Orbits
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Norm

/-! # Base change of corestriction on Brauer groups -/

noncomputable section

namespace SectionConjecture.Standard.BrauerSupport

open TauCeti

variable {K L F : Type} [Field K] [Field L] [Algebra K L] [Field F] [Algebra K F]

/-- Embeddings of a finite extension into the target separable closure are indexed by the
cosets of the stabilizer of one embedding. This transports the coset parametrization used
for the finite-layer Galois norm to a completion. -/
noncomputable def cosetEquivEmbeddings (σ : L →ₐ[K] SeparableClosure K)
    (τ : SeparableClosure K →ₐ[K] SeparableClosure F) :
    (AbsoluteGaloisGroup K ⧸ σ.fieldRange.fixingSubgroup) ≃ (L →ₐ[K] SeparableClosure F) :=
  letI : Algebra (SeparableClosure K) (SeparableClosure F) := τ.toRingHom.toAlgebra
  haveI : IsScalarTower K (SeparableClosure K) (SeparableClosure F) :=
    IsScalarTower.of_algebraMap_eq fun x => (τ.commutes x).symm
  haveI : Algebra.IsSeparable K L := Algebra.IsSeparable.of_algHom K (SeparableClosure K) σ
  (TauCeti.FieldTheory.fixingSubgroupQuotientEquivAlgHom σ).trans
    (Algebra.IsAlgebraic.algHomEquivAlgHomOfSplits (SeparableClosure F) (SeparableClosure K)
      fun x => IsSepClosed.splits_codomain _ (Algebra.IsSeparable.isSeparable K x))

/-- The embedding indexed by a coset is the chosen embedding conjugated by any
representative, followed by the map to the target separable closure. -/
theorem cosetEquivEmbeddings_mk (σ : L →ₐ[K] SeparableClosure K)
    (τ : SeparableClosure K →ₐ[K] SeparableClosure F) (g : AbsoluteGaloisGroup K) (x : L) :
    cosetEquivEmbeddings σ τ
        (g : AbsoluteGaloisGroup K ⧸ σ.fieldRange.fixingSubgroup) x = τ (g (σ x)) := by
  rw [cosetEquivEmbeddings, Equiv.trans_apply,
    Algebra.IsAlgebraic.algHomEquivAlgHomOfSplits_apply_apply,
    TauCeti.FieldTheory.fixingSubgroupQuotientEquivAlgHom_mk]
  rfl

end SectionConjecture.Standard.BrauerSupport

namespace SectionConjecture.Standard.BrauerSupport

open TauCeti

/-- A bijection of embeddings from local factors gives an equivariant partition of the global
Galois cosets into local orbits. Choosing a representative of the identity coset in each orbit
identifies the maps used in the norm computation for Brauer reciprocity. -/
theorem exists_orbit_equiv {L F : Type} [Field L] [CharZero L] [Field F] [CharZero F]
    {I : Type} (R : I → Type) [∀ i, Field (R i)] [∀ i, Algebra L (R i)] [∀ i, Algebra F (R i)]
    (hb : Function.Bijective (fun z : Σ i : I, R i →ₐ[F] SeparableClosure F ↦
      (z.2.toRingHom.comp (algebraMap L (R z.1))).toRatAlgHom))
    (σ : L →ₐ[ℚ] SeparableClosure ℚ) (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure F)
    (ρ : ∀ i, R i →ₐ[F] SeparableClosure F) :
    ∃ (s : I → AbsoluteGaloisGroup ℚ)
      (e : (Σ i, AbsoluteGaloisGroup F ⧸ (ρ i).fieldRange.fixingSubgroup) ≃
        (AbsoluteGaloisGroup ℚ ⧸ σ.fieldRange.fixingSubgroup)),
      (∀ i (h : AbsoluteGaloisGroup F), e ⟨i, h⟩ =
        ((absoluteGaloisGroupMap τ h * s i : AbsoluteGaloisGroup ℚ) :
          AbsoluteGaloisGroup ℚ ⧸ σ.fieldRange.fixingSubgroup)) ∧
      ∀ i (x : L), τ (s i (σ x)) = ρ i (algebraMap L (R i) x) := by
  let localEquiv := Equiv.sigmaCongrRight fun i =>
    cosetEquivEmbeddings (F := F) (ρ i) (AlgHom.id F (SeparableClosure F))
  let globalEquiv := cosetEquivEmbeddings (F := F) σ τ
  let baseEquiv := Equiv.ofBijective _ hb
  let e := localEquiv.trans (baseEquiv.trans globalEquiv.symm)
  let s (i : I) := (e ⟨i, (1 : AbsoluteGaloisGroup F)⟩).out
  have heval (i : I) (h : AbsoluteGaloisGroup F) (x : L) :
      globalEquiv (e ⟨i, h⟩) x = h (ρ i (algebraMap L (R i) x)) := by
    have hcancel := globalEquiv.apply_symm_apply (baseEquiv (localEquiv ⟨i, h⟩))
    refine (congrArg (fun f : L →ₐ[ℚ] SeparableClosure F => f x) hcancel).trans ?_
    change cosetEquivEmbeddings (F := F) (ρ i) (AlgHom.id F (SeparableClosure F))
        (h : AbsoluteGaloisGroup F ⧸ (ρ i).fieldRange.fixingSubgroup) (algebraMap L (R i) x) = _
    exact cosetEquivEmbeddings_mk (F := F) (ρ i) (AlgHom.id F (SeparableClosure F))
      h (algebraMap L (R i) x)
  have hrep (i : I) (x : L) : τ (s i (σ x)) = ρ i (algebraMap L (R i) x) := by
    have hrs : (s i : AbsoluteGaloisGroup ℚ ⧸ σ.fieldRange.fixingSubgroup) =
        e ⟨i, (1 : AbsoluteGaloisGroup F)⟩ := QuotientGroup.out_eq' _
    exact (cosetEquivEmbeddings_mk (F := F) σ τ (s i) x).symm.trans
      ((congrArg (fun q => globalEquiv q x) hrs).trans (heval i 1 x))
  refine ⟨s, e, ?_, hrep⟩
  intro i h
  apply globalEquiv.injective
  apply AlgHom.ext
  intro x
  calc
    _ = h (ρ i (algebraMap L (R i) x)) := heval i h x
    _ = h (τ (s i (σ x))) := congrArg (fun z : SeparableClosure F => h z) (hrep i x).symm
    _ = τ (absoluteGaloisGroupMap τ h (s i (σ x))) :=
      (absoluteGaloisGroupMap_commutes τ h (s i (σ x))).symm
    _ = _ := (cosetEquivEmbeddings_mk (F := F) σ τ (absoluteGaloisGroupMap τ h * s i) x).symm

end SectionConjecture.Standard.BrauerSupport

open TauCeti TauCeti.ClassFieldTheory

namespace SectionConjecture.Standard.BrauerSupport

variable {K L F R : Type} [Field K] [Field L] [Field F] [Field R]
  [Algebra K L] [Algebra K F] [Algebra F R] [Algebra L R]

/-- Lift a square of field embeddings to the separable closures. The comparison on Galois
groups conjugates by the chosen coset representative, and the same lift computes the
comparison of the multiplicative coefficients. -/
theorem exists_compatible_lift (σ : L →ₐ[K] SeparableClosure K)
    (τ : SeparableClosure K →ₐ[K] SeparableClosure F) (ρ : R →ₐ[F] SeparableClosure F)
    (s : AbsoluteGaloisGroup K) (hs : ∀ x : L, τ (s (σ x)) = ρ (algebraMap L R x)) :
    ∃ η : SeparableClosure L →ₐ[L] SeparableClosure R,
      (∀ (v : ρ.fieldRange.fixingSubgroup) (u : σ.fieldRange.fixingSubgroup),
        (u : AbsoluteGaloisGroup K) = s⁻¹ * absoluteGaloisGroupMap τ v * s →
        (absoluteGaloisGroupEquivFixingSubgroup K L σ).symm u =
          absoluteGaloisGroupMap η ((absoluteGaloisGroupEquivFixingSubgroup F R ρ).symm v)) ∧
      ∀ x : UnitsCoeff L, unitsCoeffBaseChange τ (s • unitsCoeffMapSymm K L σ x) =
        unitsCoeffMapSymm F R ρ (unitsCoeffBaseChange η x) := by
  let a := separableClosureRingEquiv K L σ
  let b := separableClosureRingEquiv F R ρ
  let η : SeparableClosure L →ₐ[L] SeparableClosure R :=
    { toRingHom := b.symm.toRingHom.comp
        (τ.toRingHom.comp (s.toRingHom.comp a.toRingHom))
      commutes' x := by
        change b.symm (τ (s (a (algebraMap L _ x)))) = _
        rw [show a (algebraMap L _ x) = σ x from separableClosureRingEquiv_algebraMap K L σ x,
          hs, separableClosureRingEquiv_symm_apply_eq_algebraMap,
          IsScalarTower.algebraMap_apply L R (SeparableClosure R)] }
  have hη (x : SeparableClosure L) : b (η x) = τ (s (a x)) := b.apply_symm_apply _
  refine ⟨η, ?_, ?_⟩
  · intro v u hu
    apply AlgEquiv.ext
    intro x
    apply (show Function.Injective (fun y ↦ b (η y)) from b.injective.comp η.injective)
    dsimp only
    rw [hη, absoluteGaloisGroupEquivFixingSubgroup_symm_apply, absoluteGaloisGroupMap_commutes,
      absoluteGaloisGroupEquivFixingSubgroup_symm_apply]
    change τ (s (a (a.symm ((u : AbsoluteGaloisGroup K) (a x))))) =
      b (b.symm ((v : AbsoluteGaloisGroup F) (b (η x))))
    rw [a.apply_symm_apply, b.apply_symm_apply, hη, hu, AlgEquiv.mul_apply,
      AlgEquiv.mul_apply, show (s⁻¹ : AbsoluteGaloisGroup K) = s.symm from rfl,
      AlgEquiv.apply_symm_apply, absoluteGaloisGroupMap_commutes]
  · intro x
    exact Additive.toMul.injective (Units.ext (hη x.toMul).symm)

end SectionConjecture.Standard.BrauerSupport

open TauCeti TauCeti.ClassFieldTheory TauCeti.ContCohomology

namespace SectionConjecture.Standard.BrauerSupport

variable {F : Type} [Field F]

private theorem brBaseChange_self (x : Br F) : brBaseChange F F x = x := by
  let τ := AlgHom.id F (SeparableClosure F)
  have he (σ : AbsoluteGaloisGroup F) : absoluteGaloisGroupMap τ σ = σ :=
    AlgEquiv.ext fun a ↦ absoluteGaloisGroupMap_commutes τ σ a
  rw [brBaseChange_apply F F τ, ← (unitsRepH2Equiv F).apply_symm_apply x]
  simp only [AddEquiv.symm_apply_apply]
  congr 1
  generalize (unitsRepH2Equiv F).symm x = y
  induction y using QuotientAddGroup.induction_on with
  | _ z =>
    rw [explicitMap2_mk]
    refine congrArg (fun w : Z2 (AbsoluteGaloisGroup F) (UnitsCoeff F) ↦
      (w : H2 (AbsoluteGaloisGroup F) (UnitsCoeff F))) (Subtype.ext (funext fun ⟨g, h⟩ ↦ ?_))
    rw [cocyclesMap2_apply, he, he]
    rfl

/-- Corestriction along the identity field extension is the identity. -/
theorem brCor_self (σ : F →ₐ[F] SeparableClosure F) (x : Br F) : brCor F F σ x = x := by
  have h : brRes F F σ x = x := by rw [← brBaseChange_eq_brRes, brBaseChange_self]
  simpa only [h, Module.finrank_self, one_smul] using brCor_brRes F F σ x

end SectionConjecture.Standard.BrauerSupport

open TauCeti TauCeti.ClassFieldTheory TauCeti.ContCohomology

namespace SectionConjecture.Standard.BrauerSupport

set_option maxHeartbeats 400000 in
/-- Scalar extension commutes with the corestriction of a Brauer class. The factors
are specified by their partition of the embeddings into the separable closure of the
new ground field. This is the Mackey formula for the summands in Milne, CFT VIII.4. -/
theorem brBaseChange_brCor {L F : Type} [Field L] [CharZero L] [FiniteDimensional ℚ L]
    [Field F] [CharZero F] {I : Type} [Fintype I] (R : I → Type) [∀ i, Field (R i)]
    [∀ i, Algebra L (R i)] [∀ i, Algebra F (R i)] [∀ i, FiniteDimensional F (R i)]
    (hb : Function.Bijective (fun z : Σ i : I, R i →ₐ[F] SeparableClosure F ↦
      (z.2.toRingHom.comp (algebraMap L (R z.1))).toRatAlgHom))
    (σ : L →ₐ[ℚ] SeparableClosure ℚ) (ρ : ∀ i, R i →ₐ[F] SeparableClosure F)
    (x : Br L) : brBaseChange ℚ F (brCor ℚ L σ x) =
      ∑ i, brCor F (R i) (ρ i) (brBaseChange L (R i) x) := by
  let τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure F := IsSepClosed.lift
  obtain ⟨s,e,he,hs⟩ := exists_orbit_equiv R hb σ τ ρ
  choose η ha hd using fun i ↦ exists_compatible_lift σ τ (ρ i) (s i) (hs i)
  let a : σ.fieldRange.fixingSubgroup →ₜ* AbsoluteGaloisGroup L :=
    (absoluteGaloisGroupEquivFixingSubgroup ℚ L σ).symm
  let b := unitsCoeffMapSymm ℚ L σ
  let c (i : I) : (ρ i).fieldRange.fixingSubgroup →ₜ* AbsoluteGaloisGroup (R i) :=
    (absoluteGaloisGroupEquivFixingSubgroup F (R i) (ρ i)).symm
  let d (i : I) := unitsCoeffMapSymm F (R i) (ρ i)
  have heq (i : I) (v : (ρ i).fieldRange.fixingSubgroup) (y : UnitsCoeff L) :
      (d i).comp (unitsCoeffBaseChange (η i))
        ((absoluteGaloisGroupMap (η i)).comp (c i) v • y) =
      v • (d i).comp (unitsCoeffBaseChange (η i)) y := by
    exact (congrArg (d i) (unitsCoeffBaseChange_smul (η i) (c i v) y)).trans
      (unitsCoeffMapSymm_smul F (R i) (ρ i) v _)
  have h := map_cor_orbits (absoluteGaloisGroupMap τ) s e he
      (isOpen_fixingSubgroup_fieldRange ℚ L σ)
      (fun i ↦ isOpen_fixingSubgroup_fieldRange F (R i) (ρ i))
      (unitsCoeffBaseChange τ) (unitsCoeffBaseChange_smul τ) a b (unitsCoeffMapSymm_smul ℚ L σ)
      (fun i ↦ (absoluteGaloisGroupMap (η i)).comp (c i))
      (fun i ↦ (d i).comp (unitsCoeffBaseChange (η i))) heq ha hd ((unitsRepH2Equiv L).symm x)
  rw [brBaseChange_apply ℚ F τ, brCor_apply, AddEquiv.symm_apply_apply]
  refine (congrArg (unitsRepH2Equiv F) h).trans ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [brCor_apply, brBaseChange_apply L (R i) (η i), AddEquiv.symm_apply_apply,
    explicitMap2_comp (AbsoluteGaloisGroup L) (UnitsCoeff L)
      (AbsoluteGaloisGroup (R i)) (UnitsCoeff (R i))
      (absoluteGaloisGroupMap (η i)) (unitsCoeffBaseChange (η i))
      continuous_of_discreteTopology (unitsCoeffBaseChange_smul (η i))
      (ρ i).fieldRange.fixingSubgroup (UnitsCoeff F) (c i) (d i)
      continuous_of_discreteTopology (unitsCoeffMapSymm_smul F (R i) (ρ i)),
    AddMonoidHom.comp_apply]

end SectionConjecture.Standard.BrauerSupport
