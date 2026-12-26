/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Brauer.OpenSubgroup
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Global.LayerInvariant

/-!
# Local Brauer invariants of open subgroups

Ported from the TauCetiProject/TauCeti repository at
`e4721ea70b3301070d39323ed3a4791b423c9e3b`, file
`TauCeti/NumberTheory/ClassFieldTheory/Brauer/OpenSubgroup.lean`.
The earlier port already supplies bijectivity. This excerpt adds the invariant map and its
compatibilities. The relative index formula is in the earlier Global.LayerInvariant port.
This excerpt omits the module system.
-/

noncomputable section

namespace TauCeti.ClassFieldTheory

open ContCohomology

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- **The local invariant of an open subgroup** `U` of `G_K`: the invariant
`H²(U, (Kˢ)ˣ) ≃+ ℚ/ℤ` obtained by corestriction to `Br K = H²(G_K, (Kˢ)ˣ)`, which is bijective
(`explicitCor2_unitsCoeff_bijective`), followed by the local invariant `invMap K`. On a class
transported from the Brauer group of a finite extension `L/K` it is the local invariant of `L`
(`subgroupInvMap_explicitMap2`). -/
def subgroupInvMap (U : Subgroup (AbsoluteGaloisGroup K)) [U.FiniteIndex]
    (hU : IsOpen (U : Set (AbsoluteGaloisGroup K))) :
    H2 U (UnitsCoeff K) ≃+ AddCircle (1 : ℚ) :=
  ((AddEquiv.ofBijective _ (explicitCor2_unitsCoeff_bijective K U hU)).trans
    (unitsRepH2Equiv K)).trans (invMap K)

/-- The invariant of an open subgroup is the local invariant of the corestriction to `G_K`. -/
theorem subgroupInvMap_apply (U : Subgroup (AbsoluteGaloisGroup K)) [U.FiniteIndex]
    (hU : IsOpen (U : Set (AbsoluteGaloisGroup K))) (x : H2 U (UnitsCoeff K)) :
    subgroupInvMap K U hU x =
      invMap K (unitsRepH2Equiv K (explicitCor2 (AbsoluteGaloisGroup K) (UnitsCoeff K) U hU x)) :=
  (rfl)

/-- **The normalization of the invariant of an open subgroup**: for a finite extension `L/K`
embedded in `Kˢ` by `σ`, a Brauer class of `L`, transported to `H²` of the subgroup
`Gal(Kˢ/σ(L))` of `G_K` along `G_L ≃ Gal(Kˢ/σ(L))` and the identification of separable closures,
has the local invariant of `L` as invariant. -/
@[simp]
theorem subgroupInvMap_explicitMap2 (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
    (σ : L →ₐ[K] SeparableClosure K) (y : Br L) :
    subgroupInvMap K σ.fieldRange.fixingSubgroup (isOpen_fixingSubgroup_fieldRange K L σ)
        (explicitMap2 (AbsoluteGaloisGroup L) (UnitsCoeff L) ↥σ.fieldRange.fixingSubgroup
          (UnitsCoeff K)
          ((absoluteGaloisGroupEquivFixingSubgroup K L σ).symm :
            ↥σ.fieldRange.fixingSubgroup →ₜ* AbsoluteGaloisGroup L)
          (unitsCoeffMapSymm K L σ) continuous_of_discreteTopology
          (unitsCoeffMapSymm_smul K L σ) ((unitsRepH2Equiv L).symm y)) =
      invMap L y := by
  rw [subgroupInvMap_apply, ← brCor_apply, invMap_brCor]

/-- **Restriction from `G_K` multiplies the invariant by the index**:
`inv_U (res x) = [G_K : U] • inv_K x`, since `cor ∘ res` is multiplication by the index. -/
@[simp]
theorem subgroupInvMap_explicitRes2 (U : Subgroup (AbsoluteGaloisGroup K)) [U.FiniteIndex]
    (hU : IsOpen (U : Set (AbsoluteGaloisGroup K)))
    (x : H2 (AbsoluteGaloisGroup K) (UnitsCoeff K)) :
    subgroupInvMap K U hU (explicitRes2 (AbsoluteGaloisGroup K) (UnitsCoeff K) U x) =
      U.index • invMap K (unitsRepH2Equiv K x) := by
  rw [subgroupInvMap_apply, explicitCor2_comp_res2, map_nsmul, map_nsmul]

section Relative

variable (U V : Subgroup (AbsoluteGaloisGroup K)) [U.FiniteIndex] [V.FiniteIndex]
  (hU : IsOpen (U : Set (AbsoluteGaloisGroup K))) (hV : IsOpen (V : Set (AbsoluteGaloisGroup K)))
  (hVU : V ≤ U)

/-- **Corestriction preserves the invariant**: for open subgroups `V ≤ U` of `G_K`,
`inv_U (cor_V^U y) = inv_V y`, by transitivity of corestriction. -/
theorem subgroupInvMap_explicitCor2Le (y : H2 V (UnitsCoeff K)) :
    subgroupInvMap K U hU (explicitCor2Le (AbsoluteGaloisGroup K) (UnitsCoeff K) U V hVU
      (Subgroup.subgroupOf_isOpen U V hV) y) = subgroupInvMap K V hV y := by
  rw [subgroupInvMap_apply, subgroupInvMap_apply,
    explicitCor2_trans (AbsoluteGaloisGroup K) (UnitsCoeff K) U V hVU hU hV,
    AddMonoidHom.comp_apply]

/-- **Restriction multiplies the invariant by the relative index**: for open subgroups `V ≤ U` of
`G_K`, `inv_V (res_U^V x) = [U : V] • inv_U x`. -/
theorem subgroupInvMap_explicitMap2_subgroupInclusion (x : H2 U (UnitsCoeff K)) :
    subgroupInvMap K V hV (explicitMap2 U (UnitsCoeff K) V (UnitsCoeff K)
      (ContinuousMonoidHom.subgroupInclusion hVU) (AddMonoidHom.id _) continuous_id
      (fun _ _ => rfl) x) = V.relIndex U • subgroupInvMap K U hU x := by
  rw [← subgroupInvMap_explicitCor2Le K U V hU hV hVU,
    explicitCor2Le_explicitMap2_subgroupInclusion, map_nsmul]

end Relative

/-- **Conjugation preserves the invariant**: for `g : G_K`, an open subgroup `U` and its conjugate
`V = gUg⁻¹`, the class `(g)_* x ∈ H²(V, (Kˢ)ˣ)` of the compatible pair of `κ : V → U`,
`v ↦ g⁻¹ v g`, and the action `f` of `g` on `(Kˢ)ˣ` has the invariant of `x`, because
corestriction to `G_K` does not see the conjugation
(`TauCeti.ContCohomology.explicitCor2_explicitMap2_of_conj`). -/
theorem subgroupInvMap_explicitMap2_of_conj (U V : Subgroup (AbsoluteGaloisGroup K))
    [U.FiniteIndex] [V.FiniteIndex] (hU : IsOpen (U : Set (AbsoluteGaloisGroup K)))
    (hV : IsOpen (V : Set (AbsoluteGaloisGroup K))) (g : AbsoluteGaloisGroup K) (κ : V →ₜ* U)
    (hκ : ∀ v : V, (κ v : AbsoluteGaloisGroup K) = g⁻¹ * v * g)
    (f : UnitsCoeff K →+ UnitsCoeff K) (hf : ∀ m : UnitsCoeff K, f m = g • m)
    (hVU : V = U.map (MulAut.conj g).toMonoidHom) (x : H2 U (UnitsCoeff K)) :
    subgroupInvMap K V hV
        (explicitMap2 U (UnitsCoeff K) V (UnitsCoeff K) κ f continuous_of_discreteTopology
          (fun v m => by
            simp only [hf, Subgroup.smul_def, hκ, smul_smul, mul_assoc, mul_inv_cancel_left]) x) =
      subgroupInvMap K U hU x := by
  rw [subgroupInvMap_apply, subgroupInvMap_apply,
    explicitCor2_explicitMap2_of_conj U V (UnitsCoeff K) g κ hκ f hf hVU hU hV]

end TauCeti.ClassFieldTheory
