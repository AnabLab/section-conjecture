import SectionConjecture.Standard.GaloisLocalization
import SectionConjecture.Standard.LocalKummer

/-!
# Localization of classes with coefficients in the Tate module

Let `A` be an abelian variety over a field `K` with algebraic closure `K̄`, and `p` a prime. The
Tate module `T_pA(K̄) = lim A[p^n](K̄)` is a topological `ℤ_p`-representation of `Gal(K̄/K)`
(`globalTateRep`, jointly continuous by `continuous_globalTateRep`).

For a field `L` over `K`, for instance a completion `K_v`, and an embedding `ι : K̄ → L̄` over `K`,
the map `A.map ι` induces `T_pA(K̄) → T_pA(L̄)`, equivariant along the decomposition map
`decompHom ι : G_L → Gal(K̄/K)` (`tateComparison ι`). Restriction along `decompHom ι` followed by
this coefficient map is the localization

`locTate ι n : Hⁿ(Gal(K̄/K), T_pA(K̄)) ⟶ Hⁿ(G_L, T_pA(L̄))`,

whose target in degree one holds the local Kummer image `kummerImage A L p`
(`Standard/LocalKummer.lean`). The condition "`loc_v c` is in the integral Kummer image of
`J(K_v)^∧_p`" of Lemma 5.3 (`lem:kcost`, `splitglobal.tex` l.472–474) reads
`locTate ι 1 c ∈ kummerImage J K_v p`. This is item A10 (#577) of the list in #557.

openai/math proves that `σ ↦ σ P` is locally constant on `Gal(AlgebraicClosure K/K)`
(`SAV.AbVar.continuous_action`); `isLocallyConstant_map_apply` is the same argument for `Gal(K̄/K)`
and any algebraic closure `K̄`, the one `GalS` is built on.
-/

open TauCeti SAV CategoryTheory Filter Topology

namespace SectionConjecture.Standard

noncomputable section

variable {K : Type} [Field K] (A : AbVar K) (Kb : Type) [Field Kb] [Algebra K Kb]
  [IsAlgClosure K Kb] (p : ℕ) [Fact p.Prime]

section Continuity

/-- In the Krull topology, `σ ↦ σ x` is locally constant. -/
theorem eventually_apply_eq_gal (τ : Gal(Kb/K)) (x : Kb) :
    ∀ᶠ σ : Gal(Kb/K) in 𝓝 τ, σ x = τ x := by
  have h1 : ∀ᶠ σ : Gal(Kb/K) in 𝓝 1, σ x = x := by
    refine (krullTopology_mem_nhds_one_iff ..).mpr ⟨IntermediateField.adjoin K {x},
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x), ?_⟩
    exact fun σ h ↦ (IntermediateField.mem_fixingSubgroup_iff ..).mp h x
      (IntermediateField.mem_adjoin_simple_self K x)
  have : Tendsto (fun σ ↦ τ⁻¹ * σ) (𝓝 τ) (𝓝 1) := by
    simpa using (continuous_id'.const_mul τ⁻¹).tendsto τ
  filter_upwards [this.eventually h1] with σ h
  calc σ x = (τ * (τ⁻¹ * σ)) x := by rw [mul_inv_cancel_left]
    _ = τ x := by rw [AlgEquiv.mul_apply, h]

variable {A Kb} in
/-- Points over `K̄` have open stabilizers in `Gal(K̄/K)`. -/
theorem isLocallyConstant_map_apply (P : A.Point Kb) :
    IsLocallyConstant fun σ : Gal(Kb/K) ↦ A.map σ.toAlgHom P := by
  obtain ⟨R, _, _, i, f, _, hf⟩ := point_in_patch (X := A.sch) (Additive.toMul P)
  obtain ⟨S, hS⟩ := (finiteType_patch i).out
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun τ ↦ ?_
  have h : ∀ᶠ σ : Gal(Kb/K) in 𝓝 τ, ∀ x ∈ S, σ (f x) = τ (f x) :=
    (eventually_all_finset S).mpr fun _ _ ↦ eventually_apply_eq_gal Kb τ _
  filter_upwards [h] with σ hσ
  have heq : σ.toAlgHom.comp f = τ.toAlgHom.comp f := AlgHom.ext_of_adjoin_eq_top hS hσ
  change Additive.ofMul (specMap σ.toAlgHom ≫ Additive.toMul P) =
    Additive.ofMul (specMap τ.toAlgHom ≫ Additive.toMul P)
  rw [← hf, ← Category.assoc, ← Category.assoc, ← specMap_comp, ← specMap_comp, heq]

end Continuity

/-- The action of `σ ∈ Gal(K̄/K)` on `T_pA(K̄)`. -/
def globalTateAction (σ : Gal(Kb/K)) :
    TateModule p (A.Point Kb) →L[ℤ_[p]] TateModule p (A.Point Kb) where
  toLinearMap := TateModule.mapLinearMap (A.map σ.toAlgHom)
  cont := TateModule.continuous_iff.2 fun n ↦
    (TateModule.isLocallyConstant_proj n).comp (TateModule.levelMap (A.map σ.toAlgHom) n)

/-- **The Tate module `T_pA(K̄)` as a topological representation** of `Gal(K̄/K)` over `ℤ_p`. -/
def globalTateRep : TopRep ℤ_[p] Gal(Kb/K) :=
  TopRep.of (ContRepresentation.ofMonoidHom
    { toFun := globalTateAction A Kb p
      map_one' := ContinuousLinearMap.ext fun _ ↦ TateModule.ext fun _ ↦ Subtype.ext
        (A.map_id _)
      map_mul' σ τ := ContinuousLinearMap.ext fun _ ↦ TateModule.ext fun _ ↦ Subtype.ext
        (A.map_comp σ.toAlgHom τ.toAlgHom _) })

variable {A Kb p}

omit [IsAlgClosure K Kb] in
/-- The action on `T_pA(K̄)` is levelwise the action on points. -/
theorem proj_globalTateRep (σ : Gal(Kb/K)) (x : globalTateRep A Kb p) (n : ℕ) :
    (TateModule.proj n ((globalTateRep A Kb p).ρ σ x) : A.Point Kb) =
      A.map σ.toAlgHom (TateModule.proj n (x : TateModule p (A.Point Kb))) :=
  rfl

variable (A Kb p)

/-- The action of `Gal(K̄/K)` on `T_pA(K̄)` is jointly continuous. -/
theorem continuous_globalTateRep :
    Continuous fun q : Gal(Kb/K) × globalTateRep A Kb p ↦ (globalTateRep A Kb p).ρ q.1 q.2 := by
  refine TateModule.continuous_iff.2 fun n ↦ (IsLocallyConstant.iff_eventually_eq _).2 ?_
  rintro ⟨σ, x⟩
  filter_upwards [((isLocallyConstant_map_apply
      (TateModule.proj n (x : TateModule p (A.Point Kb)) : A.Point Kb)).eventually_eq
        σ).prodMk_nhds ((TateModule.isLocallyConstant_proj n).eventually_eq x)] with q hq
  apply Subtype.ext
  rw [proj_globalTateRep, proj_globalTateRep, hq.2]
  exact hq.1

variable {A Kb p} {L : Type} [Field L] [Algebra K L]

/-- **The comparison** `T_pA(K̄) → T_pA(L̄)` induced by `ι : K̄ → L̄`, a morphism of
representations of `G_L` when `Gal(K̄/K)` acts through the decomposition map of `ι`. -/
def tateComparison (ι : Kb →ₐ[K] AlgebraicClosure L) :
    TopRep.res (decompHom ι : Field.absoluteGaloisGroup L →* Gal(Kb/K)) (globalTateRep A Kb p) ⟶
      tateRep A L p :=
  TopRep.ofHom
    { toLinearMap := TateModule.mapLinearMap (A.map ι)
      cont := TateModule.continuous_iff.2 fun n ↦
        (TateModule.isLocallyConstant_proj n).comp (TateModule.levelMap (A.map ι) n)
      isIntertwining' σ := ContinuousLinearMap.ext fun _ ↦ TateModule.ext fun _ ↦ Subtype.ext (by
        change A.map ι (A.map (decompHom ι σ).toAlgHom _) =
          A.map ((AlgEquiv.toAlgHom σ).restrictScalars K) (A.map ι _)
        rw [← A.map_comp, ← A.map_comp, show ι.comp (decompHom ι σ).toAlgHom =
          ((AlgEquiv.toAlgHom σ).restrictScalars K).comp ι from
            AlgHom.ext fun y ↦ decompHom_spec ι σ y]) }

/-- The comparison is levelwise `A.map ι`. -/
theorem proj_tateComparison (ι : Kb →ₐ[K] AlgebraicClosure L) (x : globalTateRep A Kb p)
    (n : ℕ) :
    (TateModule.proj n ((tateComparison ι).hom x) : A.Point (AlgebraicClosure L)) =
      A.map ι (TateModule.proj n (x : TateModule p (A.Point Kb))) :=
  rfl

/-- **Localization with Tate-module coefficients**
`Hⁿ(Gal(K̄/K), T_pA(K̄)) ⟶ Hⁿ(G_L, T_pA(L̄))`: restriction along the decomposition map of `ι`,
followed by `tateComparison ι`. In degree one its target holds the local Kummer image. -/
abbrev locTate (ι : Kb →ₐ[K] AlgebraicClosure L) (n : ℕ) :
    continuousCohomology n (globalTateRep A Kb p) ⟶ continuousCohomology n (tateRep A L p) :=
  ContinuousCohomology.map (decompHom ι) (tateComparison ι) n

end

end SectionConjecture.Standard
