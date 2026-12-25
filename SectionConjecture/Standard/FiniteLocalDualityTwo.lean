import SectionConjecture.Standard.FiniteLocalDualityOne
import SectionConjecture.Standard.GlobalEulerProduct

/-!
# Local Tate duality for finite modules in degrees `(2, 0)`, on continuous cohomology

Let `L` be a nonarchimedean local field and `G_L = Field.absoluteGaloisGroup L`. TauCeti's local
Tate duality in degrees `(2, 0)`, `TauCeti.ClassFieldTheory.dualityMap2_kummerCoeff_bijective`, is
stated for `Gal(Lˢ/L)` on the explicit low-degree cochain model, with coefficients
`μₙ = KummerCoeff L n`. This file moves it to Mathlib's `continuousCohomology` of `G_L`, for
modules restricted along a continuous homomorphism `φ : G_L → Λ` and coefficients `C` identified
with `μₙ` compatibly with `φ`; it does the same for `H²(G_L, μₙ) ≃ ℤ/n`
(`TauCeti.ClassFieldTheory.explicitH2MuEquivZMod`). It also identifies `μₙ(K_S)` with `μₙ(Lˢ)`
along the decomposition map `G_L → G_{K,S}` of a number field `K`.

The transfer goes along the restriction isomorphism `G_L ≅ Gal(Lˢ/L)`
(`TauCeti.absoluteGaloisGroupRestrictEquiv`): cup products are natural in compatible pairs
(`TauCeti.TopPairing.cup_map`), and the explicit model computes them
(`TauCeti.ContCohomology.explicitAddEquiv_cup20`).

## Main results

* `SectionConjecture.Standard.bijective_cup_two_zero_res_of_bijective_dualityMap2`: the abstract
  transfer, along an isomorphism of topological groups and compatible coefficient isomorphisms.
* `SectionConjecture.Standard.bijective_cup_two_zero_res_of_kummerCoeff`: for `C ≅ μₙ`, the cup
  product `H²(G_L, M) → Hom(H⁰(G_L, Hom(M, C)), H²(G_L, C))` is bijective.
* `SectionConjecture.Standard.nonempty_continuousCohomology_two_res_addEquiv_zmod`: for `C ≅ μₙ`,
  `H²(G_L, C) ≃ ℤ/n`.
* `SectionConjecture.Standard.exists_addEquiv_fixedPoints_ramKernel_kummerCoeff`:
  `μₙ(K_S) ≅ μₙ(Lˢ)` along the decomposition map, when the prime factors of `n` lie in `S`.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., Corollary I.2.3.
* J.-P. Serre, *Galois Cohomology*, II.5.2, Theorem 2.
-/

namespace SectionConjecture.Standard

open CategoryTheory PartI TauCeti TauCeti.ContCohomology

section Transport

/-- An isomorphism of topological groups `e : A ≅ B` and an isomorphism of coefficients compatible
with it induce bijections on continuous cohomology. This is
`SectionConjecture.ContinuousCohomology.bijective_map_of_continuousMulEquiv` of
`PartI/LocalGradedMiddle.lean`, restated here because importing that file would add several
hundred modules of the project (curves, abelian varieties) to the imports of this one. -/
private theorem bijective_continuousCohomology_map_of_continuousMulEquiv {k : Type} [CommRing k]
    [TopologicalSpace k] {A B : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B] (e : A ≃ₜ* B) {X : TopRep k B}
    {Y : TopRep k A} (f : TopRep.res ((e : A →ₜ* B) : A →* B) X ⟶ Y) (f' : Y.V →L[k] X.V)
    (h₁ : ∀ v, f' (f.hom v) = v) (h₂ : ∀ v, f.hom (f' v) = v) (n : ℕ) :
    Function.Bijective (ContinuousCohomology.map (e : A →ₜ* B) f n) := by
  let g : TopRep.res ((e.symm : B →ₜ* A) : B →* A) Y ⟶ X :=
    TopRep.ofHom
      { toContinuousLinearMap := f'
        isIntertwining' := fun b ↦ ContinuousLinearMap.ext fun v ↦ by
          change f' (Y.ρ (e.symm b) v) = X.ρ b (f' v)
          have hc := TopRep.hom_comm_apply f (e.symm b) (f' v)
          change f.hom (X.ρ (e (e.symm b)) (f' v)) = Y.ρ (e.symm b) (f.hom (f' v)) at hc
          rw [e.apply_symm_apply, h₂] at hc
          rw [← hc, h₁] }
  have hid {C : Type} [Group C] [TopologicalSpace C] [IsTopologicalGroup C] {Z : TopRep k C}
      (θ : C →ₜ* C) (hθ : ∀ c, θ c = c) (h : TopRep.res (θ : C →* C) Z ⟶ Z)
      (hh : ∀ v, h.hom v = v) : ContinuousCohomology.map θ h n = 𝟙 _ := by
    obtain rfl : θ = ContinuousMonoidHom.id C := ContinuousMonoidHom.ext hθ
    obtain rfl : h = 𝟙 Z := TopRep.hom_ext (ContIntertwiningMap.ext (ContinuousLinearMap.ext hh))
    exact ContinuousCohomology.map_id Z n
  have hgf := ContinuousCohomology.map_comp (e : A →ₜ* B) (e.symm : B →ₜ* A) f g n
  have hfg := ContinuousCohomology.map_comp (e.symm : B →ₜ* A) (e : A →ₜ* B) g f n
  rw [hid _ (fun b ↦ e.apply_symm_apply b) _ (fun v ↦ h₁ v)] at hgf
  rw [hid _ (fun a ↦ e.symm_apply_apply a) _ (fun v ↦ h₂ v)] at hfg
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨ContinuousCohomology.map (e.symm : B →ₜ* A) g n y, ?_⟩⟩
  · have := congrArg (ContinuousCohomology.map (e.symm : B →ₜ* A) g n) hxy
    rw [← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply, ← hgf] at this
    simpa using this
  · rw [← CategoryTheory.comp_apply, ← hfg]
    rfl

/-- The morphism `res_ψ (res_φ M₁) ⟶ M₂` of discrete modules given by an additive map `f` that is
equivariant along `φ ∘ ψ`. -/
private def resResHom {Γ Λ₁ Λ₂ : Type} [Group Γ] [Group Λ₁] [Group Λ₂] (φ : Λ₁ →* Γ)
    (ψ : Λ₂ →* Λ₁) {M₁ M₂ : Type} [AddCommGroup M₁] [TopologicalSpace M₁] [DiscreteTopology M₁]
    [DistribMulAction Γ M₁] [AddCommGroup M₂] [TopologicalSpace M₂] [DiscreteTopology M₂]
    [DistribMulAction Λ₂ M₂] (f : M₁ →+ M₂) (hf : ∀ (h : Λ₂) (m : M₁), f (φ (ψ h) • m) = h • f m) :
    TopRep.res ψ (TopRep.res φ (ofDiscreteModule ℤ Γ M₁)) ⟶ ofDiscreteModule ℤ Λ₂ M₂ :=
  TopRep.ofHom
    { toContinuousLinearMap :=
        ⟨f.toIntLinearMap, continuous_of_discreteTopology (α := M₁) (β := M₂)⟩
      isIntertwining' h := by ext m; exact hf h m }

/-- `resResHom` of an additive isomorphism, along an isomorphism of topological groups, induces
bijections on continuous cohomology. -/
private theorem bijective_map_resResHom {Γ Λ₁ Λ₂ : Type} [Group Γ] [Group Λ₁]
    [TopologicalSpace Λ₁] [IsTopologicalGroup Λ₁] [Group Λ₂] [TopologicalSpace Λ₂]
    [IsTopologicalGroup Λ₂] (ψ : Λ₂ ≃ₜ* Λ₁) (φ : Λ₁ →* Γ)
    {M₁ M₂ : Type} [AddCommGroup M₁] [TopologicalSpace M₁] [DiscreteTopology M₁]
    [DistribMulAction Γ M₁] [AddCommGroup M₂] [TopologicalSpace M₂] [DiscreteTopology M₂]
    [DistribMulAction Λ₂ M₂] (f : M₁ ≃+ M₂)
    (hf : ∀ (h : Λ₂) (m : M₁), (f : M₁ →+ M₂) (φ (((ψ : Λ₂ →ₜ* Λ₁) : Λ₂ →* Λ₁) h) • m) =
      h • (f : M₁ →+ M₂) m) (n : ℕ) :
    Function.Bijective (ContinuousCohomology.map (ψ : Λ₂ →ₜ* Λ₁)
      (resResHom φ ((ψ : Λ₂ →ₜ* Λ₁) : Λ₂ →* Λ₁) (f : M₁ →+ M₂) hf) n) :=
  bijective_continuousCohomology_map_of_continuousMulEquiv ψ _
    ⟨(f.symm : M₂ →+ M₁).toIntLinearMap, continuous_of_discreteTopology (α := M₂) (β := M₁)⟩
    (fun v ↦ f.symm_apply_apply v) (fun v ↦ f.apply_symm_apply v) n

end Transport

section Transfer

variable {Γ G Λ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [LocallyCompactSpace Γ] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group Λ] [TopologicalSpace Λ]
  {M : Type} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction Λ M]
  {A : Type} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction Γ A]
  [ContinuousSMul Γ A] [Finite A]
  {C : Type} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction Λ C]
  {N : Type} [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N] [DistribMulAction Γ N]
  [ContinuousSMul Γ N]

/-- **Duality in degrees `(2, 0)` moves along isomorphisms.** Let `ψ : Γ ≅ G` be an isomorphism
of topological groups, with `Γ` locally compact, and `φ : G → Λ` a continuous homomorphism. Let
`M`, `C` be discrete `Λ`-modules and `A`, `N` discrete `Γ`-modules, with additive isomorphisms
`e : M ≃ A` and `j : C ≃ N` equivariant along `φ ∘ ψ`. If the explicit duality map
`H²(Γ, A) → Hom(H⁰(Γ, Hom(A, N)), H²(Γ, N))` (`dualityMap2`) is bijective, then so is the cup
product `H²(G, M) → Hom(H⁰(G, Hom(M, C)), H²(G, C))` of the evaluation pairing
`M × Hom(M, C) → C`, restricted along `φ`. -/
theorem bijective_cup_two_zero_res_of_bijective_dualityMap2 (ψ : Γ ≃ₜ* G) (φ : G →ₜ* Λ)
    (e : M ≃+ A) (he : ∀ (γ : Γ) (m : M), e (φ (ψ γ) • m) = γ • e m)
    (j : C ≃+ N) (hj : ∀ (γ : Γ) (c : C), j (φ (ψ γ) • c) = γ • j c)
    (hD : Function.Bijective (dualityMap2 Γ A N)) :
    Function.Bijective (((ofDiscreteModulePairing (InternalHom.evalPairing Λ).flip
      InternalHom.evalPairing_flip_equivariant : TopPairing (ofDiscreteModule ℤ Λ M)
        (ofDiscreteModule ℤ Λ (InternalHom Λ M C)) (ofDiscreteModule ℤ Λ C)).res
          (φ : G →* Λ)).cup 2 0) := by
  -- The coefficient maps `fX`, `fY`, `fZ` over `ψ`, bijective on cohomology.
  have hinv (γ : Γ) (a : A) : e.symm (γ⁻¹ • a) = (φ (ψ γ))⁻¹ • e.symm a := by
    rw [AddEquiv.symm_apply_eq, ← map_inv, ← map_inv, he, AddEquiv.apply_symm_apply]
  let jD : InternalHom Λ M C ≃+ InternalHom Γ A N :=
    { toFun f := InternalHom.of _ (((j : C →+ N).comp f.toAddMonoidHom).comp (e.symm : A →+ M))
      invFun g := InternalHom.of _ (((j.symm : N →+ C).comp g.toAddMonoidHom).comp (e : M →+ A))
      left_inv f := InternalHom.ext (AddMonoidHom.ext fun m ↦ by
        change j.symm (j (f.toAddMonoidHom (e.symm (e m)))) = f.toAddMonoidHom m
        rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply])
      right_inv g := InternalHom.ext (AddMonoidHom.ext fun a ↦ by
        change j (j.symm (g.toAddMonoidHom (e (e.symm a)))) = g.toAddMonoidHom a
        rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply])
      map_add' f g := InternalHom.ext (AddMonoidHom.ext fun m ↦ map_add j _ _) }
  have hjD (γ : Γ) (f : InternalHom Λ M C) :
      (jD : InternalHom Λ M C →+ InternalHom Γ A N) ((φ : G →* Λ) ((ψ : Γ →ₜ* G) γ) • f) =
        γ • (jD : InternalHom Λ M C →+ InternalHom Γ A N) f := by
    refine InternalHom.ext (AddMonoidHom.ext fun a ↦ ?_)
    change j ((φ (ψ γ) • f).toAddMonoidHom (e.symm a)) = (γ • jD f).toAddMonoidHom a
    rw [InternalHom.toAddMonoidHom_smul, InternalHom.toAddMonoidHom_smul, homAction_apply,
      homAction_apply, hj]
    change γ • j (f.toAddMonoidHom ((φ (ψ γ))⁻¹ • e.symm a)) =
      γ • j (f.toAddMonoidHom (e.symm (γ⁻¹ • a)))
    rw [hinv]
  let fX := resResHom (φ : G →* Λ) ((ψ : Γ →ₜ* G) : Γ →* G) (e : M →+ A) he
  let fY := resResHom (φ : G →* Λ) ((ψ : Γ →ₜ* G) : Γ →* G)
    (jD : InternalHom Λ M C →+ InternalHom Γ A N) hjD
  let fZ := resResHom (φ : G →* Λ) ((ψ : Γ →ₜ* G) : Γ →* G) (j : C →+ N) hj
  have hX := bijective_map_resResHom ψ (φ : G →* Λ) e he 2
  have hY := bijective_map_resResHom ψ (φ : G →* Λ) jD hjD 0
  have hZ := bijective_map_resResHom ψ (φ : G →* Λ) j hj (2 + 0)
  -- Naturality of the cup product in the compatible triple `(fX, fY, fZ)`.
  let P := (ofDiscreteModulePairing (InternalHom.evalPairing Λ).flip
      InternalHom.evalPairing_flip_equivariant : TopPairing (ofDiscreteModule ℤ Λ M)
        (ofDiscreteModule ℤ Λ (InternalHom Λ M C)) (ofDiscreteModule ℤ Λ C)).res (φ : G →* Λ)
  let P' := (ofDiscreteModulePairing (InternalHom.evalPairing Γ).flip
      InternalHom.evalPairing_flip_equivariant : TopPairing (ofDiscreteModule ℤ Γ A)
        (ofDiscreteModule ℤ Γ (InternalHom Γ A N)) (ofDiscreteModule ℤ Γ N))
  have hcup := TopPairing.cup_map P P' (ψ : Γ →ₜ* G) fX fY fZ (fun x y ↦ by
    change j ((y : InternalHom Λ M C).toAddMonoidHom x) =
      (jD y).toAddMonoidHom (e x)
    exact congrArg (fun z ↦ j (y.toAddMonoidHom z)) (e.symm_apply_apply x).symm) 2 0
  -- Over `Γ`, the cup product is `dualityMap2` in the explicit model.
  have hcomp (x : H2 Γ A) (y : H0 Γ (InternalHom Γ A N)) :
      P'.cup 2 0 (explicitH2AddEquivContinuousCohomology Γ A x)
          ((explicitH0IsoContinuousCohomology Γ (InternalHom Γ A N)).hom y) =
        explicitH2AddEquivContinuousCohomology Γ N (dualityMap2 Γ A N x y) :=
    explicitAddEquiv_cup20 Γ A (InternalHom Γ A N) N _ _ x y
  let TX := ConcreteCategory.hom (ContinuousCohomology.map (ψ : Γ →ₜ* G) fX 2)
  let TY := ConcreteCategory.hom (ContinuousCohomology.map (ψ : Γ →ₜ* G) fY 0)
  let TZ := ConcreteCategory.hom (ContinuousCohomology.map (ψ : Γ →ₜ* G) fZ (2 + 0))
  let E0 := (explicitH0IsoContinuousCohomology Γ (InternalHom Γ A N)).toContinuousLinearEquiv
  let β : continuousCohomology 0 (TopRep.res (φ : G →* Λ)
      (ofDiscreteModule ℤ Λ (InternalHom Λ M C))) ≃+ H0 Γ (InternalHom Γ A N) :=
    (AddEquiv.ofBijective (AddMonoidHom.mk' TY (map_add TY)) hY).trans
      E0.symm.toLinearEquiv.toAddEquiv
  have hkey (a) (b) : TZ (P.cup 2 0 a b) = explicitH2AddEquivContinuousCohomology Γ N
      (dualityMap2 Γ A N ((explicitH2AddEquivContinuousCohomology Γ A).symm (TX a)) (β b)) := by
    rw [hcup, ← hcomp, AddEquiv.apply_symm_apply]
    exact congrArg (P'.cup 2 0 (TX a)) (E0.apply_symm_apply (TY b)).symm
  have hα : Function.Bijective fun a ↦ (explicitH2AddEquivContinuousCohomology Γ A).symm (TX a) :=
    (explicitH2AddEquivContinuousCohomology Γ A).symm.bijective.comp hX
  refine ⟨fun a a' h ↦ hα.1 (hD.1 (AddMonoidHom.ext fun y ↦ ?_)), fun F ↦ ?_⟩
  · obtain ⟨b, rfl⟩ := β.surjective y
    apply (explicitH2AddEquivContinuousCohomology Γ N).injective
    exact (hkey a b).symm.trans ((congrArg (fun f ↦ TZ (f b)) h).trans (hkey a' b))
  · let h : H0 Γ (InternalHom Γ A N) →+ H2 Γ N :=
      (explicitH2AddEquivContinuousCohomology Γ N).symm.toAddMonoidHom.comp
        ((AddMonoidHom.mk' TZ (map_add TZ)).comp (F.toAddMonoidHom.comp β.symm.toAddMonoidHom))
    obtain ⟨x, hx⟩ := hD.2 h
    obtain ⟨a, ha⟩ := hα.2 x
    refine ⟨a, LinearMap.ext fun b ↦ hZ.1 ?_⟩
    change TZ (P.cup 2 0 a b) = TZ (F b)
    rw [hkey]
    dsimp only at ha
    rw [ha, hx]
    change explicitH2AddEquivContinuousCohomology Γ N
      ((explicitH2AddEquivContinuousCohomology Γ N).symm (TZ (F (β.symm (β b))))) = TZ (F b)
    rw [AddEquiv.apply_symm_apply, AddEquiv.symm_apply_apply]

end Transfer

section Local

variable {L : Type} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  {Λ : Type} [Group Λ] [TopologicalSpace Λ] (φ : Field.absoluteGaloisGroup L →ₜ* Λ)
  {C : Type} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction Λ C]
  {n : ℕ} (hn : IsUnit (n : L)) (j : C ≃+ KummerCoeff L n)
  (hj : ∀ (σ : Field.absoluteGaloisGroup L) (c : C),
    j (φ σ • c) = absoluteGaloisGroupRestrictEquiv L σ • j c)

private local instance : LocallyCompactSpace (AbsoluteGaloisGroup L) :=
  have : R1Space (AbsoluteGaloisGroup L) := @T2Space.r1Space _ _ krullTopology_t2
  have : WeaklyLocallyCompactSpace (AbsoluteGaloisGroup L) :=
    ⟨fun _ ↦ ⟨Set.univ, isCompact_univ, Filter.univ_mem⟩⟩
  WeaklyLocallyCompactSpace.locallyCompactSpace

include hn hj in
/-- **Local Tate duality in degrees `(2, 0)`, on continuous cohomology**, for modules restricted
along a continuous homomorphism `φ : G_L → Λ`, `L` a nonarchimedean local field. Let `M` be a
finite discrete `Λ`-module killed by `n`, with `n` invertible in `L`, and `C` a discrete
`Λ`-module with an additive isomorphism `j : C ≃ μₙ(Lˢ)` equivariant along `φ` and
`G_L ≅ Gal(Lˢ/L)`. Then the cup product
`H²(G_L, M) → Hom(H⁰(G_L, Hom(M, C)), H²(G_L, C))` of the evaluation pairing
`M × Hom(M, C) → C`, restricted along `φ`, is bijective: this is
`TauCeti.ClassFieldTheory.dualityMap2_kummerCoeff_bijective`, moved along
`bijective_cup_two_zero_res_of_bijective_dualityMap2`. -/
theorem bijective_cup_two_zero_res_of_kummerCoeff (M : Type) [AddCommGroup M]
    [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction Λ M] [ContinuousSMul Λ M]
    [Finite M] (hM : ∀ m : M, n • m = 0) :
    Function.Bijective (((ofDiscreteModulePairing (InternalHom.evalPairing Λ).flip
      InternalHom.evalPairing_flip_equivariant : TopPairing (ofDiscreteModule ℤ Λ M)
        (ofDiscreteModule ℤ Λ (InternalHom Λ M C)) (ofDiscreteModule ℤ Λ C)).res
          (φ : Field.absoluteGaloisGroup L →* Λ)).cup 2 0) := by
  let ψ := (absoluteGaloisGroupRestrictEquiv L).symm
  let : DistribMulAction (AbsoluteGaloisGroup L) M :=
    DistribMulAction.compHom M ((φ : Field.absoluteGaloisGroup L →* Λ).comp
      ((ψ : AbsoluteGaloisGroup L →ₜ* Field.absoluteGaloisGroup L) :
        AbsoluteGaloisGroup L →* Field.absoluteGaloisGroup L))
  have : ContinuousSMul (AbsoluteGaloisGroup L) M := ⟨by
    change Continuous fun p : AbsoluteGaloisGroup L × M ↦ φ (ψ p.1) • p.2
    exact (continuous_smul (M := Λ)).comp
      (((φ.continuous.comp ψ.continuous).comp continuous_fst).prodMk continuous_snd)⟩
  refine bijective_cup_two_zero_res_of_bijective_dualityMap2 ψ φ (AddEquiv.refl M)
    (fun _ _ ↦ rfl) j (fun γ c ↦ ?_) (ClassFieldTheory.dualityMap2_kummerCoeff_bijective hn M hM)
  rw [hj, ContinuousMulEquiv.apply_symm_apply]

include hn hj in
/-- **`H²(G_L, μₙ) ≃ ℤ/n`, on continuous cohomology**, for a discrete `Λ`-module `C` restricted
along a continuous homomorphism `φ : G_L → Λ`, `L` a nonarchimedean local field and `n` invertible
in `L`, with an additive isomorphism `j : C ≃ μₙ(Lˢ)` equivariant along `φ` and
`G_L ≅ Gal(Lˢ/L)`: `TauCeti.ClassFieldTheory.explicitH2MuEquivZMod`, moved along the restriction
isomorphism and `j`. -/
theorem nonempty_continuousCohomology_two_res_addEquiv_zmod :
    Nonempty (continuousCohomology 2 (TopRep.res (φ : Field.absoluteGaloisGroup L →* Λ)
      (ofDiscreteModule ℤ Λ C)) ≃+ ZMod n) := by
  let ψ := (absoluteGaloisGroupRestrictEquiv L).symm
  have hjZ (γ : AbsoluteGaloisGroup L) (c : C) :
      (j : C →+ KummerCoeff L n) ((φ : Field.absoluteGaloisGroup L →* Λ)
        (((ψ : AbsoluteGaloisGroup L →ₜ* Field.absoluteGaloisGroup L) :
          AbsoluteGaloisGroup L →* Field.absoluteGaloisGroup L) γ) • c) =
        γ • (j : C →+ KummerCoeff L n) c := by
    change j (φ (ψ γ) • c) = γ • j c
    rw [hj, ContinuousMulEquiv.apply_symm_apply]
  let T := ConcreteCategory.hom (ContinuousCohomology.map
    (ψ : AbsoluteGaloisGroup L →ₜ* Field.absoluteGaloisGroup L)
    (resResHom (φ : Field.absoluteGaloisGroup L →* Λ)
      ((ψ : AbsoluteGaloisGroup L →ₜ* Field.absoluteGaloisGroup L) :
        AbsoluteGaloisGroup L →* Field.absoluteGaloisGroup L)
      (j : C →+ KummerCoeff L n) hjZ) 2)
  exact ⟨((AddEquiv.ofBijective (AddMonoidHom.mk' T (map_add T))
    (bijective_map_resResHom ψ _ j hjZ 2)).trans
      (explicitH2AddEquivContinuousCohomology _ (KummerCoeff L n)).symm).trans
        (ClassFieldTheory.explicitH2MuEquivZMod L hn)⟩

end Local

section Coefficients

variable (K : Type) [Field K] (Kb : Type) [Field Kb] [Algebra K Kb] [IsAlgClosure K Kb]
  [CharZero Kb]

attribute [local instance] TopRep.distribMulAction in
/-- **`μₙ(K_S) = μₙ(Lˢ)` along the decomposition map.** Let `n ≠ 0` have all its prime factors
in `S`, and let `ι : K̄ → L̄` be a homomorphism over `K` into an algebraic closure of a field `L`
of characteristic zero. Then `ι` maps `μₙ(K_S)`, the invariants of `ramKernel K Kb S` in
`μₙ(K̄)`, isomorphically onto `μₙ(Lˢ)`, equivariantly along the decomposition map
`decompHomS ι S : G_L → G_{K,S}` and the restriction `G_L ≅ Gal(Lˢ/L)`. The invariants are all of
`μₙ(K̄)` (`fixedPoints_ramKernel_rootsOfUnity_eq_top`), and both sides have `n` elements. -/
theorem exists_addEquiv_fixedPoints_ramKernel_kummerCoeff (S : Set ℕ) {n : ℕ} (hn : n ≠ 0)
    (hS : ∀ q : ℕ, q.Prime → q ∣ n → q ∈ S) {L : Type} [Field L] [CharZero L] [Algebra K L]
    (ι : Kb →ₐ[K] AlgebraicClosure L) :
    ∃ j : FixedPoints.addSubgroup (ramKernel K Kb S) (RootsCoeff Kb n) ≃+ KummerCoeff L n,
      ∀ (σ : Field.absoluteGaloisGroup L)
        (c : FixedPoints.addSubgroup (ramKernel K Kb S) (RootsCoeff Kb n)),
        j (decompHomS ι S σ • c) = absoluteGaloisGroupRestrictEquiv L σ • j c := by
  have : NeZero (n : L) := ⟨Nat.cast_ne_zero.mpr hn⟩
  have : NeZero (n : Kb) := ⟨Nat.cast_ne_zero.mpr hn⟩
  have : NeZero n := ⟨hn⟩
  have : IsAlgClosed Kb := IsAlgClosure.isAlgClosed K
  let r : RootsCoeff Kb n →+ (muRep L n).V := (restrictRootsOfUnity ι n).toAdditive
  let f := (muCoeffToKummerCoeff (L := L) (n := n)).comp
    (r.comp (FixedPoints.addSubgroup (ramKernel K Kb S) (RootsCoeff Kb n)).subtype)
  have hmu : Function.Injective (muCoeffToKummerCoeff (L := L) (n := n)) := fun ζ ζ' h ↦
    muToUnits_injective L n (congrArg
      (fun z ↦ ClassFieldTheory.unitsCoeffEquivUnitsRep L (kummerCoeffIncl L n z)) h)
  have hr : Function.Injective r := fun x y h ↦ by
    have h' : ι (((Additive.toMul x : rootsOfUnity n Kb) : Kbˣ) : Kb) =
        ι (((Additive.toMul y : rootsOfUnity n Kb) : Kbˣ) : Kb) :=
      congrArg (fun z : (muRep L n).V ↦ (((Additive.toMul (show MuCoeff L n from z) :
        rootsOfUnity n (AlgebraicClosure L)) : (AlgebraicClosure L)ˣ) : AlgebraicClosure L)) h
    exact Additive.toMul.injective (Subtype.ext (Units.ext (ι.injective h')))
  have hinj : Function.Injective f := hmu.comp (hr.comp Subtype.val_injective)
  have hcard : Nat.card (KummerCoeff L n) ≤
      Nat.card (FixedPoints.addSubgroup (ramKernel K Kb S) (RootsCoeff Kb n)) := by
    rw [natCard_kummerCoeff (NeZero.ne (n : L)).isUnit,
      fixedPoints_ramKernel_rootsOfUnity_eq_top K Kb S hn hS, AddSubgroup.card_top]
    exact (HasEnoughRootsOfUnity.natCard_rootsOfUnity Kb n).ge
  refine ⟨AddEquiv.ofBijective f (hinj.bijective_of_nat_card_le hcard), fun σ c ↦ ?_⟩
  have h1 : r ((decompHomS ι S σ • c : FixedPoints.addSubgroup _ _) : RootsCoeff Kb n) =
      σ • r (c : RootsCoeff Kb n) :=
    Additive.toMul.injective (Subtype.ext (Units.ext (decompHom_spec ι σ _)))
  exact (congrArg muCoeffToKummerCoeff h1).trans (muCoeffToKummerCoeff_smul σ _ rfl _)

end Coefficients

end SectionConjecture.Standard
