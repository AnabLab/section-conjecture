import SectionConjecture.Standard.GoodReductionValuations
import SectionConjecture.Standard.PRankJacobian
import SectionConjecture.Standard.CurveModel
import SectionConjecture.AbelianVarieties.SpecialResidue
import SectionConjecture.Standard.FiniteFieldOfDefinition

/-!
# Curves over `κ̄_E` with given residue function fields (glue for #1977)

The valuations of step (b) and (c) of #1977 have residue fields that are function fields over
`κ = 𝒪_{ℂ_p}/𝔪`, while the abelian varieties of #1977 live over an algebraic closure `κ̄_E` of the
residue field of `O_E`. Two standard facts connect them:

* `bijective_of_comp_specialGeometric`: every embedding `j : κ̄_E → κ` over `O_E` is an
  isomorphism, since `κ = 𝔽̄_p` is algebraic over `𝔽_p`;
* `exists_smoothProjCurve_of_ringHom_bijective`: a function field `L` over `κ`, viewed over
  `κ̄_E` through such a `j`, is the function field of a smooth projective curve over `κ̄_E`, whose
  Jacobian has no `p`-torsion when `L` has `p`-rank `0`.

Searched Mathlib, TauCeti and openai/math, and this repository: the model of a function field over
a perfect field is `IsCurveFunctionField.exists_smoothProjCurve_of_perfectField`, and the
algebraicity of `κ` over `𝔽_p` is `isAlgebraic_padicComplexResidue`; neither the transport along
`j` nor the comparison of `funFieldPRank` with the `p`-torsion of the Jacobian is there.
-/

noncomputable section

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory IsLocalRing

variable {p : ℕ} [Fact p.Prime]

/-- **Standard result.** (Glue for #1977.) Let `k ⊆ ℂ_p` be a subfield, with valuation subring
`O = 𝒪_{ℂ_p} ∩ k`. Every ring homomorphism `j : κ̄_O → κ` from an algebraic closure of the residue
field of `O` to the residue field `κ = 𝒪_{ℂ_p}/𝔪` of `ℂ_p`, compatible with the residue maps of
`O`, is bijective.

Proof: `j` is injective as a homomorphism of fields, and its image is algebraically closed. `κ`
is algebraic over `𝔽_p` (`isAlgebraic_padicComplexResidue`), hence integral over the image of
`j`, so `j` is onto (`IsAlgClosed.ringHom_bijective_of_isIntegral`). Proof by riccardobrasca
(review of #2146). -/
theorem bijective_of_comp_specialGeometric {k : Type} [Field k] [Algebra k ℂ_[p]]
    {O : ValuationSubring k} (hO : (PadicComplexInt p).comap (algebraMap k ℂ_[p]) = O)
    (j : AlgebraicClosure (ResidueField O) →+* ResidueField (PadicComplexInt p))
    (_hj : j.comp (specialGeometric O) = residueMap hO) :
    Function.Bijective j := by
  have : CharP (ResidueField (PadicComplexInt p)) p := MetroLevels.charP_residueField
  have : CharP (AlgebraicClosure (ResidueField O)) p := j.charP j.injective p
  let f := ZMod.castHom (dvd_refl p) (AlgebraicClosure (ResidueField O))
  let := (j.comp f).toAlgebra
  have := isAlgebraic_padicComplexResidue p
  apply IsAlgClosed.ringHom_bijective_of_isIntegral
  apply RingHom.IsIntegral.tower_top f
  exact fun x ↦ (Algebra.IsAlgebraic.isAlgebraic (R := ZMod p) x).isIntegral

/-- **Standard result.** (Glue for #1977.) Let `j : k₁ → k₂` be an isomorphism of fields, `k₂`
algebraically closed, and `L` a function field of one variable over `k₂`. Through `j`, `L` is the
function field of a smooth projective curve `C` over `k₁`, with a flat monomorphism
`η : Spec L → C` over `k₁`. If `L` has `p`-rank `0` (`funFieldPRank`), the Jacobian of `C` has no
nonzero `k₁`-point killed by `p`.

Proof in the literature.
* Through `j`, `L` is a function field over the algebraically closed, hence perfect, field `k₁`, in
  which `k₁` is algebraically closed. So it has a smooth projective model
  (`IsCurveFunctionField.exists_smoothProjCurve_of_perfectField`; Stacks Project, Theorem 53.2.6
  and Lemma 53.2.8).
* `J(k₁) ≅ Pic⁰(C) ≅ Pic⁰(L)` (Abel–Jacobi: J. S. Milne, *Jacobian Varieties*, in *Arithmetic
  Geometry*, Springer 1986, Theorem 1.1), transported along `j`. For an abelian variety `J` over an
  algebraically closed field, `J[p^n](k₁) ≅ (ℤ/p^n)^f` for one `f` and all `n`
  (`AV.card_pow_torsion_geometric`; D. Mumford, *Abelian Varieties*, §15), and `f` is the
  `ℤ_p`-rank of `T_p J`. So `f = funFieldPRank p hL = 0`, and `J[p](k₁) = 0`.

Proof: from `PicardDivisible.exists_smoothProjCurve_of_isAlgClosed`,
`JacobianData.nonempty_pic0_addEquiv` and
`SAV.AbVar.eq_zero_of_nsmul_eq_zero_of_finrank_tateModule_eq_zero`. -/
theorem exists_smoothProjCurve_of_ringHom_bijective {k₁ k₂ L : Type} [Field k₁] [Field k₂]
    [IsAlgClosed k₂] [Field L] [Algebra k₂ L] (j : k₁ →+* k₂) (hj : Function.Bijective j)
    (hL : TauCeti.IsFunctionField k₂ L) :
    letI : Algebra k₁ L := ((algebraMap k₂ L).comp j).toAlgebra
    ∃ (C : SmoothProjCurve k₁) (η : SAV.spec k₁ L ⟶ C.toOver), Flat η.left ∧ Mono η.left ∧
      (funFieldPRank p hL = 0 → ∀ (𝒥C : C.AbelJacobiSystem) (x : (ofTC 𝒥C.J).Point k₁),
        p • x = 0 → x = 0) := by
  let _ : Algebra k₁ L := ((algebraMap k₂ L).comp j).toAlgebra
  let σ : k₁ ≃+* k₂ := RingEquiv.ofBijective j hj
  have : IsAlgClosed k₁ := IsAlgClosed.of_ringEquiv k₂ k₁ σ.symm
  let _ : Algebra k₁ k₂ := j.toAlgebra
  have : IsScalarTower k₁ k₂ L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional k₁ k₂ :=
    Module.Finite.equiv (AlgEquiv.ofBijective (Algebra.ofId k₁ k₂) hj).toLinearEquiv
  have hL₁ : TauCeti.IsFunctionField k₁ L := hL.of_finiteDimensional
  obtain ⟨C, η, hflat, hmono⟩ := PicardDivisible.exists_smoothProjCurve_of_isAlgClosed hL₁
  refine ⟨C, η, hflat, hmono, fun h0 𝒥C x hx ↦ ?_⟩
  obtain ⟨φ⟩ := 𝒥C.toJacobianData.nonempty_pic0_addEquiv η hflat hmono hL₁ hL σ
    (RingEquiv.refl L) fun _ ↦ rfl
  refine (ofTC 𝒥C.J).eq_zero_of_nsmul_eq_zero_of_finrank_tateModule_eq_zero p ?_ hx
  rw [← (tateCongr p φ).finrank_eq]
  exact h0

/-- A flat monomorphic generic point `Spec L' → C` of a curve over `k₁`, moved along an
isomorphism `L ≅ L'` of fields over `k₂`, where `k₁` acts through `j : k₁ → k₂`. -/
theorem exists_genericPoint_of_algEquiv {k₁ k₂ L L' : Type} [Field k₁] [Field k₂]
    [Field L] [Field L'] [Algebra k₂ L] [Algebra k₂ L'] (j : k₁ →+* k₂) (e : L ≃ₐ[k₂] L')
    {C : SmoothProjCurve k₁}
    (ηx : letI : Algebra k₁ L' := ((algebraMap k₂ L').comp j).toAlgebra
      SAV.spec k₁ L' ⟶ C.toOver)
    (hηx : Flat ηx.left ∧ Mono ηx.left) :
    letI : Algebra k₁ L := ((algebraMap k₂ L).comp j).toAlgebra
    ∃ η' : SAV.spec k₁ L ⟶ C.toOver, Flat η'.left ∧ Mono η'.left := by
  let : Algebra k₁ L := ((algebraMap k₂ L).comp j).toAlgebra
  let : Algebra k₁ L' := ((algebraMap k₂ L').comp j).toAlgebra
  let f : L' →ₐ[k₁] L := { (e.symm : L' →+* L) with commutes' := fun c ↦ e.symm.commutes (j c) }
  let g : L →ₐ[k₁] L' := { (e : L →+* L') with commutes' := fun c ↦ e.commutes (j c) }
  have : IsIso (SAV.specMap f) :=
    ⟨⟨SAV.specMap g, by
      rw [← SAV.specMap_comp, ← SAV.specMap_id]
      congr 1
      exact AlgHom.ext fun x ↦ e.symm_apply_apply x, by
      rw [← SAV.specMap_comp, ← SAV.specMap_id]
      congr 1
      exact AlgHom.ext fun x ↦ e.apply_symm_apply x⟩⟩
  have : IsIso (SAV.specMap f).left := (Over.forget _).map_isIso (SAV.specMap f)
  obtain ⟨_, _⟩ := hηx
  refine ⟨SAV.specMap f ≫ ηx, ?_, ?_⟩
  · change Flat ((SAV.specMap f).left ≫ ηx.left)
    infer_instance
  · change Mono ((SAV.specMap f).left ≫ ηx.left)
    infer_instance

/-- `exists_smoothProjCurve_of_ringHom_bijective`, with generic points from every field
isomorphic to `L` over `k₂`: one curve `C` over `k₁` serves all of them. -/
theorem exists_smoothProjCurve_forall_algEquiv {k₁ k₂ L : Type} [Field k₁] [Field k₂]
    [IsAlgClosed k₂] [Field L] [Algebra k₂ L] (j : k₁ →+* k₂) (hj : Function.Bijective j)
    (hL : TauCeti.IsFunctionField k₂ L) :
    ∃ C : SmoothProjCurve k₁,
      (∀ (L' : Type) [Field L'] [Algebra k₂ L'], Nonempty (L' ≃ₐ[k₂] L) →
        letI : Algebra k₁ L' := ((algebraMap k₂ L').comp j).toAlgebra
        ∃ ηx : SAV.spec k₁ L' ⟶ C.toOver, Flat ηx.left ∧ Mono ηx.left) ∧
      (funFieldPRank p hL = 0 → ∀ (𝒥C : C.AbelJacobiSystem) (x : (ofTC 𝒥C.J).Point k₁),
        p • x = 0 → x = 0) := by
  obtain ⟨C, ηx, hηx₁, hηx₂, htors⟩ :=
    exists_smoothProjCurve_of_ringHom_bijective (p := p) j hj hL
  exact ⟨C, fun L' _ _ ⟨e⟩ ↦ exists_genericPoint_of_algEquiv j e ηx ⟨hηx₁, hηx₂⟩, htors⟩

end SectionConjecture.Standard
