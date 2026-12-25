import SectionConjecture.Standard.ModelMorphism

/-!
# Unramified Galois covers of curves

Two standard results on the Galois covers of a curve that come from unramified Galois extensions
of its function field. They are used for the Galois covers of `X_{K̄}` attached to the open
normal subgroups of the geometric fundamental group
(`Standard.exists_galoisCover_of_openNormalSubgroup`, A. Grothendieck, *SGA 1*, Exp. V,
Prop. 8.2).

Let `X`, `P` be smooth projective curves over a field `C` of characteristic zero, with function
fields `B ⊆ N`, where `N/B` is finite Galois. Let `r : P → X` be the morphism of models
(`exists_unique_model_hom`).
* `isFinite_etale_of_free`: if no element `g ≠ 1` of `Gal(N/B)` fixes a place of `N/C`, then `r`
  is finite and étale.
* `isIso_sigmaDesc_of_galois`: if `r` is finite and étale, the Galois group acts on `P` by the
  morphisms of models of its elements, and `P` is a torsor: `∐_g P → P ×_X P` is an isomorphism.
-/

noncomputable section

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Pointwise

variable {C B N : Type} [Field C] [Field B] [Field N] [Algebra C B] [Algebra C N] [Algebra B N]
  [IsScalarTower C B N]

/-- The automorphisms of `N/B` act on a model `P` of `N` over a model `X` of `B`: `σ` gives the
morphism of models `m σ : P → P`, `ηP ≫ m σ = Spec(σ) ≫ ηP` (`exists_unique_model_hom`). By
uniqueness, `m 1 = 𝟙`, `m (σ * τ) = m σ ≫ m τ`, and `m σ` is a morphism over `X`. -/
theorem exists_galoisAction_model (X P : SmoothProjCurve C) (ηX : SAV.spec C B ⟶ X.toOver)
    (hηX : Flat ηX.left ∧ Mono ηX.left) (ηP : SAV.spec C N ⟶ P.toOver)
    (hηP : Flat ηP.left ∧ Mono ηP.left) (r : P.toOver ⟶ X.toOver)
    (hr : ηP ≫ r = SAV.specMap (IsScalarTower.toAlgHom C B N) ≫ ηX) :
    ∃ m : Gal(N/B) → (P.toOver ⟶ P.toOver),
      (∀ σ, ηP ≫ m σ = SAV.specMap ((σ : N →ₐ[B] N).restrictScalars C) ≫ ηP) ∧ m 1 = 𝟙 _ ∧
        (∀ σ τ, m (σ * τ) = m σ ≫ m τ) ∧ ∀ σ, m σ ≫ r = r := by
  have hm (σ : Gal(N/B)) :=
    exists_unique_model_hom P P ηP hηP ηP hηP ((σ : N →ₐ[B] N).restrictScalars C)
  choose m hm hmu using hm
  have hru (f : P.toOver ⟶ X.toOver)
      (hf : ηP ≫ f = SAV.specMap (IsScalarTower.toAlgHom C B N) ≫ ηX) : f = r :=
    (exists_unique_model_hom P X ηP hηP ηX hηX (IsScalarTower.toAlgHom C B N)).unique hf hr
  refine ⟨m, hm, (hmu 1 (𝟙 _) ?_).symm, fun σ τ ↦ (hmu (σ * τ) _ ?_).symm, fun σ ↦ hru _ ?_⟩
  · beta_reduce
    rw [Category.comp_id, show ((1 : Gal(N/B)) : N →ₐ[B] N).restrictScalars C = AlgHom.id C N
      from AlgHom.ext fun _ ↦ rfl, SAV.specMap_id, Category.id_comp]
  · beta_reduce
    rw [← Category.assoc, hm σ, Category.assoc, hm τ, ← Category.assoc, ← SAV.specMap_comp]
    rfl
  · rw [← Category.assoc, hm σ, Category.assoc, hr, ← Category.assoc, ← SAV.specMap_comp]
    congr 2
    exact AlgHom.ext fun b ↦ σ.commutes b

/-- **Standard result.** An unramified Galois cover of curves is finite and étale (needs further
decomposition).

Let `X`, `P` be smooth projective curves over a field `C` of characteristic zero, with function
fields `B ⊆ N` (flat monomorphisms `ηX : Spec B → X`, `ηP : Spec N → P`), where `N/B` is finite
Galois, and let `r : P → X` be the morphism of models, `ηP ≫ r = Spec(B → N) ≫ ηX`. Suppose that
`N/B` is unramified with trivial residue field extensions at every place: an element of
`Gal(N/B)` that fixes a nontrivial valuation ring of `N` containing `C` is the identity. Then `r`
is finite and étale.

Sources: R. Hartshorne, *Algebraic Geometry*, Springer, 1977, Ch. II, Prop. 6.8 (a nonconstant
morphism of complete nonsingular curves is finite) and Ch. IV, §2 (`r` is étale at a closed point
`y` iff its ramification index `e_y` is `1`, in characteristic zero); J.-P. Serre, *Local Fields*,
Springer, 1979, Ch. I, §7: for Galois `N/B` the decomposition group of a place has order `e f`, so
it is trivial iff `e = f = 1`.

In this project: the finiteness is openai/math's
`OAI.NumericalDimensionOne.finite_of_proper_dominant_from_smooth_curve`. Over the affine charts of
`X` (integral closures of `C[t]` in `B`) the normalization in `N` is étale by
`PartI.etale_charts_of_free_action`, whose hypothesis is the one here; alternatively, at the
stalks, which are the valuation rings of the places (`SmoothProjCurve.exists_model_stalks`).
Searched this project, Mathlib, TauCeti, openai/math and `pi1`: `pi1` has the étale criterion
`AffOrbicurve.etale_iff_inertia` for its affine `t`-line charts, but nothing for a morphism of
projective curves. -/
theorem isFinite_etale_of_free [CharZero C] [FiniteDimensional B N] [IsGalois B N]
    (X P : SmoothProjCurve C) (ηX : SAV.spec C B ⟶ X.toOver) (hηX : Flat ηX.left ∧ Mono ηX.left)
    (ηP : SAV.spec C N ⟶ P.toOver) (hηP : Flat ηP.left ∧ Mono ηP.left) (r : P.toOver ⟶ X.toOver)
    (hr : ηP ≫ r = SAV.specMap (IsScalarTower.toAlgHom C B N) ≫ ηX)
    (hfree : ∀ V : ValuationSubring N, V ≠ ⊤ → (∀ c : C, algebraMap C N c ∈ V) →
      ∀ g : Gal(N/B), g • V = V → g = 1) :
    IsFinite r.left ∧ Etale r.left := by
  sorry

/-- **Standard result.** A Galois finite étale cover of curves is a torsor under its Galois group.

Let `X`, `P` be smooth projective curves over a field `C` of characteristic zero, with function
fields `B ⊆ N` (flat monomorphisms `ηX : Spec B → X`, `ηP : Spec N → P`), where `N/B` is finite
Galois, and let `r : P → X` be the morphism of models, `ηP ≫ r = Spec(B → N) ≫ ηX`, finite and
étale. Let `G` be in bijection `e` with `Gal(N/B)`, and let `a g : P → P` be morphisms over `X`
that are `Spec (e g)` at the generic point: `ηP ≫ a g = Spec(e g) ≫ ηP`. Then the action map
`∐_{g ∈ G} P → P ×_X P`, `x ↦ (a g x, x)` on the `g`-th summand, is an isomorphism.

Sources: A. Grothendieck, *SGA 1*, Exp. V, §2–§4 (Galois objects of the category of finite étale
covers), and the Stacks Project, Section 58.3 (Tag 0BMQ).

In this project: the action map is a morphism of finite étale `P`-schemes (through the second
projection), that is a morphism of `pi1`'s `FiniteEtale P`. Pullback along the generic point of
the connected scheme `P` reflects isomorphisms there (`pi1`, `Pi1/FundamentalGroup/Galois.lean`),
and at the generic point the action map is `galoisSigmaHom B N`
(`Standard/GaloisDescentHom.lean`), an isomorphism since `N ⊗_B N ≅ ∏_{Gal(N/B)} N`; the generic
fibre of `r` is `Spec N`. Searched this project, Mathlib, TauCeti, openai/math and `pi1`: Mathlib
and `pi1` have Galois objects of Galois categories, but not this form for schemes. -/
theorem isIso_sigmaDesc_of_galois [CharZero C] [FiniteDimensional B N] [IsGalois B N]
    (X P : SmoothProjCurve C) (ηX : SAV.spec C B ⟶ X.toOver) (hηX : Flat ηX.left ∧ Mono ηX.left)
    (ηP : SAV.spec C N ⟶ P.toOver) (hηP : Flat ηP.left ∧ Mono ηP.left) (r : P.toOver ⟶ X.toOver)
    (hr : ηP ≫ r = SAV.specMap (IsScalarTower.toAlgHom C B N) ≫ ηX) [IsFinite r.left]
    [Etale r.left] {G : Type} (e : G ≃ Gal(N/B)) (a : G → (P.toOver.left ⟶ P.toOver.left))
    (ha : ∀ g, a g ≫ r.left = r.left)
    (hηa : ∀ g, ηP.left ≫ a g = (SAV.specMap ((e g : N →ₐ[B] N).restrictScalars C)).left ≫
      ηP.left) :
    IsIso (Sigma.desc fun g ↦ pullback.lift (a g) (𝟙 _) (by rw [ha g, Category.id_comp]) :
      (∐ fun _ : G ↦ P.toOver.left) ⟶ pullback r.left r.left) := by
  sorry

end SectionConjecture.Standard
