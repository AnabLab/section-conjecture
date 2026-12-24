import SectionConjecture.Standard.GaloisDescentHom

/-!
# Galois descent of morphisms along an infinite Galois extension

Draft §5, splitglobal.tex l.15–20: "The unique pointed geometric isomorphism of the covers thus
descends." Over a field `k` (in the draft a completion `K_w`), the isomorphism is first built
over an algebraic closure `k̄`, an infinite Galois extension of `k`.
`existsUnique_galoisDescent_hom` (`Standard/GaloisDescentHom.lean`) descends along finite Galois
extensions; this file states the extension to infinite ones, for morphisms of schemes of finite
presentation.
-/

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory Limits

variable {K L : Type} [Field K] [Field L] [Algebra K L]

/-- **Standard result.** Galois descent of morphisms along a Galois extension `L/K`, possibly
infinite: let `X`, `Y` be schemes over `K`, with `X` quasi-compact and quasi-separated and `Y`
locally of finite presentation over `K`. A morphism `f : X_L → Y_L` over `L` that commutes with
the automorphisms `galoisConj σ = id × Spec σ` for all `σ ∈ Gal(L/K)` is the base change of a
morphism `X → Y` over `K`. (It is unique, since `X_L → X` is an epimorphism.)

Proof. Write `L` as the directed union of its finite Galois subextensions `L_λ`. Then
`Spec L = lim Spec L_λ` with affine transition maps, `X_L = lim X_{L_λ}`, and since `X` is
quasi-compact and quasi-separated and `Y` is locally of finite presentation,
`Hom_L(X_L, Y_L) = colim_λ Hom_{L_λ}(X_{L_λ}, Y_{L_λ})` (A. Grothendieck, EGA IV₃, Théorème
8.8.2 (i); Stacks Project, Tag 01ZC). So `f` is the base change of some `f_λ : X_{L_λ} → Y_{L_λ}`.
Every `σ ∈ Gal(L_λ/K)` extends to `Gal(L/K)` because `L/K` is normal, so the conjugate of `f_λ` by
`σ` and `f_λ` have the same base change to `L`. As `X_L → X_{L_λ}` is faithfully flat and
quasi-compact, hence an epimorphism, they are equal. Then `f_λ` descends to `K` by Galois descent
along the finite Galois extension `L_λ/K` (`existsUnique_galoisDescent_hom`; SGA 1, Exposé VIII,
§5; S. Bosch, W. Lütkebohmert and M. Raynaud, *Néron Models*, Springer, 1990, §6.2, Example B).

Searched for a Lean proof in Mathlib (`AlgebraicGeometry.AffineTransitionLimit`,
`AlgebraicGeometry.Sites.Fpqc`), openai/math and TauCeti. Mathlib has all of Tag 01ZC in this
setting: `Scheme.preservesColimit_yoneda` says that `Hom_S(lim D_i, X) = colim Hom_S(D_i, X)` for
a cofiltered diagram of qcqs `S`-schemes `D_i` with affine transition maps and `X` locally of
finite presentation over `S`. TauCeti has the affine case of Galois descent along a possibly
infinite Galois extension: `AlgHom.galoisDescend` (`TauCeti.Algebra.TensorProduct.Galois`)
descends an `L`-algebra map `L ⊗ A → L ⊗ B` that commutes with the Galois action. Neither gives
the statement for schemes: the description of `X_L` as the limit of the `X_{L_λ}` and the descent
of `f_λ` along `L_λ/K` still have to be combined as above. -/
theorem exists_galoisDescent_hom_of_isGalois [IsGalois K L] (X Y : Over (Spec (.of K)))
    [QuasiCompact X.hom] [QuasiSeparated X.hom] [LocallyOfFinitePresentation Y.hom]
    (f : baseChangeField L X ⟶ baseChangeField L Y)
    (hf : ∀ σ : L ≃ₐ[K] L, galoisConj X σ ≫ f.left = f.left ≫ galoisConj Y σ) :
    ∃ g : X ⟶ Y, (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).map g = f := by
  sorry

end SectionConjecture.Standard
