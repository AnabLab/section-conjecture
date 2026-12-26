import SectionConjecture.Standard.RelativePicFunctor

/-!
# Line bundles over a limit come from a finite stage

A family of line bundles on `𝒳 ×_R T`, for `𝒳` of finite type over a noetherian ring `R`, comes
locally on `T` from a family parametrized by an `R`-algebra of finite type.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace SectionConjecture.RelPic

/-- **Standard result.** Noetherian approximation of line bundles: let `R` be a noetherian ring,
`𝒳` a separated `R`-scheme of finite type and `L` a family of line bundles on `𝒳 ×_R T` for an
`R`-scheme `T`. Every point `t ∈ T` has an open neighbourhood `U` with an `R`-morphism
`g : U → Spec A`, for an `R`-algebra `A` of finite type, and a family `L₀` on `𝒳 ×_R Spec A`
such that `L|_U ≅ g^* L₀`.

Take `U = Spec B` affine and write `B` as the directed union of its finitely generated
`R`-subalgebras `B_λ`. Then `𝒳 ×_R U = lim_λ 𝒳 ×_R Spec B_λ`, a limit of quasi-compact and
quasi-separated schemes with affine transition maps, and an invertible sheaf on the limit is the
pullback of an invertible sheaf at some stage: EGA IV₃, Théorème 8.5.2 (ii) and
Proposition 8.5.5; The Stacks Project, Lemma 32.10.3 (2) (Tag 0B8W).
Searched Mathlib and openai/math: neither descends modules or line bundles along limits of
schemes. -/
theorem exists_descent_finiteType {R : Type} [CommRing R] [IsNoetherianRing R]
    (𝒳 : SFT (Spec (.of R))) {T : Over (Spec (.of R))} (L : Lines 𝒳 T) (t : T.left) :
    ∃ (U : T.left.Opens) (_ : t ∈ U) (A : Type) (_ : CommRing A) (_ : Algebra R A)
      (_ : Algebra.FiniteType R A)
      (g : Over.mk (U.ι ≫ T.hom) ⟶ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))))
      (L₀ : Lines 𝒳 (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))))),
      specializeLine 𝒳 g L₀ =
        specializeLine 𝒳 (Over.homMk U.ι : Over.mk (U.ι ≫ T.hom) ⟶ T) L := by
  sorry

end SectionConjecture.RelPic
