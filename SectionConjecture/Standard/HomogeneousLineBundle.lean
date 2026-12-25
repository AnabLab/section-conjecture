import SectionConjecture.AbelianVarieties.PoincareParameter

/-!
# Homogeneous line bundles on abelian varieties are algebraically trivial

On an abelian variety over an algebraically closed field, a homogeneous (translation-invariant)
line bundle is algebraically trivial (van der Geer–Moonen, *Abelian varieties*, (7.21)–(7.22);
Mumford, *Abelian varieties*, §8, Theorem 1).

* `neutral_of_isHomogeneousPicardClass_of_isAlgClosed`: the abelian variety is the base change
  `G_K` of an abelian variety `G` over `k` to an algebraically closed field `K`.
-/

open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.FunctionFieldBSD
open OAI.AlgebraicGeometry.Picard.Homomorphisms.UnbundledHomogeneous.Construction

namespace SectionConjecture.Standard

/-- **Standard result.** On an abelian variety over an algebraically closed field, a
homogeneous (translation-invariant) line bundle is algebraically trivial. Let `X` be an abelian
variety over an algebraically closed field, `L` an ample line bundle on `X` and `M` a line
bundle with `φ_M = 0`. Then `M ≅ t_x^*L ⊗ L⁻¹` for a point `x ∈ X` (van der Geer–Moonen,
*Abelian varieties*, Proposition (7.21), which follows Mumford, *Abelian varieties*, §8,
Theorem 1), hence `Pic⁰_{X/k} = Ker(φ)` (ibid., Corollary (7.22)). The class `t_x^*L ⊗ L⁻¹` is
algebraically trivial: it is the fibre at `x` of the family `m^*L ⊗ p₁^*L⁻¹` on `X × X`, whose
parameter space `X` is connected and whose fibre at `0` is trivial.

Here the abelian variety is `G_K`, the base change of an abelian variety `G` over `k` along
`i : Spec K → Spec k`, and `c` is a line bundle on it, a class on `G ×_k Spec K`. Moved to
`Spec K ×_k G` by `tensorSwap`, the class of `c` is homogeneous: for every scheme `U` over
`Spec K` and every `a : U → G`, its pullback to `U ×_k G` and the translate of that pullback by
`a` have the same image in the relative Picard sheaf of `G`. For `U = Spec K` this gives
`t_a^*c ≅ c` for every `a ∈ G(K)`, because fppf sheafification changes nothing at `Spec K`
(`fppf_toSheafify_bijective_at_algClosed`), so `φ_c = 0`. Since `G` is projective
(`hG.projective`), `G_K` has an ample line bundle. The conclusion `PicCore.Neutral G.alg c` says
that `c` is algebraically trivial on `G_K` (`PicCore.neutral_field_iff`). In dimension `0`,
`Pic(G_K) = 0`.

Searched Mathlib, TauCeti and openai/math for `AlgTrivial`, `Neutral`, `homogeneous`,
`translation`, `Pic0` and `ampleDifference`. openai/math proves Proposition (7.21) in every
characteristic for its abelian schemes `HilbertConstruction.Abelian.Schemes.AbelianScheme g`
over an algebraically closed field:
`AmpleDifferenceSurjectivity.Theta.Geometric.algebraic_ampleDifference_realizes_homogeneous_line`
(`AbelianModuli/HilbertConstruction/AmpleDifferenceSurjectivity.lean`). Its conclusion is a
point `a` at which the rigidified difference family `m^*L ⊗ p₁^*L⁻¹ ⊗ p₂^*L⁻¹` of `L` has the
class of `N` in the relative Picard sheaf, not algebraic triviality in the sense of `PicCore`.
No file of openai/math relates those abelian schemes to `AGp`. This needs further
decomposition: present `G_K` as such an abelian scheme with an ample line bundle, apply that
theorem, and show that the difference family on `G_K × G_K`, over the connected `G_K` and
trivial at `0`, makes the resulting class algebraically trivial. -/
theorem neutral_of_isHomogeneousPicardClass_of_isAlgClosed {k K : Type} [Field k] [Field K]
    [IsAlgClosed K] {G : AGp (Sp k)} (hG : G.AbVar) (i : Sp K ⟶ Sp k)
    (c : PicCore.Lines G.alg (Over.mk i))
    (hc : UnbundledPicard.IsHomogeneousPicardClass G.over (Over.mk i)
      (AV.Bridge.picClass ((AV.Bridge.tensorSwap G (Over.mk i)).picMap c))) :
    PicCore.Neutral G.alg c := by
  sorry

end SectionConjecture.Standard
