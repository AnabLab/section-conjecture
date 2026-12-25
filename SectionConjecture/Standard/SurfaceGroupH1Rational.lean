import SectionConjecture.PartI.GeomKernelFinite
import SectionConjecture.Standard.PermutationModule
import SectionConjecture.Standard.SurfaceGroupH1RationalCocycles

/-!
# The rational `H¹` of a pro-`p` surface group

`H¹(SurfaceProP p g, ℚ_p)` has dimension `2g` (`finrank_H1_rat_surfaceProP`). The draft uses this
for the geometric part `Δ_U` of an open subgroup `U` of the local group `Π_v`, a pro-`p` surface
group of genus `g_U = 1 + (g − 1)[Δ : Δ_U]`, whose `H¹(Δ_U, ℚ_p(1)) ≅ V_p J` has dimension `2 g_U`
(draft §5, splitglobal.tex l.340 and l.348–351).
-/

namespace SectionConjecture.Standard

/-- **Standard result.** The pro-`p` surface group of genus `g`,
`⟨x₁, …, x_{2g} ∣ (x₁, x₂) ⋯ (x_{2g-1}, x_{2g})⟩` (`SurfaceProP p g`), has rational first
cohomology of dimension `2g`: `H¹(SurfaceProP p g, ℚ_p)`, with trivial action, is the space of
continuous homomorphisms to `ℚ_p`. The image of a continuous homomorphism from a compact group to
`ℚ_p` is a compact subgroup, so lies in some `p^{-m} ℤ_p`, a pro-`p` group; hence these
homomorphisms are determined freely by the images of the `2g` generators, the relator being a
product of commutators. Equivalently, the abelianization of the pro-`p` completion of the surface
group is `ℤ_p^{2g}`. J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed.,
Springer, 2008, Ch. I, §2 (`H¹` with trivial coefficients is `Hom`) and Ch. III, §9 (Demuškin
groups; for `g ≥ 1` the pro-`p` surface group is the Demuškin group with `q = 0` on `2g`
generators); J. P. Labute, *Classification of Demushkin groups*, Canad. J. Math. 19 (1967),
106–132.

Searched Mathlib, TauCeti and openai/math for a Lean proof. TauCeti identifies `H¹(G, 𝔽_p)` of a
pro-`p` group with the dual of its Frattini quotient (`TauCeti.h1EquivFrattiniQuotientDual`), and
has the abelianization of free pro-`p` groups (`Profinite/Free/Abelianization.lean`), but nothing
on `ℚ_p`-coefficients or on surface groups. The project has the integral `H²` of `Δ`
(`SectionConjecture.exists_H2_equiv`). This needs further decomposition. -/
theorem finrank_H1_rat_surfaceProP (p g : ℕ) [Fact p.Prime] :
    Module.finrank ℚ_[p]
      (continuousCohomology 1 (trivialRep ℚ_[p] ℚ_[p] (SurfaceProP p g))) = 2 * g := by
  rw [(SurfaceH1Rat.continuousCohomologyOneEquivFun (p := p) (g := g)).finrank_eq,
    Module.finrank_fin_fun]

end SectionConjecture.Standard
