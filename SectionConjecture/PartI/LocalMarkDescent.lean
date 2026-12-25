import SectionConjecture.Inputs.Classical
import SectionConjecture.PartI.MarkedGraphs
import SectionConjecture.PartI.MarkedTests

/-!
# Local descent of the marks

Draft Lemma 8.2 (`lem:graph`, cutjoint.tex l.163–168): "The marked points descend as well. For
each permitted place of `F` the marks over `L` are equivariant under `Gal(L/F)` by construction
of `H`. This gives a point over that completion of `F`, with the indicated section after
restriction. Equality of local sections descends by the same centralizer argument."

Let `FE` be the function field of a curve over a number field `E`, with a geometrically abelian
section `fE`, and let `w` be a finite place of `E`. Consider a residue map `r` on a valuation
subring `W` of `Ω_{FE}` that is the chosen embedding `Ē → Ē_w` on the constants and is
equivariant over an open subgroup of `G_{E_w}`, through decomposition elements representing `fE`
modulo the closed commutator subgroup of the geometric kernel. This is what a mark of the original
section gives after the descent. We state that `r` is then equivariant under all of `G_{E_w}`
(its point is defined over `E_w`), and that the local section of a mark that agrees with `fE` over
an open subgroup agrees with it over all of `G_{E_w}`.

The draft gets the equivariance from the construction of `H`. In Lean the group
`markGraphSubgroup` only sees odd primes, so we argue through the injectivity of the local Kummer
map instead. Neither statement depends on the residue characteristic: both hold over `2`.
-/

noncomputable section

namespace SectionConjecture.PartI

open IsDedekindDomain
open scoped _root_.NumberField

attribute [local instance] MarkedPlace.alg MarkedPlace.tower

variable {E FE : Type} [Field E] [NumberField E] [Field FE] [Algebra E FE]

/-- **The point of a descended mark is defined over the completion** (draft Lemma 8.2,
`lem:graph`, cutjoint.tex l.163–167: the marks "are equivariant under `Gal(L/F)` … This gives a
point over that completion of `F`, with the indicated section after restriction"). Let `r` be a
residue map, with maximal domain, on a valuation subring `W` of `Ω_{FE}` containing the algebraic
constants `Ē`. Suppose that on the constants `r` is the chosen embedding `Ē → Ē_w` through `φE`,
and that it is equivariant over an open subgroup `U` of `G_{E_w}`, through elements of the
decomposition group of `W` that represent `fE` modulo `closure ⁅Δ, Δ⁆`. Then `r` is equivariant
under every `g ∈ G_{E_w}`: some element of the decomposition group of `W` acts through `r` as `g`
does.

The draft deduces the equivariance from the construction of `H`, but `IsMarkGraph` only sees odd
primes. The argument below works at every finite place, also over `2`.

Proof sketch. On `W ∩ FE`, `r` is a point `x` of the curve over the fixed field `L` of an open
normal subgroup `N ≤ U`; `L` is finite and Galois over `E_w`. For `γ ∈ G_{E_w}`, let `σ`
represent `fE` at the inverse of the restriction of `γ`. Then `z ↦ γ (r (σ z))` on `σ⁻¹ W` is a
residue map of the same kind, at the point `γ x`, whose decomposition elements over `N` are the
conjugates by `σ`. These represent `fE` too, since `fE` is multiplicative modulo
`closure ⁅Δ, Δ⁆`. So `x` and `γ x` have the same abelian point section over `L`, and the Kummer
class of `[x] - [γ x] ∈ J(L)` vanishes. The Kummer map of `J(L)` is injective, since `J(L)` has no
nonzero element divisible by every integer (`AV.Local.eq_zero_of_forall_nsmul_local`; Mattuck,
*Abelian varieties over p-adic ground fields*, Ann. of Math. 62 (1955)), and the Abel–Jacobi map
is injective in positive genus. So `γ x = x`: the point is defined over `E_w`. Then `r` and
`g ∘ r` are residue maps at the same point, and the decomposition group of `W` acts transitively
on those (Bourbaki, *Commutative Algebra*, Ch. V, §2, no. 2, Thm. 2).

This needs further decomposition. -/
theorem exists_decomposition_lift_of_openSubgroup (ci : ClassicalInputs)
    (hFE : IsCurveFunctionField E FE) (hg : 2 ≤ genus E FE)
    {fE : GK E FE → Pi1 E FE} (hres : ∀ g, pi1Res E FE (fE g) = g)
    (hab : ∀ g h, fE (g * h) * (fE g * fE h)⁻¹ ∈
      (⁅(pi1Res E FE).ker, (pi1Res E FE).ker⁆ : Subgroup (Pi1 E FE)).topologicalClosure)
    (φE : AlgebraicClosure E ≃ₐ[E] Kbar E FE) (w : HeightOneSpectrum (𝓞 E))
    (W : ValuationSubring (Ω FE)) [Algebra E W] [IsScalarTower E W (Ω FE)]
    (r : W →ₐ[E] AlgebraicClosure (SAV.Place.finite w).Completion)
    (c : Kbar E FE →ₐ[E] W) (hc : ∀ x, (c x : Ω FE) = x)
    (hon : ∀ x, r (c (φE x)) = ((SAV.Place.finite w).lift E).top x)
    (hmax : ∀ z : W, r z ≠ 0 → (z : Ω FE)⁻¹ ∈ W)
    (U : OpenSubgroup (SAV.GK (SAV.Place.finite w).Completion))
    (hU : ∀ g ∈ U, ∃ τ : ValuationSubring.decompositionSubgroup FE W,
      (τ.val : Pi1 E FE) * (fE (φE.autCongr (((SAV.Place.finite w).lift E).res g)))⁻¹ ∈
        (⁅(pi1Res E FE).ker, (pi1Res E FE).ker⁆ : Subgroup (Pi1 E FE)).topologicalClosure ∧
      ∀ z : W, r (τ • z) = g (r z))
    (g : SAV.GK (SAV.Place.finite w).Completion) :
    ∃ τ : ValuationSubring.decompositionSubgroup FE W, ∀ z : W, r (τ • z) = g (r z) := by
  sorry

/-- **Equality of local sections descends** (draft Lemma 8.2, `lem:graph`, cutjoint.tex
l.167–168: "Equality of local sections descends by the same centralizer argument"; l.141–144: the
geometric centralizer of an abelian section "is zero over … a finite extension of a local field,
by finiteness of rational torsion"). Let `Z` be a mark, with maximal domain, at a finite place `w`
of `E` for a section `s`. Suppose that `s` and `fE` agree modulo `closure ⁅Δ, Δ⁆` on the image of
an open subgroup `U` of `G_{E_w}`. Then they agree modulo `closure ⁅Δ, Δ⁆` on the image of all of
`G_{E_w}`.

Proof sketch. As `Z` has maximal domain, two elements of the decomposition group of `Z.W` that
act alike through `Z.r` differ by an element of the inertia group of a place of `Ω_{FE}` over a
place of `FE/E`, or are equal if `Z.W = Ω_{FE}`. So they are equal in `π₁`. Hence `s` is
multiplicative on the image of `G_{E_w}`, and by `Z.on_constants` it lies over the restriction to
`Ē`. For `g ∈ G_{E_w}`, the geometric element `a = fE(g)⁻¹ s(g)` then commutes modulo
`closure ⁅Δ, Δ⁆` with `fE(h)` for every `h` in the open subgroup `U ∩ g⁻¹ U g`, as in
`conj_eq_of_conj_on_normal`. The geometric kernel modulo `closure ⁅Δ, Δ⁆` is the Tate module
`T̂ J` of the Jacobian, on which `fE(h)` acts through `h`. Moreover `(T̂ J)^{G_M} = 0` for every
finite extension `M` of `E_w`, since `J(M)` has finite torsion (compare
`eq_zero_of_compatible_tower_completion`). So `a ∈ closure ⁅Δ, Δ⁆`. Nothing depends on
the residue characteristic.

This needs further decomposition. -/
theorem _root_.SectionConjecture.MarkedPlace.mul_inv_mem_of_openSubgroup (ci : ClassicalInputs)
    (hFE : IsCurveFunctionField E FE) (hg : 2 ≤ genus E FE)
    {fE : GK E FE → Pi1 E FE} (hres : ∀ g, pi1Res E FE (fE g) = g)
    (hab : ∀ g h, fE (g * h) * (fE g * fE h)⁻¹ ∈
      (⁅(pi1Res E FE).ker, (pi1Res E FE).ker⁆ : Subgroup (Pi1 E FE)).topologicalClosure)
    {φE : AlgebraicClosure E ≃ₐ[E] Kbar E FE} {s : GK E FE → Pi1 E FE}
    {w : HeightOneSpectrum (𝓞 E)} (Z : MarkedPlace φE s (SAV.Place.finite w))
    (hZ : Z.HasMaximalDomain) (U : OpenSubgroup (SAV.GK (SAV.Place.finite w).Completion))
    (hU : ∀ g ∈ U, s (φE.autCongr (((SAV.Place.finite w).lift E).res g)) *
        (fE (φE.autCongr (((SAV.Place.finite w).lift E).res g)))⁻¹ ∈
      (⁅(pi1Res E FE).ker, (pi1Res E FE).ker⁆ : Subgroup (Pi1 E FE)).topologicalClosure)
    (g : SAV.GK (SAV.Place.finite w).Completion) :
    s (φE.autCongr (((SAV.Place.finite w).lift E).res g)) *
        (fE (φE.autCongr (((SAV.Place.finite w).lift E).res g)))⁻¹ ∈
      (⁅(pi1Res E FE).ker, (pi1Res E FE).ker⁆ : Subgroup (Pi1 E FE)).topologicalClosure := by
  sorry

end SectionConjecture.PartI
