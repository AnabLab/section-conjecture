import SectionConjecture.Inputs.Classical
import SectionConjecture.PartI.MarkedTests
import SectionConjecture.Standard.ResiduePlaceConjugate

/-!
# A local point is determined by its geometrically abelian section

For the descent of the marks in draft Lemma 8.2 (`lem:graph`, cutjoint.tex l.163–167: "This gives
a point over that completion of `F`, with the indicated section after restriction"). Let `FE` be
the function field of a curve of positive genus over a number field `E`, and `w` a finite place
of `E`. A residue map `r` on a valuation subring `W` of `Ω_{FE}` containing `Ē`, with maximal
domain, restricts on `FE` to a point of the curve over the algebraic closure `Ē_w`. If `r` is
equivariant over an open subgroup `V` of `G_{E_w}` through decomposition elements, its point is
defined over the fixed field `L` of `V`, and these elements give its section over `L`.

`eq_of_mod_commutator_of_openSubgroup`: two such points with the same section over `L`, modulo
the closed commutator subgroup of the geometric kernel, are equal.
-/

noncomputable section

namespace SectionConjecture.PartI

open IsDedekindDomain ValuationSubring
open scoped _root_.NumberField

variable {E FE : Type} [Field E] [NumberField E] [Field FE] [Algebra E FE]

/-- **Two local points with the same geometrically abelian section are equal** (draft Lemma 8.2,
`lem:graph`, cutjoint.tex l.163–167: the marks give "a point over that completion of `F`, with
the indicated section after restriction"; the route of
`exists_decomposition_lift_of_openSubgroup`). Let `FE/E` be a curve
function field of positive genus and `w` a finite place of `E`. Let `r` on `W` and `s` on `Z` be
residue maps, with maximal domains, from valuation subrings of `Ω_{FE}` containing `Ē` to
`Ē_w`, agreeing on `Ē`. Let `V` be an open subgroup of `G_{E_w}`, and suppose that for every
`g ∈ V` some elements `σ`, `τ` of the decomposition groups of `W` and `Z` act through `r` and `s`
as `g` does and agree in `π₁` modulo `closure ⁅Δ, Δ⁆`. Then `r` and `s` agree on `FE`: every
`y ∈ FE ∩ W` lies in `Z`, with `r y = s y`.

Proof sketch. Let `L ⊆ Ē_w` be the fixed field of `V`, finite over `E_w`. On `FE` the maps `r`
and `s` are points `x` and `x'` of the curve over `L`, and `σ`, `τ` give their sections over `L`.
Since these agree modulo `closure ⁅Δ, Δ⁆`, the Kummer class of `[x] - [x']` in
`H¹(L, T̂ J) = H¹(L, Δ / closure ⁅Δ, Δ⁆)` vanishes, as in
`PointKummer.eq_reduce_of_mod_commutator`. The Kummer map of `J(L)` is injective, since `J(L)`
has no nonzero element divisible by every integer (`AV.Local.eq_zero_of_forall_nsmul_local`;
A. Mattuck, *Abelian varieties over p-adic ground fields*, Ann. of Math. 62 (1955), 92–119). So
`[x] = [x']` in `J(L)`, and `x = x'` because the Abel–Jacobi map is injective in positive genus.
Two residue maps with maximal domain giving the same point agree on `FE`, also when the point is
generic (`W ∩ FE = FE`).

This needs further decomposition. -/
theorem eq_of_mod_commutator_of_openSubgroup (ci : ClassicalInputs)
    (hFE : IsCurveFunctionField E FE) (hg : 1 ≤ genus E FE) (w : HeightOneSpectrum (𝓞 E))
    {W Z : ValuationSubring (Ω FE)} [Algebra E W] [IsScalarTower E W (Ω FE)]
    [Algebra E Z] [IsScalarTower E Z (Ω FE)]
    (r : W →ₐ[E] AlgebraicClosure (SAV.Place.finite w).Completion)
    (s : Z →ₐ[E] AlgebraicClosure (SAV.Place.finite w).Completion)
    (cW : Kbar E FE →ₐ[E] W) (cZ : Kbar E FE →ₐ[E] Z)
    (hcW : ∀ x, (cW x : Ω FE) = x) (hcZ : ∀ x, (cZ x : Ω FE) = x)
    (hconst : ∀ x, r (cW x) = s (cZ x))
    (hmaxW : ∀ z : W, r z ≠ 0 → (z : Ω FE)⁻¹ ∈ W)
    (hmaxZ : ∀ z : Z, s z ≠ 0 → (z : Ω FE)⁻¹ ∈ Z)
    (V : OpenSubgroup (SAV.GK (SAV.Place.finite w).Completion))
    (hV : ∀ g ∈ V, ∃ (σ : decompositionSubgroup FE W) (τ : decompositionSubgroup FE Z),
      ((σ.val * τ.val⁻¹ : Gal(Ω FE / FE)) : Pi1 E FE) ∈
        (⁅(pi1Res E FE).ker, (pi1Res E FE).ker⁆ : Subgroup (Pi1 E FE)).topologicalClosure ∧
      (∀ z : W, r (σ • z) = g (r z)) ∧ ∀ z : Z, s (τ • z) = g (s z))
    (y : FE) (hyW : algebraMap FE (Ω FE) y ∈ W) :
    ∃ hyZ : algebraMap FE (Ω FE) y ∈ Z, r ⟨_, hyW⟩ = s ⟨_, hyZ⟩ := by
  sorry

end SectionConjecture.PartI
