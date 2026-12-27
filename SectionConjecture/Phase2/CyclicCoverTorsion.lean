import Mathlib.NumberTheory.Padics.PadicNumbers
import SectionConjecture.Curves.Pi1

/-!
# A torsion function of slope one on a node annulus

The step of §5 of *The p-adic section conjecture* (6 October 2026), proof of
`prop:arbitrary-roots`, which uses the Jacobian of the cyclic cover
`z ^ ℓ = t (t - 1) / (t - α)` and its uniformization, in terms of the function field.
-/

namespace SectionConjecture.Phase2

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
  [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] (F : Type) [Field F] [Algebra k F]

local notation "K₀" => IntermediateField.adjoin F (Kbar k F : Set (Ω F))

/-- **A torsion function of slope one on a node annulus**, *The p-adic section conjecture*
(6 October 2026), §5, proof of `prop:arbitrary-roots` (`05-arbitrary-roots.tex`, lines 75–158 and
185–198), with `lem:division-roots` (lines 16–51) and `lem:annular-unit` of §4.

Let `Z` be the smooth projective curve `z ^ ℓ = t (t - 1) / (t - α)` over `k̄`, with `|α| < 1`,
and `η ^ ℓ = -1`. The inverse image of the annulus `|α| < |t| < 1` in `Z` consists of `ℓ` copies
of it, and `|z - η| < 1` defines one of them, `A`. There is a rational function `g` on `Z`
whose divisor is a multiple of `m`, without zeros and poles on `A`, and with `|g| = |c t|` on `A`
for a constant `c`. The first condition is stated by the values at the horizontal
valuations, and the last one at all rank-one points of `A`. So `g ^ (1 / m)` generates an étale
cover of `Z`, and the slope of `g` along `A` is one.

*Proof in the preprint.* The curve `Z` has a stable model with two rational components
which meet in `ℓ ≥ 3` nodes, and `A = A_j` is the annulus of one of them. Its Jacobian `J` is
totally degenerate, `q : 𝕋 → J` is its uniformization, and the Abel–Jacobi map lifts to
`A_j → 𝕋`. The character of the cycle `e_j - e_j'` of the skeleton gives an analytic
unit `u` on `A_j` of slope one, that is `|u| = |c' t|` (lines 118–158). By `lem:division-roots`
`u` has an analytic `m`-th root on the inverse image of `A_j` in `Z' = Z ×_{J, [m]} J`
(lines 185–192).

*Descent to a function on `Z`.* The cover `Z' → Z` is a torsor under `J[m]`. Let `H ⊆ J[m]` be the
stabilizer of a connected component `B` of the inverse image of `A_j`. The group `H` acts on the
`m`-th root of `u` on `B` by a character `H → μ_m`, which extends to a character `ψ` of `J[m]`,
since `J[m]` is killed by `m`. The pushout of `Z'` by `ψ` is a `μ_m`-torsor on `Z`, given by the
`m`-th roots of a function `g` with divisor in `m Div(Z)`. Its restriction to `A_j` is the torsor
of the `m`-th roots of `u`, so `g = u v ^ m` with `v` meromorphic on `A_j` with finitely many
zeros and poles. Multiply `g` by the `m`-th power of a rational function of `t` to remove these
zeros and poles, and then by a power of `t ^ m` to make the slope of `v` zero
(`lem:annular-unit`). Then `|v|` is constant on `A_j`, so `g` has the required properties, and the
constant can be taken in `k̄`, as `k̄` and its completion have the same values.

No analytic function or norm on an algebra occurs in the statement. The remaining steps of the
proposition, from `g` to the root of the coordinate, are proved in `NodeAnnulus`,
`NodeAnnulusPoints`, `NodeAnnulusLaurent`, `NodeAnnulusUnit` and `NodeAnnulusPatching`.

This needs further decomposition. -/
theorem exists_torsion_function_on_node_annulus [CharZero k]
    (hF : IsCurveFunctionField k F) (W : ValuationSubring (Ω F))
    (hW : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W)
    (hp : (p : Ω F)⁻¹ ∉ W) (hr : IsCoatom W) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (ho : Odd ℓ) (hne : ℓ ≠ p) (t : K₀) (ht : (t : Ω F) ∉ Kbar k F)
    (m : ℕ) (hm : 0 < m) (α : Kbar k F) (hα : α ≠ 0) (hα1 : W.valuation (α : Ω F) < 1)
    (z : Ω F) (hz : z ^ ℓ = (t : Ω F) * ((t : Ω F) - 1) / ((t : Ω F) - α))
    (η : Kbar k F) (hη : η ^ ℓ = -1) :
    let K := IntermediateField.adjoin (Kbar k F) {(t : Ω F)}
    ∃ g ∈ IntermediateField.adjoin K {z}, ∃ c : Kbar k F, c ≠ 0 ∧
      -- the divisor of `g` is a multiple of `m`
      (∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
        ∃ b ∈ IntermediateField.adjoin K {z}, V.valuation g = V.valuation b ^ m) ∧
      -- `g` has no zeros and poles at the points `(β, ζ)` of the annulus
      (∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P → ∀ β ζ : Kbar k F,
        V.valuation ((t : Ω F) - β) < 1 → V.valuation (z - ζ) < 1 →
        W.valuation (α : Ω F) < W.valuation (β : Ω F) → W.valuation (β : Ω F) < 1 →
        W.valuation ((ζ : Ω F) - η) < 1 → V.valuation g = 1) ∧
      -- `|g| = |c t|` on the annulus
      ∀ V : ValuationSubring (Ω F), IsCoatom V →
        (∀ a : Kbar k F, (a : Ω F) ∈ V ↔ (a : Ω F) ∈ W) →
        V.valuation (α : Ω F) < V.valuation (t : Ω F) → V.valuation (t : Ω F) < 1 →
        V.valuation (z - η) < 1 →
          V.valuation g = V.valuation (c : Ω F) * V.valuation (t : Ω F) := by
  sorry

end SectionConjecture.Phase2
