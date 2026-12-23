import SectionConjecture.AbelianVarieties.NeronTate
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.NumberTheory.Padics.Complex

/-!
# The quadratic part of the Néron–Tate height

Let `F ⊆ ℂ_[p]` be a number field, `A` an abelian variety over `F` and `s` finitely many
sections generating a line bundle `L` on `A`, so that `h = AV.weilHeight s` is a Weil
height for `L` on the algebraic points `A(F̄)`, `F̄ = algebraicClosure F ℂ_[p]`. Néron and
Tate: the limit `q(P) = lim h(2ⁿ P) / 4ⁿ` exists, `q` is a quadratic form, and
`2 q = h + h ∘ [-1] + O(1)`. Indeed `ĥ_L = q + ℓ` with `ℓ` linear, and
`q = ĥ_M / 2` for the symmetric bundle `M = L ⊗ [-1]^* L`, whose Néron–Tate height is
`h_M + O(1) = h + h ∘ [-1] + O(1)`.

These are standard results, but openai/math proves what they need, so this project has to
derive them and may not assume them (see "How to prove them" below). References:

* Hindry–Silverman, *Diophantine Geometry*, Theorem B.5.1 (existence of `ĥ_L` by Tate's
  limit, `ĥ_L = h_L + O(1)`, quadratic for symmetric and linear for antisymmetric `L`) and
  Proposition B.5.3; the decomposition of a general `L` into symmetric and antisymmetric
  parts is in §B.5 (`L^2 ≅ (L ⊗ [-1]^* L) ⊗ (L ⊗ [-1]^* L⁻¹)`).
* Bombieri–Gubler, *Heights in Diophantine Geometry*, Chapter 9 (§9.2, Néron–Tate heights;
  §9.3, the Néron–Tate pairing).
* Lang, *Fundamentals of Diophantine Geometry*, Chapter 5.

## How to prove them

openai/math constructs canonical heights for symmetric line bundles on abelian varieties over
`Q̄` in `OAI.NumberTheory.Transcendence.Exponential.Heights`:

* `Canonical.convergence`: Tate's limit exists; `Canonical.error`: `|h_L - ĥ_L| ≤ C`;
* `HeightSpec`: `nt_iso`, `nt_mul`, `nt_pull` (functoriality) and `nt_nsmul`.

Their hypothesis `Square` holds unconditionally, by `Square.assembled` in
`OAI.NumberTheory.Transcendence.Proofs.ExponentialIndependence`. All of this uses the standard
axioms only.

1. Apply it to the symmetric bundle `M = L ⊗ [-1]^* L`, with the products of the sections `s`
   and `[-1]^* s` as presentation. Its Weil height is `h + h ∘ [-1]` up to a bounded function.
2. For the parallelogram law, compare `m^* M ⊗ d^* M` with `(p₁^* M ⊗ p₂^* M)²` on `A × A`,
   where `m` is the sum and `d` the difference. Both are symmetric with the same Hermitian
   form, so the squares are isomorphic (`LineTheory.iso_of_herm_zero`,
   `LineTheory.assembled`).
3. For Tate's limit of `h` itself, the antisymmetric part `L ⊗ ([-1]^* L)⁻¹` has a height that
   is additive up to a bounded function (compare `Heights.NearAdd`), so it doesn't contribute
   to the limit after division by `4ⁿ`.

`LogBound.model` and `LogBound.points` translate from `SAV.AbVar` to the group schemes used
there. One still has to pass from `F ⊆ ℂ_[p]` to `qbar ⊆ ℂ`: choose an isomorphism of the
algebraic closures; `Arith.projectiveHeight` doesn't depend on it.

A second source is `OAI.NumberTheory.ShaAV.Metric.Height` (`SAV.AV.height`,
`height_parallelogram`, `abs_height_sub`), for one standard projective embedding.
-/

open CategoryTheory AlgebraicGeometry SAV OAI.NumberTheory.Transcendence Filter

namespace SectionConjecture.Standard

variable {p : ℕ} [Fact p.Prime] {F : IntermediateField ℚ ℂ_[p]} [FiniteDimensional ℚ F]
variable (A : AbVar F) {σ : Type} [Finite σ] {L : A.sch.left.Line} {s : σ → A.sch.left.Raw}

local notation "F̄" => algebraicClosure F ℂ_[p]

/-- Néron–Tate: Tate's limit `lim h(2ⁿ P) / 4ⁿ` exists at every
algebraic point. See the module docstring for references
and a proof from openai/math. -/
theorem tendsto_neronTate (hs : L.Generates s) (y : A.Point F̄) :
    Tendsto (fun n : ℕ => AV.weilHeight s ((2 ^ n : ℕ) • A.map F̄.val y) / 4 ^ n) atTop
      (nhds (AV.neronTate s (A.map F̄.val y))) := by
  sorry

/-- Néron–Tate: the quadratic part `q` is a quadratic form on the
algebraic points, so it satisfies the parallelogram law. See the module docstring. -/
theorem neronTate_parallelogram (hs : L.Generates s) (y z : A.Point F̄) :
    AV.neronTate s (A.map F̄.val y + A.map F̄.val z) +
        AV.neronTate s (A.map F̄.val y - A.map F̄.val z) =
      2 * AV.neronTate s (A.map F̄.val y) + 2 * AV.neronTate s (A.map F̄.val z) := by
  sorry

/-- Néron–Tate: `2 q = h + h ∘ [-1] + O(1)` on the algebraic points,
since `2 q` is the Néron–Tate height of `L ⊗ [-1]^* L`. See the module docstring. -/
theorem exists_abs_two_mul_neronTate_sub_le (hs : L.Generates s) :
    ∃ C : ℝ, ∀ y : A.Point F̄,
      |2 * AV.neronTate s (A.map F̄.val y) - AV.weilHeight s (A.map F̄.val y) -
        AV.weilHeight s (-A.map F̄.val y)| ≤ C := by
  sorry

end SectionConjecture.Standard
