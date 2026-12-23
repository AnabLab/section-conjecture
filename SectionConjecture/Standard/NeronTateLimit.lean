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

**Standard result** (one theorem, three statements).

* Hindry–Silverman, *Diophantine Geometry*, Theorem B.5.1 (existence of `ĥ_L` by Tate's
  limit, `ĥ_L = h_L + O(1)`, quadratic for symmetric and linear for antisymmetric `L`) and
  Proposition B.5.3; the decomposition of a general `L` into symmetric and antisymmetric
  parts is in §B.5 (`L^2 ≅ (L ⊗ [-1]^* L) ⊗ (L ⊗ [-1]^* L⁻¹)`).
* Bombieri–Gubler, *Heights in Diophantine Geometry*, Chapter 9 (§9.2, Néron–Tate heights;
  §9.3, the Néron–Tate pairing).
* Lang, *Fundamentals of Diophantine Geometry*, Chapter 5.

Searched for a Lean proof (issue #99): Mathlib has no canonical heights; TauCeti
(pinned) has the canonical height of elliptic curves (`Point.canonicalHeight`); openai/math
has Tate's limit construction (`Transcendence/Exponential/Heights/Canonical.lean`,
`scale`) for its own height functions, Néron–Tate heights over function fields
(`AlgebraicGeometry/FunctionFieldBSD/Heights`), and the Weil height machine only as the
specification `Vojta.Geometry.HeightSpec`, but nothing for abelian varieties over number
fields in our `SAV.AbVar` format.
-/

open CategoryTheory AlgebraicGeometry SAV OAI.NumberTheory.Transcendence Filter

namespace SectionConjecture.Standard

variable {p : ℕ} [Fact p.Prime] {F : IntermediateField ℚ ℂ_[p]} [FiniteDimensional ℚ F]
variable (A : AbVar F) {σ : Type} [Finite σ] {L : A.sch.left.Line} {s : σ → A.sch.left.Raw}

local notation "F̄" => algebraicClosure F ℂ_[p]

/-- **Standard result.** Néron–Tate: Tate's limit `lim h(2ⁿ P) / 4ⁿ` exists at every
algebraic point. See the module docstring for references. -/
theorem tendsto_neronTate (hs : L.Generates s) (y : A.Point F̄) :
    Tendsto (fun n : ℕ => AV.weilHeight s ((2 ^ n : ℕ) • A.map F̄.val y) / 4 ^ n) atTop
      (nhds (AV.neronTate s (A.map F̄.val y))) := by
  sorry

/-- **Standard result.** Néron–Tate: the quadratic part `q` is a quadratic form on the
algebraic points, so it satisfies the parallelogram law. See the module docstring. -/
theorem neronTate_parallelogram (hs : L.Generates s) (y z : A.Point F̄) :
    AV.neronTate s (A.map F̄.val y + A.map F̄.val z) +
        AV.neronTate s (A.map F̄.val y - A.map F̄.val z) =
      2 * AV.neronTate s (A.map F̄.val y) + 2 * AV.neronTate s (A.map F̄.val z) := by
  sorry

/-- **Standard result.** Néron–Tate: `2 q = h + h ∘ [-1] + O(1)` on the algebraic points,
since `2 q` is the Néron–Tate height of `L ⊗ [-1]^* L`. See the module docstring. -/
theorem exists_abs_two_mul_neronTate_sub_le (hs : L.Generates s) :
    ∃ C : ℝ, ∀ y : A.Point F̄,
      |2 * AV.neronTate s (A.map F̄.val y) - AV.weilHeight s (A.map F̄.val y) -
        AV.weilHeight s (-A.map F̄.val y)| ≤ C := by
  sorry

end SectionConjecture.Standard
