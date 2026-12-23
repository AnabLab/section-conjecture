import SectionConjecture.AbelianVarieties.NeronTate
import SectionConjecture.AbelianVarieties.Cube.Heights
import SectionConjecture.AbelianVarieties.NeronTate.Tate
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

* Hindry–Silverman, *Diophantine Geometry*, Theorem B.5.1 (existence of `ĥ_L` by Tate's
  limit, `ĥ_L = h_L + O(1)`, quadratic for symmetric and linear for antisymmetric `L`) and
  Proposition B.5.3; the decomposition of a general `L` into symmetric and antisymmetric
  parts is in §B.5 (`L^2 ≅ (L ⊗ [-1]^* L) ⊗ (L ⊗ [-1]^* L⁻¹)`).
* Bombieri–Gubler, *Heights in Diophantine Geometry*, Chapter 9 (§9.2, Néron–Tate heights;
  §9.3, the Néron–Tate pairing).
* Lang, *Fundamentals of Diophantine Geometry*, Chapter 5.

Proof: Tate's limit (`SectionConjecture.AV.tate_limit`) applied to `h` on the group
`A(F̄)`, with the parallelogram estimate for `h + h ∘ [-1]` and `h(2y) = 3 h(y) + h(-y) + O(1)`
from the theorem of the cube (`SectionConjecture.AbelianVarieties.Cube.Heights`).
-/

open CategoryTheory AlgebraicGeometry SAV OAI.NumberTheory.Transcendence Filter

namespace SectionConjecture.Standard

variable {p : ℕ} [Fact p.Prime] {F : IntermediateField ℚ ℂ_[p]} [FiniteDimensional ℚ F]
variable (A : AbVar F) {σ : Type} [Finite σ] {L : A.sch.left.Line} {s : σ → A.sch.left.Raw}

local notation "F̄" => algebraicClosure F ℂ_[p]

/-- Tate's limit for `h = AV.weilHeight s` on `A(F̄)`: the quadratic part `q`, with the
limit, the parallelogram law and `2 q = h + h ∘ [-1] + O(1)`. -/
theorem exists_neronTate_eq (hs : L.Generates s) :
    ∃ q : A.Point F̄ → ℝ, (∀ x, AV.neronTate s (A.map F̄.val x) = q x) ∧
      (∀ x, Tendsto (fun n : ℕ => AV.weilHeight s ((2 ^ n : ℕ) • A.map F̄.val x) / 4 ^ n)
        atTop (nhds (q x))) ∧
      (∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y) ∧
      ∃ C' : ℝ, ∀ x, |2 * q x - AV.weilHeight s (A.map F̄.val x) -
        AV.weilHeight s (-A.map F̄.val x)| ≤ C' := by
  obtain ⟨C₁, h₁⟩ := AV.exists_abs_sym_parallelogram_le A hs
  obtain ⟨C₂, h₂⟩ := AV.exists_abs_two_nsmul_le A hs
  obtain ⟨q, hq, hpar, C', hC'⟩ := AV.tate_limit (fun x => AV.weilHeight s (A.map F̄.val x))
    (max C₁ C₂)
    (fun x y => by
      have := h₁ x y
      dsimp only at this
      simp only [map_add, map_sub, map_neg]
      exact this.trans (le_max_left _ _))
    (fun x => by
      have := h₂ x
      simp only [map_nsmul, map_neg]
      exact this.trans (le_max_right _ _))
  have hq' (x : A.Point F̄) : Tendsto
      (fun n : ℕ => AV.weilHeight s ((2 ^ n : ℕ) • A.map F̄.val x) / 4 ^ n) atTop
      (nhds (q x)) := by
    simpa only [map_nsmul] using hq x
  refine ⟨q, fun x => (hq' x).limUnder_eq, hq', hpar, C', fun x => ?_⟩
  simpa only [map_neg] using hC' x

/-- Néron–Tate: Tate's limit `lim h(2ⁿ P) / 4ⁿ` exists at every
algebraic point. Hindry–Silverman, *Diophantine Geometry*, Theorem B.5.1;
Bombieri–Gubler, *Heights in Diophantine Geometry*, §9.2. -/
theorem tendsto_neronTate (hs : L.Generates s) (y : A.Point F̄) :
    Tendsto (fun n : ℕ => AV.weilHeight s ((2 ^ n : ℕ) • A.map F̄.val y) / 4 ^ n) atTop
      (nhds (AV.neronTate s (A.map F̄.val y))) := by
  obtain ⟨q, hq, ht, -⟩ := exists_neronTate_eq A hs
  rw [hq]
  exact ht y

/-- Néron–Tate: the quadratic part `q` is a quadratic form on the
algebraic points, so it satisfies the parallelogram law. Hindry–Silverman, *Diophantine
Geometry*, Theorem B.5.1 and Proposition B.5.3; Bombieri–Gubler, *Heights in Diophantine
Geometry*, §9.2–9.3. -/
theorem neronTate_parallelogram (hs : L.Generates s) (y z : A.Point F̄) :
    AV.neronTate s (A.map F̄.val y + A.map F̄.val z) +
        AV.neronTate s (A.map F̄.val y - A.map F̄.val z) =
      2 * AV.neronTate s (A.map F̄.val y) + 2 * AV.neronTate s (A.map F̄.val z) := by
  obtain ⟨q, hq, -, hpar, -⟩ := exists_neronTate_eq A hs
  rw [← map_add, ← map_sub, hq, hq, hq, hq]
  exact hpar y z

/-- Néron–Tate: `2 q = h + h ∘ [-1] + O(1)` on the algebraic points,
since `2 q` is the Néron–Tate height of `L ⊗ [-1]^* L`. Hindry–Silverman, *Diophantine
Geometry*, Theorem B.5.1 and Proposition B.5.3; Bombieri–Gubler, *Heights in Diophantine
Geometry*, §9.2–9.3. -/
theorem exists_abs_two_mul_neronTate_sub_le (hs : L.Generates s) :
    ∃ C : ℝ, ∀ y : A.Point F̄,
      |2 * AV.neronTate s (A.map F̄.val y) - AV.weilHeight s (A.map F̄.val y) -
        AV.weilHeight s (-A.map F̄.val y)| ≤ C := by
  obtain ⟨q, hq, -, -, C', hC'⟩ := exists_neronTate_eq A hs
  exact ⟨C', fun y => by rw [hq]; exact hC' y⟩

end SectionConjecture.Standard
