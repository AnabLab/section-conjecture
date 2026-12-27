import SectionConjecture.Phase2.AllHigh.Tangent
import SectionConjecture.Phase2.HighScales

/-!
# The height inequality for rational homomorphisms on a box

The part of §4 of *The Abelian Zilber–Pink Conjecture* (24 September 2026, `04-high.tex`) which
uses intersection numbers, line bundles and Dill's generalized Vojta inequality, stated for points,
endomorphisms and a height norm. The multiplicative constant is fixed on a box of real
homomorphisms before the rational homomorphism is chosen. All other constants may depend on the
rational homomorphism.
-/

open SAV

namespace SectionConjecture.Phase2.AllHigh

open AV

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]

/-- The real point `q` lies in the closed box with the rational corners `lo` and `hi`. -/
def InBox {m : ℕ} (lo hi : Fin m → ℚ) (q : Fin m → ℝ) : Prop :=
  ∀ a, (lo a : ℝ) ≤ q a ∧ q a ≤ hi a

/-- The height inequality with the multiplicative constant `c₁` for the parents `Y l`, the family
`F` and a closed rational box, in the form in which the proof of `thm:all-high` uses Dill's theorem
(`eq:dill-height` with `eq:high-height-comparison`, `04-high.tex`, lines 170–173 and 364–380).

Let `q` be a rational point of the box. For every bound `N` there is a threshold `T` with the
following property. Take points `y l ∈ Y l` with `‖h (y l)‖ ≥ T` at which every subproduct is
tangent positive on the whole box, and multipliers `v l = u l * 2 ^ e l` with `1 ≤ u l ≤ N` and
`v j ≥ T * v l` for `j < l`. Then
`∑ l, v l ^ 2 * ‖h (y l)‖ ^ 2 ≤ c₁ * (‖(∑ a, q a • F a) (v • y)‖ ^ 2 + T * ∑ l, v l ^ 2)`,
where the norm on the right is the Euclidean one on the factors. Only `T` depends on `q` and `N`.
In the notation of the source `q` is `f / e`, and the inequality is divided by `e ^ 2`. -/
def HeightInequality [Algebra k ℂ] {G : AbVar k} {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (h : G.Point k →+ V) {s m : ℕ} (Y : Fin s → Set G.sch.left)
    (F : Fin m → Fin s → Fin s → (G.Point k →+ G.Point k)) (hF : ∀ a l j, Represented (F a l j))
    (lo hi : Fin m → ℚ) (c₁ : ℝ) : Prop :=
  ∀ q : Fin m → ℝ, (∀ a, ∃ b : ℚ, q a = b) → InBox lo hi q → ∀ N : ℕ, ∃ T : ℝ,
    ∀ y : Fin s → G.Point k, (∀ l, image (y l) ∈ Y l) →
      (∀ g : Fin m → ℝ, InBox lo hi g → TangentPositive Y F hF y g) →
      (∀ l, T ≤ ‖h (y l)‖) →
      ∀ u e : Fin s → ℕ, (∀ l, 1 ≤ u l ∧ u l ≤ N) →
        (∀ j l, j < l → T * (u l * 2 ^ e l : ℕ) ≤ (u j * 2 ^ e j : ℕ)) →
        ∑ l, ((u l * 2 ^ e l : ℕ) : ℝ) ^ 2 * ‖h (y l)‖ ^ 2 ≤
          c₁ * (∑ l, ‖∑ a, ∑ j, (q a * (u j * 2 ^ e j : ℕ)) • h (F a l j (y j))‖ ^ 2 +
            T * ∑ l, ((u l * 2 ^ e l : ℕ) : ℝ) ^ 2)

/-- **The height inequality with a uniform constant**, §4 of *The Abelian Zilber–Pink Conjecture*
(24 September 2026, `04-high.tex`): `lemma:intersection-lower-bound` (lines 28–113),
`thm:dill-form` (lines 131–174; G. A. Dill, *Generalized Vojta–Rémond inequality*, Int. J. Number
Theory 16 (2020), 107–120, Theorem 1.1, after G. Rémond, *Inégalité de Vojta généralisée*,
Bull. Soc. Math. France 133 (2005), 459–495), and the choice of the bundles and sections in the
proof of `thm:all-high` (lines 235–243 and 266–380). There are at least two
factors, as in Dill's theorem.

Let `P_Z(g)` be the top self-intersection number of `g^* L` on `Z`, for a symmetric very ample `L`
on the target. On the box, `g ↦ P_Z(g)` is a polynomial in the coordinates with rational
coefficients of bounded denominators and size at most a power of the degree of `Z`. If it is
positive on the whole box, it is at least `θ⁻¹ (∏ deg Z_l) ^ (-ω)` there, by quantifier
elimination, with `θ` and `ω` independent of `Z`. For a rational `q = f / e` in the box take the
weights `e² v_l²`, the nef bundle `(f ∘ [v])^* L` on `∏ Y_l` and the generators of the fourth power
of an ample bundle, pulled back by `[v]`. The multipliers `u 2 ^ e` with bounded `u` have
polynomial formulas of degree `v_l²` and coefficient height `O(v_l²)`. Dill's theorem then gives
the inequality; its constant `c₁` depends on the parents, their embeddings, `θ`, `ω` and an integer
`t₁` which works for the whole box, and on neither `f`, `e`, the sections nor the points.

The heights with respect to the bundles are compared with `h` by `IsHeightNorm`. Its two bounds,
applied to the multiples `2 ^ n • x` and divided by `4 ^ n`, show that `‖h x‖ ^ 2` and the
canonical height of a symmetric ample bundle bound each other up to a factor which depends only on
`h`, without additive error. On the left of the inequality the projective heights of the `y l`
differ from the canonical ones by a bounded error for each factor, which `T` absorbs. On the right
the canonical height of the image `f (v • y)` is used, and `h` of this image is `e` times the sum
in the statement, as `h` is additive. So the comparison adds no error there. This matters, since
an error which depended on `f` could not be absorbed by a constant chosen before `q`.

The points `y l` have unbounded degree over `ℚ`, and no exceptional subset is removed. So the
inequalities of Vojta for points of bounded degree outside a closed subset, as in
`OAI.NumberTheory.Vojta.truncated_height_inequality`, do not give this one.

If a parent is a point, or if `G = 0`, there are no points with `‖h (y l)‖ ≥ T` for large `T`.

Variety heights, nef bundles and intersection numbers on products are not available in Mathlib,
openai/math or this project, so Dill's theorem is not stated separately here.
This needs further decomposition. -/
theorem exists_heightInequality [Algebra k ℂ] {G : AbVar k} {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (h : G.Point k →+ V) (hh : IsHeightNorm h) {s m : ℕ} (hs : 2 ≤ s)
    (Y : Fin s → Set G.sch.left) (hYc : ∀ l, IsClosed (Y l)) (hYi : ∀ l, IsIrreducible (Y l))
    (F : Fin m → Fin s → Fin s → (G.Point k →+ G.Point k)) (hF : ∀ a l j, Represented (F a l j))
    (lo hi : Fin m → ℚ) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ HeightInequality h Y F hF lo hi c₁ := by
  sorry

end SectionConjecture.Phase2.AllHigh
