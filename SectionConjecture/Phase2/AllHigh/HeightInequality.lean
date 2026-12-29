import SectionConjecture.Phase2.AllHigh.DyadicGenerators
import SectionConjecture.Phase2.AllHigh.DyadicWeights

/-!
# The height inequality for rational homomorphisms on a box

The part of §4 of *The Abelian Zilber–Pink Conjecture* (24 September 2026, `04-high.tex`) which
uses intersection numbers, line bundles and Dill's generalized Vojta inequality, stated for points,
endomorphisms and a height norm. The multiplicative constant is fixed on a box of real
homomorphisms before the rational homomorphism is chosen. All other constants may depend on the
rational homomorphism.
-/

open SAV CategoryTheory Limits AlgebraicGeometry OAI.NumberTheory.Transcendence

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

omit [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] in
/-- In §4 of *The Abelian Zilber–Pink Conjecture* (24 September 2026),
`thm:dill-form` applies to positive-dimensional parents. If one parent
contains at most one rational point, choose the threshold above the norm
of that point when it exists. Then the hypothesis that every point reaches
the threshold is impossible. -/
theorem exists_heightInequality_of_small_parent
    [Algebra k ℂ] {G : AbVar k} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : G.Point k →+ V) {s m : ℕ} (Y : Fin s → Set G.sch.left)
    (F : Fin m → Fin s → Fin s → (G.Point k →+ G.Point k)) (hF : ∀ a l j, Represented (F a l j))
    (lo hi : Fin m → ℚ)
    (hsmall : ¬ ∀ l, ∃ a b : G.Point k, image a ∈ Y l ∧ image b ∈ Y l ∧ a ≠ b) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ HeightInequality h Y F hF lo hi c₁ := by
  obtain ⟨l, hl⟩ := Classical.not_forall.mp hsmall
  refine ⟨1, one_pos, fun _ _ _ _ => ?_⟩
  by_cases ha : ∃ a : G.Point k, image a ∈ Y l
  · obtain ⟨a, ha⟩ := ha
    refine ⟨‖h a‖ + 1, fun y hy _ hT => ?_⟩
    have he : y l = a := by
      by_contra hne
      exact hl ⟨y l, a, hy l, ha, hne⟩
    have hb := hT l
    rw [he] at hb
    exact ((lt_add_one ‖h a‖).not_ge hb).elim
  · exact ⟨0, fun y hy => (ha ⟨y l, hy l⟩).elim⟩

/-- Dill’s estimate of §4 (`eq:dill-height`) for powers of two, with the fixed generator
height of the complementary bundle evaluated on the multiplied points.
The monomial height is `p` times the sum of the weighted source heights. The entries of the integral
map divided by `D` belong to the image of the box times `[1, 2]^s` under column scaling.
Only the threshold `U` and the generating system may depend on the integral map and denominator. -/
def DyadicDillEstimate [Algebra k ℂ] {G : AbVar k} {s m : ℕ}
    (L : G.sch.left.Line) (H : G.Point k → ℝ) (Y : Fin s → Set G.sch.left)
    (F : Fin m → Fin s → Fin s → (G.Point k →+ G.Point k)) (hF : ∀ a l j, Represented (F a l j))
    (lo hi : Fin m → ℚ) (C : ℝ) (p : ℕ) : Prop :=
  ∀ (D : ℕ) (f : Fin m → Fin s → ℤ), 0 < D → Even D → (∀ a j, Even (f a j)) →
    (∃ (q : Fin m → ℝ) (r : Fin s → ℝ), InBox lo hi q ∧ (∀ j, 1 ≤ r j ∧ r j ≤ 2) ∧
      ∀ a j, (f a j : ℝ) = D * q a * r j) →
    ∃ (U : ℝ) (z : (Fin s → G.Point k) → ℝ), 0 ≤ U ∧
      IsGeneratorHeight L (p * D ^ 2) (fun x l ↦ ∑ a, ∑ j, f a j • F a l j (x j)) z ∧
      ∀ y : Fin s → G.Point k, (∀ l, image (y l) ∈ Y l) →
      (∀ g : Fin m → ℝ, InBox lo hi g → ∀ r : Fin s → ℝ, (∀ j, 1 ≤ r j ∧ r j ≤ 2) →
        ∀ Z : Fin s → Set G.sch.left,
          (∀ l, IsClosed (Z l) ∧ IsIrreducible (Z l) ∧ image (y l) ∈ Z l ∧ Z l ⊆ Y l) →
          TangentInjective Z ((lieMatrix F hF g).comp (scaleColumns r))) →
      (∀ l, U ≤ H (y l)) → ∀ e : Fin s → ℕ,
      (∀ j l, j < l → C * ((2 ^ e l : ℕ) : ℝ) ^ 2 ≤ ((2 ^ e j : ℕ) : ℝ) ^ 2) →
      (∑ l, (D : ℝ) ^ 2 * ((2 ^ e l : ℕ) : ℝ) ^ 2 * H (y l)) ≤
        C * (p * (∑ l, (D : ℝ) ^ 2 * ((2 ^ e l : ℕ) : ℝ) ^ 2 * H (y l)) -
          z (fun j ↦ (2 ^ e j : ℕ) • y j))

/-- The projective input from §4 of *The Abelian Zilber–Pink Conjecture* (24 September
2026, `04-high.tex`), `lemma:intersection-lower-bound`, `thm:dill-form`, and the construction of
the bundles in `thm:all-high` (lines 235–363). This needs further decomposition.

Choose a normally generated symmetric very ample bundle `M` and a basis `t` of its sections.
One can take a sufficiently high power of the symmetrization of an ample bundle. Use the
Segre coordinates of the pair `(x, -x)`. Their height is `symHeight t x` and, by normal
generation, their sections span the complete system of `M ⊗ [-1]^*M`. Use the external product
of this polarization on the target. For a product of subvarieties with dimensions `d j`, scaling
column `j` by `r j` multiplies the intersection polynomial by `(r j) ^ (2 * d j)`. Each factor
is at least one, so the original lower bound still applies. Compactness of the enlarged
family gives a uniform exponent `p` (the `t₁` in the source). The points can have unbounded
degree over `ℚ` and there is no exceptional set. This rules out using the bounded-degree
estimate `OAI.NumberTheory.Vojta.truncated_height_inequality` here.

For even `D` and even integral entries, the bundle `Q₀` in the proof is a fourth power.
Choose its generators on the ambient product. Dill's estimate applies to their pullbacks by
powers of two, with weights `D² 4^(e l)`. For the injection choose a target coordinate nonzero
at the image point and multiply the generators by its pullback. This common scalar preserves
projective height on the nonvanishing open. There are finitely many such coordinates, so
iterating the degree-four duplication formulas gives a coefficient bound uniform in this choice.
-/
theorem exists_dyadic_dill_estimate [Algebra k ℂ] {G : AbVar k} {s m : ℕ} (hs : 2 ≤ s)
    (Y : Fin s → Set G.sch.left) (hYc : ∀ l, IsClosed (Y l)) (hYi : ∀ l, IsIrreducible (Y l))
    (hY : ∀ l, ∃ a b : G.Point k, image a ∈ Y l ∧ image b ∈ Y l ∧ a ≠ b)
    (F : Fin m → Fin s → Fin s → (G.Point k →+ G.Point k)) (hF : ∀ a l j, Represented (F a l j))
    (lo hi : Fin m → ℚ) :
    ∃ (τ : Type) (_ : Finite τ) (M : G.sch.left.Line) (t : τ → G.sch.left.Raw)
      (ht : M.Generates t), IsImmersion (prod.lift G.sch.hom ht.hom) ∧
        ∃ (C : ℝ) (p : ℕ), 0 < C ∧ 0 < p ∧
          DyadicDillEstimate M (symHeight t) Y F hF lo hi C p := by
  sorry

/-- Threshold and separation in the dyadic version of `eq:dill-height` follow from uniform
bounds on the original norm and the ratio of successive weights. -/
private theorem dyadic_separation {C T w₁ w₂ v₁ v₂ : ℝ} (hT : 2 * max 1 C ≤ T)
    (hw : 0 ≤ w₂) (hv₁ : v₁ ≤ 2 * w₁) (hv₂ : w₂ ≤ v₂) (hs : T * v₂ ≤ v₁) :
    C * w₂ ^ 2 ≤ w₁ ^ 2 := by
  have hm : 1 ≤ max 1 C := le_max_left _ _
  have hp := zero_le_one.trans hm
  have h : max 1 C * w₂ ≤ w₁ := by
    have := (mul_le_mul hT hv₂ hw (by linarith : 0 ≤ T)).trans (hs.trans hv₁)
    linarith
  calc
    C * w₂ ^ 2 ≤ (max 1 C) ^ 2 * w₂ ^ 2 :=
      mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (by nlinarith)) (sq_nonneg _)
    _ = (max 1 C * w₂) ^ 2 := (mul_pow _ _ _).symm
    _ ≤ w₁ ^ 2 := pow_le_pow_left₀ (mul_nonneg hp hw) h 2

private theorem threshold_for_height {c U T A H : ℝ} (hc : 0 < c)
    (hT : max 1 (c * (1 + U)) ≤ T) (hA : T ≤ A) (hH : A ^ 2 ≤ c * (1 + H)) : U ≤ H := by
  have h₁ := ((le_max_left _ _).trans hT).trans hA
  have h₂ := ((le_max_right _ _).trans hT).trans hA
  have h₃ := (h₂.trans (by nlinarith only [h₁] : A ≤ A ^ 2)).trans hH
  exact le_of_add_le_add_left ((mul_le_mul_iff_right₀ hc).mp h₃)

omit [IsAlgClosed k] in
/-- Recover the height norm estimate of §4 from the dyadic projective estimate. For fixed
`q` and `N` there are only finitely many vectors `u`, so all thresholds for the integral
maps obtained by clearing denominators have a common upper bound. The factor in front of
the height estimate is chosen before this finite family. -/
theorem heightInequality_of_dyadic [Algebra k ℂ] {G : AbVar k} {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (h : G.Point k →+ V) {s m : ℕ} (hs : 2 ≤ s)
    {τ : Type} [Finite τ] {M : G.sch.left.Line} {t : τ → G.sch.left.Raw} (ht : M.Generates t)
    {Y : Fin s → Set G.sch.left} {F : Fin m → Fin s → Fin s → (G.Point k →+ G.Point k)}
    {hF : ∀ a l j, Represented (F a l j)} {lo hi : Fin m → ℚ} {c C B : ℝ} {p : ℕ}
    (hc : 0 < c) (hcomp : ∀ x : G.Point k, ‖h x‖ ^ 2 ≤ c * (1 + symHeight t x) ∧
      symHeight t x ≤ c * (1 + ‖h x‖ ^ 2))
    (hB : 0 ≤ B) (hX : ∀ (x : G.Point k) (e : ℕ),
      ((2 ^ e : ℕ) : ℝ) ^ 2 * symHeight t x ≤
        symHeight t ((2 ^ e : ℕ) • x) + B * ((2 ^ e : ℕ) : ℝ) ^ 2)
    (hC : 0 < C) (hp : 0 < p)
    (hd : DyadicDillEstimate M (symHeight t) Y F hF lo hi C p) :
    HeightInequality h Y F hF lo hi (4 * c * (1 + C * c)) := by
  intro q hq hbox N
  let H := symHeight t
  let S := {u : Fin s → ℕ // ∀ l, 1 ≤ u l ∧ u l ≤ N}
  have : Finite S := by
    refine Finite.of_injective
      (fun u : S ↦ fun l ↦ (⟨u.val l, Nat.lt_succ_of_le (u.property l).2⟩ : Fin (N + 1))) ?_
    exact fun _ _ he ↦ Subtype.ext (funext fun l ↦ congrArg Fin.val (congrFun he l))
  choose D f hD hDe hfe hf using fun u : S ↦ exists_column_numerators q hq u.val
  choose U z hU hgen hdy using fun u : S ↦ hd (D u) (f u) (hD u) (hDe u) (hfe u)
    ⟨q, fun j ↦ binaryHead (u.val j), hbox, fun j ↦ binaryHead_bounds (u.property j).1, hf u⟩
  choose R hR hz using fun u : S ↦
    (hgen u).exists_bound hs ht (Nat.mul_pos hp (pow_pos (hD u) _))
  let E (u : S) := C * (p * B + R u)
  obtain ⟨T, hT⟩ := (Set.finite_range fun u : S ↦
    max (1 + E u + C * c) (max (2 * max 1 C) (max 1 (c * (1 + U u))))).bddAbove
  refine ⟨T, fun y hy htan hnorm u e hu hsep ↦ ?_⟩
  let i : S := ⟨u, hu⟩
  obtain ⟨hcost, ht'⟩ := max_le_iff.mp (hT ⟨i, rfl⟩)
  obtain ⟨hsepT, hheightT⟩ := max_le_iff.mp ht'
  let n (j : Fin s) := Nat.log 2 (u j) + e j
  let w (j : Fin s) : ℝ := ((2 ^ n j : ℕ) : ℝ)
  let v (j : Fin s) : ℝ := ((u j * 2 ^ e j : ℕ) : ℝ)
  have hw (l : Fin s) : 1 ≤ w l := by
    unfold w
    exact_mod_cast (show 1 ≤ (2 : ℕ) ^ n l from Nat.one_le_of_lt (by positivity))
  have hv (l : Fin s) : w l ≤ v l ∧ v l ≤ 2 * w l := by
    have hn := zero_le_one.trans (hw l)
    obtain ⟨hl, hr⟩ := binaryHead_bounds (hu l).1
    have he : v l = binaryHead (u l) * w l := (binaryHead_mul _ _).symm
    rw [he]
    exact ⟨le_mul_of_one_le_left hn hl, mul_le_mul_of_nonneg_right hr hn⟩
  have hd' := hdy i y hy
    (fun g hg r hr Z hZ ↦ (htan g hg Z hZ).scaleColumns r hr)
    (fun l ↦ threshold_for_height hc hheightT (hnorm l) (hcomp _).1) n
    (fun j l hjl ↦ dyadic_separation hsepT (zero_le_one.trans (hw l))
      (hv j).2 (hv l).1 (hsep j l hjl))
  have hD' : 1 ≤ (D i : ℝ) := by exact_mod_cast Nat.one_le_of_lt (hD i)
  have he : 0 ≤ E i := mul_nonneg hC.le (add_nonneg (by positivity) (hR i))
  have hz' := hz i (fun j ↦ (2 ^ n j : ℕ) • y j)
  simp only [Nat.cast_mul, Nat.cast_pow, map_nsmul] at hz'
  have hproj := projective_bound_of_dill w (fun l ↦ H (y l))
    (fun l ↦ H ((2 ^ n l : ℕ) • y l))
    (fun l ↦ H (∑ a, ∑ j, f i a j • ((2 ^ n j : ℕ) • F a l j (y j))))
    (t := p) hD' hC (by positivity) (hR i) hs hw (fun l ↦ hX (y l) (n l)) hz' hd'
  refine transfer_height_cost w v (fun l ↦ ‖h (y l)‖ ^ 2) (fun l ↦ H (y l))
    (fun l ↦ ‖∑ a, ∑ j, (q a * v j) • h (F a l j (y j))‖ ^ 2)
    (fun l ↦ H (∑ a, ∑ j, f i a j • ((2 ^ n j : ℕ) • F a l j (y j))))
    (D := (D i : ℝ)) hc hC hD' he hcost hw hv
    (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _) (fun l ↦ (hcomp _).1) ?_ hproj
  intro l
  refine (hcomp _).2.trans_eq ?_
  rw [norm_column_image h q u e (D i) (f i) (hf i) (fun a j ↦ F a l j (y j))]

/-- **The height inequality with a uniform constant**, §4 of *The Abelian Zilber–Pink Conjecture*
(24 September 2026, `04-high.tex`), `lemma:intersection-lower-bound` (lines 28–113),
`thm:dill-form` (lines 131–174, G. A. Dill, *Generalized Vojta–Rémond inequality*, Int. J. Number
Theory 16 (2020), 107–120, Theorem 1.1, after G. Rémond, *Inégalité de Vojta généralisée*,
Bull. Soc. Math. France 133 (2005), 459–495), and the proof of `thm:all-high` (lines 235–380).

A parent containing at most one point makes the estimate vacuous above a fixed threshold.
Otherwise use the projective estimate for dyadic weights, with the column scales in a fixed
compact box. The two comparisons with the symmetrized projective height and the error under
iterated doubling suffice for the transfer to the height norm. -/
theorem exists_heightInequality [Algebra k ℂ] {G : AbVar k} {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (h : G.Point k →+ V) (hh : IsHeightNorm h) {s m : ℕ} (hs : 2 ≤ s)
    (Y : Fin s → Set G.sch.left) (hYc : ∀ l, IsClosed (Y l)) (hYi : ∀ l, IsIrreducible (Y l))
    (F : Fin m → Fin s → Fin s → (G.Point k →+ G.Point k)) (hF : ∀ a l j, Represented (F a l j))
    (lo hi : Fin m → ℚ) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ HeightInequality h Y F hF lo hi c₁ := by
  by_cases hY : ∀ l, ∃ a b : G.Point k, image a ∈ Y l ∧ image b ∈ Y l ∧ a ≠ b
  · obtain ⟨τ, _, M, t, ht, hi', C, p, hC, hp, hD⟩ :=
      exists_dyadic_dill_estimate hs Y hYc hYi hY F hF lo hi
    obtain ⟨c, hc, hcomp⟩ := exists_height_comparison hh ht hi'
    obtain ⟨B, hB, hX⟩ := exists_dyadic_height_error ht
    refine ⟨4 * (2 * c) * (1 + C * (2 * c)), by positivity,
      heightInequality_of_dyadic h hs ht (by positivity) ?_ hB hX hC hp hD⟩
    intro x
    have hneg := (hcomp (-x)).2
    rw [map_neg, norm_neg] at hneg
    unfold symHeight
    constructor
    · refine (hcomp x).1.trans ?_
      have hx := weilHeight_nonneg t x
      gcongr <;> linarith [weilHeight_nonneg t (-x)]
    · linarith [(hcomp x).2]
  · exact exists_heightInequality_of_small_parent h Y F hF lo hi hY

end SectionConjecture.Phase2.AllHigh
