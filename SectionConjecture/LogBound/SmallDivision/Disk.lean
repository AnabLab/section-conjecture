import SectionConjecture.LogBound.SmallDivision.Mixed

/-!
# A fixed local ball stable under all natural multiples

In §12 one must fix the chart before choosing the multiplier and
the power of two. Allow a prescribed list of regular functions and
a prescribed upper bound for the radius.
-/

open SAV Filter Topology
open scoped TensorProduct

namespace SectionConjecture.LogBound.SmallDivision

open AV AV.Local

noncomputable section

variable {k : Type} [Field k] {L : Type} [NormedField L] [Algebra k L]
  {G : AbVar k} {O : OriginChart G}

open IsUltrametricDist

/-- A closed coordinate ball and uniform control of addition on it. -/
structure Disk (O : OriginChart G) (L : Type) [NormedField L] [Algebra k L] where
  s : Finset O.R
  spans : Algebra.adjoin k (s : Set O.R) = ⊤
  law : ScaledLaw O L s
  r : ℝ
  pos : 0 < r
  small : r ≤ 1
  radius : r ≤ law.radius
  error : law.D * r ≤ 1
  A : Addition O L
  c : ℝ
  positive : 0 < c
  lower : ∀ x y, Near s (O.atZero L) x r → Near s (O.atZero L) y r → c ≤ ‖pair x y A.den‖
  strict : ∀ t, 0 < t → t ≤ r → ∀ x y, Near s (O.atZero L) x r →
    Near s (O.atZero L) y t → ∀ a ∈ s,
    ‖A.get (pair x y) a - x a - (y a - O.atZero L a)‖ < t

namespace Disk

theorem exists_for [CharZero L] (O : OriginChart G) {p : ℕ}
    (hp : p.Prime) (hv : ‖(p : L)‖ < 1) (t : Finset O.R) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : Disk O L, t ⊆ B.s ∧ B.r < δ := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := O.R)
  have h : Algebra.adjoin k (↑(s ∪ t) : Set O.R) = ⊤ := eq_top_iff.mpr (hs ▸
    Algebra.adjoin_mono (R := k) (show (s : Set O.R) ⊆ (↑(s ∪ t) : Set O.R) from
      fun _ ha => Finset.mem_union_left _ ha))
  obtain ⟨F⟩ := scaledLaw O hp hv h
  obtain ⟨u, hu, hr, hd⟩ := F.small_radius
  obtain ⟨A⟩ := addition_exists O L
  obtain ⟨v, c, hv', hv₁, hc, hl⟩ := lower_den h A.nonzero
  choose K hk he using deviation A h hv₁ hc hl
  let H := ∑ a ∈ s ∪ t, K a
  have hH : 0 ≤ H := Finset.sum_nonneg (fun _ _ => hk _)
  let r := min (min u v) (min (δ / 2) (1 / (H + 1)))
  have rp : 0 < r := by unfold r; positivity
  have ru : r ≤ u := (min_le_left _ _).trans (min_le_left _ _)
  have rv : r ≤ v := (min_le_left _ _).trans (min_le_right _ _)
  have rd : r ≤ δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have rh : (H + 1) * r ≤ 1 :=
    (le_div_iff₀' (by positivity : 0 < H + 1)).mp ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨⟨s ∪ t, h, F, r, rp, rv.trans hv₁, ru.trans hr,
    (mul_le_mul_of_nonneg_left ru F.positive.le).trans hd, A, c, hc,
    fun x y hx hy => hl _ _ (hx.mono rv) (hy.mono rv), ?_⟩, Finset.subset_union_right,
    rd.trans_lt (half_lt_self hδ)⟩
  intro w hw hw' x y hx hy a ha
  have ha' : K a ≤ H := Finset.single_le_sum (f := K) (fun b _ => hk b) ha
  have hd' : K a * r < 1 :=
    (mul_le_mul_of_nonneg_right ha' rp.le).trans_lt (by nlinarith)
  apply (he a r w rp.le rv hw.le (hw'.trans rv) x y hx hy).trans_lt
  rw [← mul_assoc]
  exact mul_lt_of_lt_one_left hw hd'

variable (B : Disk O L)

/-- Coordinates in the ball, measured from the origin. -/
abbrev Point := { x : O.R →ₐ[k] L // Near B.s (O.atZero L) x B.r }

theorem den (x y : B.Point) : pair x.val y.val B.A.den ≠ 0 :=
  norm_pos_iff.mp (B.positive.trans_le (B.lower _ _ x.property y.property))

variable [IsUltrametricDist L]

private theorem multiples (n : ℕ) (x : B.Point) :
    ∃ y : B.Point, O.toChart.point y.val = n • O.toChart.point x.val := by
  obtain ⟨y, hy, h, _⟩ := B.law.toLaw.scaled B.law.hp B.law.hv B.law.positive.le B.law.bound
    B.pos.le B.radius B.error x.property n
  exact ⟨⟨y, h.mono (mul_le_of_le_one_left B.pos.le (norm_natCast_le_one L _))⟩, hy⟩

/-- Coordinates for the n-fold multiple. -/
def mult (n : ℕ) (x : B.Point) : B.Point := (B.multiples n x).choose

theorem point_mult (n : ℕ) (x : B.Point) :
    O.toChart.point (B.mult n x).val = n • O.toChart.point x.val :=
  (B.multiples n x).choose_spec

omit [IsUltrametricDist L] in
theorem ext {x y : B.Point} (h : O.toChart.point x.val = O.toChart.point y.val) :
    x = y := Subtype.ext (O.toChart.point_injective h)

theorem mult_zero (x : B.Point) : (B.mult 0 x).val = O.atZero L := by
  apply O.toChart.point_injective
  rw [B.point_mult, zero_smul, O.point_atZero]

theorem mult_one (x : B.Point) : B.mult 1 x = x := by
  apply B.ext
  rw [B.point_mult, one_smul]

theorem mult_mult (m n : ℕ) (x : B.Point) :
    B.mult m (B.mult n x) = B.mult (m * n) x := by
  apply B.ext
  rw [B.point_mult, B.point_mult, B.point_mult, mul_smul]

/-- The gain from the multiplying integer holds on every smaller ball. -/
theorem near_mult (n : ℕ) (x : B.Point) {t : ℝ} (ht : 0 ≤ t) (hr : t ≤ B.r)
    (hx : Near B.s (O.atZero L) x.val t) :
    Near B.s (O.atZero L) (B.mult n x).val (‖(n : L)‖ * t) := by
  obtain ⟨y, hy, h, _⟩ := B.law.toLaw.scaled B.law.hp B.law.hv B.law.positive.le B.law.bound
    ht (hr.trans B.radius) ((mul_le_mul_of_nonneg_left hr B.law.positive.le).trans B.error) hx n
  rw [O.toChart.point_injective ((B.point_mult n x).trans hy.symm)]
  exact h

end Disk

end
end SectionConjecture.LogBound.SmallDivision
