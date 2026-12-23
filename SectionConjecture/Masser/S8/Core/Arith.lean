import SectionConjecture.Masser.S8.Core.Points
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Int
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Roots
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Mv

/-!
# S8a. Height estimates for algebraic complex numbers

The height inequalities of openai/math (`Arith.height_mul_le`, `Arith.height_sum_le`, …)
are stated in fields algebraic over `ℚ`. We transport them to algebraic complex numbers
through the algebraic closure of `ℚ` in `ℂ`, and derive the estimates used in Masser's
§4: heights of integer linear forms in the coordinates of a point, of quotients of two
such forms, and the root bound behind Masser's Lemma 11.
-/

open OAI.NumberTheory.Transcendence Arith Real

namespace SectionConjecture.Masser.S8a

noncomputable section

/-- The algebraic closure of `ℚ` in `ℂ`. -/
abbrev Qb : IntermediateField ℚ ℂ := algebraicClosure ℚ ℂ

theorem mem_Qb {z : ℂ} (hz : IsAlgebraic ℚ z) : z ∈ Qb :=
  (mem_algebraicClosure_iff (F := ℚ)).mpr hz

/-- An algebraic complex number as an element of `Qb`. -/
def lift (z : ℂ) (hz : IsAlgebraic ℚ z) : Qb := ⟨z, mem_Qb hz⟩

theorem height_lift (z : ℂ) (hz : IsAlgebraic ℚ z) : height (lift z hz) = height z :=
  (height_map Qb.val (lift z hz)).symm

theorem isAlgebraic_mul {a b : ℂ} (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b) :
    IsAlgebraic ℚ (a * b) :=
  (mem_algebraicClosure_iff (F := ℚ)).mp (mul_mem (mem_Qb ha) (mem_Qb hb))

theorem isAlgebraic_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ}
    (hf : ∀ i, IsAlgebraic ℚ (f i)) : IsAlgebraic ℚ (∑ i ∈ s, f i) :=
  (mem_algebraicClosure_iff (F := ℚ)).mp (sum_mem fun i _ => mem_Qb (hf i))

theorem isAlgebraic_intCast (n : ℤ) : IsAlgebraic ℚ (n : ℂ) := by
  simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (n : ℚ))

theorem isAlgebraic_natCast (n : ℕ) : IsAlgebraic ℚ (n : ℂ) := by
  simpa using isAlgebraic_intCast n

theorem height_mul_le_complex {a b : ℂ} (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b) :
    height (a * b) ≤ height a + height b := by
  rw [← height_lift a ha, ← height_lift b hb,
    show a * b = Qb.val (lift a ha * lift b hb) from rfl, height_map]
  exact height_mul_le _ _

theorem height_div_le_complex {a b : ℂ} (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b) :
    height (a / b) ≤ height a + height b := by
  rw [← height_lift a ha, ← height_lift b hb,
    show a / b = Qb.val (lift a ha / lift b hb) from by simp [lift], height_map]
  exact height_div_le _ _

theorem height_sum_le_complex {ι : Type*} (s : Finset ι) {f : ι → ℂ}
    (hf : ∀ i, IsAlgebraic ℚ (f i)) :
    height (∑ i ∈ s, f i) ≤ log s.card + ∑ i ∈ s, height (f i) := by
  have e : ∑ i ∈ s, f i = Qb.val (∑ i ∈ s, lift (f i) (hf i)) := by simp [lift]
  rw [e, height_map]
  refine (height_sum_le s _).trans_eq ?_
  simp_rw [height_lift]

theorem height_le_affineHeight_complex {ι : Type*} [Finite ι] {x : ι → ℂ}
    (hx : ∀ j, IsAlgebraic ℚ (x j)) (i : ι) : height (x i) ≤ affineHeight x := by
  let y : ι → Qb := fun j => lift (x j) (hx j)
  have e : x = fun j => Qb.val (y j) := rfl
  rw [e, height_map, affineHeight_map]
  exact height_le_affineHeight (Set.finite_range y) i

theorem affineHeight_le_sum_complex {ι : Type*} [Fintype ι] {x : ι → ℂ}
    (hx : ∀ i, IsAlgebraic ℚ (x i)) : affineHeight x ≤ ∑ i, height (x i) := by
  let y : ι → Qb := fun j => lift (x j) (hx j)
  have e : x = fun j => Qb.val (y j) := rfl
  rw [e, affineHeight_map]
  refine (affineHeight_le_sum y).trans_eq ?_
  simp_rw [height_map]

theorem height_intCast_complex (n : ℤ) : height (n : ℂ) = log (max 1 ‖n‖) :=
  height_intCast ℂ n

theorem height_intCast_le (n : ℤ) : height (n : ℂ) ≤ log (max 1 |(n : ℝ)|) := by
  rw [height_intCast_complex]
  simp [Int.norm_eq_abs]

theorem affineHeight_le_allow_zero_complex {ι κ : Type*} [Finite κ] {x : κ → ℂ}
    (hx : ∀ i, IsAlgebraic ℚ (x i)) {y : ι → ℂ} (h : ∀ i, y i ∈ insert 0 (Set.range x)) :
    affineHeight y ≤ affineHeight x := by
  have hy : ∀ i, IsAlgebraic ℚ (y i) := fun i => by
    rcases h i with h | ⟨j, h⟩
    · rw [h]; exact isAlgebraic_zero
    · rw [← h]; exact hx j
  let x' : κ → Qb := fun j => lift (x j) (hx j)
  let y' : ι → Qb := fun j => lift (y j) (hy j)
  have ex : x = fun j => Qb.val (x' j) := rfl
  have ey : y = fun j => Qb.val (y' j) := rfl
  rw [ex, ey, affineHeight_map, affineHeight_map]
  refine affineHeight_le_allow_zero (Set.finite_range x') fun i => ?_
  rcases h i with h | ⟨j, h⟩
  · left; exact Subtype.ext h
  · right; exact ⟨j, Subtype.ext h⟩

theorem projectiveHeight_le_affineHeight_complex {ι : Type*} {x : ι → ℂ}
    (hx : ∀ i, IsAlgebraic ℚ (x i)) : projectiveHeight x ≤ affineHeight x := by
  let x' : ι → Qb := fun j => lift (x j) (hx j)
  have ex : x = fun j => Qb.val (x' j) := rfl
  rw [ex, affineHeight_map, projectiveHeight_map]
  exact projectiveHeight_le_affineHeight x'

theorem affineHeight_of_one_complex {ι : Type*} [Finite ι] {x : ι → ℂ}
    (hx : ∀ i, IsAlgebraic ℚ (x i)) {i₀ : ι} (h1 : x i₀ = 1) :
    affineHeight x = projectiveHeight x := by
  let x' : ι → Qb := fun j => lift (x j) (hx j)
  have ex : x = fun j => Qb.val (x' j) := rfl
  rw [ex, affineHeight_map, projectiveHeight_map]
  exact affineHeight_of_one ⟨i₀, Subtype.ext h1⟩

/-! ## Integer linear forms -/

variable {σ : Type} [Fintype σ]

/-- The integer linear form `a` evaluated at `w`. -/
def lf (a : σ → ℤ) (w : σ → ℂ) : ℂ := ∑ i, (a i : ℂ) * w i

theorem isAlgebraic_lf (a : σ → ℤ) {w : σ → ℂ} (hw : ∀ i, IsAlgebraic ℚ (w i)) :
    IsAlgebraic ℚ (lf a w) :=
  isAlgebraic_sum _ fun i => isAlgebraic_mul (isAlgebraic_intCast _) (hw i)

/-- `h(∑ aᵢ wᵢ) ≤ log |σ| + |σ| (log A + h(1 : w))` for `|aᵢ| ≤ A`, `A ≥ 1`. -/
theorem height_lf_le (a : σ → ℤ) {w : σ → ℂ} (hw : ∀ i, IsAlgebraic ℚ (w i)) {A : ℝ}
    (hA : 1 ≤ A) (ha : ∀ i, |(a i : ℝ)| ≤ A) :
    height (lf a w) ≤ log (Fintype.card σ) + Fintype.card σ * (log A + affineHeight w) := by
  refine (height_sum_le_complex _ fun i => isAlgebraic_mul (isAlgebraic_intCast _) (hw i)).trans ?_
  rw [Finset.card_univ]
  gcongr
  have hi : ∀ i ∈ (Finset.univ : Finset σ), height ((a i : ℂ) * w i) ≤ log A + affineHeight w :=
    fun i _ => by
      refine (height_mul_le_complex (isAlgebraic_intCast _) (hw i)).trans ?_
      gcongr
      · refine (height_intCast_le _).trans (log_le_log (by positivity) (max_le hA (ha i)))
      · exact height_le_affineHeight_complex hw i
  refine (Finset.sum_le_sum hi).trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Masser's Lemma 11, the root bound: if `∑ wᵢ k^(e i) = 0` for a natural number `k`, an
injective exponent map `e` and an algebraic `w` with a coordinate `1`, then
`log k ≤ log 2 + h(w)`. -/
theorem log_le_of_eval_eq_zero {w : σ → ℂ} (hw : ∀ i, IsAlgebraic ℚ (w i)) {i₀ : σ}
    (h1 : w i₀ = 1) {e : σ → ℕ} (he : Function.Injective e) {k : ℕ}
    (hk : ∑ i, w i * (k : ℂ) ^ e i = 0) :
    log (max 1 (k : ℝ)) ≤ log 2 + projectiveHeight w := by
  classical
  let p : Polynomial ℂ := ∑ i, Polynomial.C (w i) * Polynomial.X ^ e i
  have hcoeff : ∀ n, p.coeff n = ∑ i, if n = e i then w i else 0 := fun n => by
    simp [p, Polynomial.finsetSum_coeff]
  have hcoeff' : ∀ n, p.coeff n ∈ insert 0 (Set.range w) := fun n => by
    rw [hcoeff]
    by_cases h : ∃ i, n = e i
    · obtain ⟨i, rfl⟩ := h
      right
      refine ⟨i, ?_⟩
      rw [Finset.sum_eq_single i
        (fun j _ hj => by simp only [ite_eq_right_iff]; exact fun h => absurd (he h).symm hj)
        (by simp)]
      simp
    · left
      simp only [not_exists] at h
      exact Finset.sum_eq_zero fun i _ => by simp [h i]
  have hp0 : p ≠ 0 := fun h => by
    have := hcoeff' (e i₀)
    have h' : p.coeff (e i₀) = 1 := by
      rw [hcoeff, Finset.sum_eq_single i₀
        (fun j _ hj => by simp only [ite_eq_right_iff]; exact fun h => absurd (he h).symm hj)
        (by simp)]
      simp [h1]
    rw [h, Polynomial.coeff_zero] at h'
    exact zero_ne_one h'
  have hpa : ∀ n, IsAlgebraic ℚ (p.coeff n) := fun n => by
    rcases hcoeff' n with h | ⟨j, h⟩
    · rw [h]; exact isAlgebraic_zero
    · rw [← h]; exact hw j
  have hroot : p.IsRoot (k : ℂ) := by
    simp [p, Polynomial.IsRoot, Polynomial.eval_finsetSum, hk]
  have hb := (root_bounds hp0 hpa hroot).2.2
  have hk' : height (k : ℂ) = log (max 1 (k : ℝ)) := by
    have := height_intCast_complex (k : ℤ)
    simpa [Int.norm_natCast] using this
  rw [← hk']
  refine hb.trans ?_
  gcongr
  refine (projectiveHeight_le_affineHeight_complex hpa).trans ?_
  refine (affineHeight_le_allow_zero_complex hw hcoeff').trans ?_
  rw [affineHeight_of_one_complex hw h1]

end

end SectionConjecture.Masser.S8a
