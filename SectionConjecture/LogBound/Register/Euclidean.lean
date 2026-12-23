import SectionConjecture.LogBound.Ranks.Pair

/-!
# Two-step Euclidean readings from a bounded restriction length

At the end of §15 (`sec:metric`), the only use of the two-subgroup
readings is to give supermodularity. Conversely, once supermodularity
has been proved by the exact sequence, its numerical certificate
`Ranks.Pair` can be realized on a Euclidean two-step flag. The
orthogonal parts have squared norms m(join) − m(meet) and m(meet).
Their speeds are one and two. These readings are used only for the
subgroup inequality. The five comparisons use the actual point.
-/

open Filter Topology

namespace SectionConjecture.LogBound.Register.Euclidean

open Flags Ranks

noncomputable section

/-- Normalized single-coordinate increment. -/
def single (a : ℝ) (t : ℕ) : ℝ := a - (a / 2) / t

theorem limit (a : ℝ) : Tendsto (single a) atTop (𝓝 a) := by
  change Tendsto (fun t : ℕ => a - a / 2 / t) atTop (𝓝 a)
  simpa only [sub_zero] using
    (tendsto_const_nhds (x := a)).sub (tendsto_natCast_atTop_atTop.const_div_atTop (a / 2))

/-- Distance to the point at unit height in both directions. -/
def two (s i : ℝ) (t : ℕ) : Reading where
  anchorSq := (t : ℝ) ^ 2 * (s - i) + (2 * (t : ℝ)) ^ 2 * i
  rms := Real.sqrt (((t : ℝ) - 1) ^ 2 * (s - i) + (2 * (t : ℝ) - 1) ^ 2 * i)
  nonneg := Real.sqrt_nonneg _

variable {s i a b N : ℝ} {t T : ℕ}

theorem square (hi : 0 ≤ i) (hs : i ≤ s) (t : ℕ) :
    (two s i t).rms ^ 2 =
      ((t : ℝ) - 1) ^ 2 * (s - i) + (2 * (t : ℝ) - 1) ^ 2 * i :=
  Real.sq_sqrt (add_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hs))
    (mul_nonneg (sq_nonneg _) hi))

theorem combine (hi : 0 ≤ i) (hs : i ≤ s) (h : a + b ≤ s + i) (ht : 0 < t) :
    single a t + single b t ≤ rate t (two s i t) := by
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have m := mul_nonneg (show 0 ≤ 2 * (t : ℝ) - 1 by linarith only [ht'])
    (sub_nonneg.mpr h)
  rw [rate, Reading.value, square hi hs]
  simp only [two, single]
  field_simp
  linarith only [m, hi]

theorem segment (hi : 0 ≤ i) (hs : i ≤ s) (ht : t < T) :
    Segment t T s (two s i t) (two s i T) := by
  have hp : (T : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_le t |>.trans_lt ht).ne'
  constructor
  · simp only [two]
    field_simp
  · rw [square hi hs, square hi hs]
    apply le_of_eq
    simp only [two]
    field_simp
    ring

def lengths (s i : ℝ) : ℕ → ℝ
  | 0 | 1 => s
  | 2 => i
  | _ => 0

def pieces (a b : ℝ) : ℕ → ℝ
  | 1 => a
  | 2 => b
  | _ => 0

/-- Realization of the numerical grading at the sum and intersection. -/
def geometry (hi : 0 ≤ i) (hs : i ≤ s) (hn : s ≤ N) (t : ℕ) :
    Geometric t N (s + i) (two s i t) where
  b := 2
  length := lengths s i
  stop := rfl
  total := by simp [Finset.sum_range_succ, lengths]
  cold := s
  cold_nonneg := hi.trans hs
  cold_le := hn
  ray := two s i
  segment := fun _ ht => segment hi hs ht
  single := fun j => single (lengths s i j)
  limit := fun _ _ => limit _
  nested := by
    intro T ht
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    exact combine hi hs le_rfl (Nat.zero_le t |>.trans_lt ht)
  anchor := pieces ((t : ℝ) ^ 2 * (s - i)) ((2 * (t : ℝ)) ^ 2 * i)
  residual := pieces (s - i) i
  nonneg := by
    intro j hj
    interval_cases j
    · exact le_rfl
    · exact sub_nonneg.mpr hs
    · exact hi
  decompose := by simp [Finset.sum_range_succ, pieces, two]
  grading := by
    rw [square hi hs]
    apply le_of_eq
    simp [Finset.sum_range_succ, lengths, pieces]
    ring

/-- Build the `Pair` field of `Ranks.CommonData` from boundedness and
the exact-sequence length inequality. -/
def pair {α : Type} [Lattice α] {m : α → ℝ} (hm : Length m)
    (hb : ∀ X, m X ∈ Set.Icc 0 N) : Pair m where
  mono := hm.mono
  one X := single (m X)
  limit X := limit (m X)
  two X Y := two (m (X ⊔ Y)) (m (X ⊓ Y))
  combine X Y _ ht := combine (hb _).1 (hm.mono inf_le_sup)
    ((hm.supermod X Y).trans_eq (add_comm ..)) ht
  cap := N
  geometric X Y t _ := geometry (hb (X ⊓ Y)).1 (hm.mono inf_le_sup) (hb (X ⊔ Y)).2 t

end

end SectionConjecture.LogBound.Register.Euclidean
