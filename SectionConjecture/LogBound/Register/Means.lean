import SectionConjecture.LogBound.Register.States

/-!
# Common averages of restriction lengths

Theorem 17.4 (`thm:short`). At a given stage every subgroup uses
the same weights and the same points. Different stages may use
different family sizes. There is no cardinality loss.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.Register

open Active Active.Stage Ranks

noncomputable section

variable {A : ℕ → Type} [∀ j, AddCommGroup (A j)] [∀ j, Alphabet (A j)]
variable {u v : ℕ → ℕ} {c : ℕ}
variable {X Y : Restrictions A}

/-- A fixed family across requests. Only the first `n q` states are
used at a given stage q. -/
structure Ensemble (A : ℕ → Type) [∀ j, AddCommGroup (A j)] [∀ j, Alphabet (A j)]
    (u v : ℕ → ℕ) (c : ℕ) where
  points : ℕ → Family A u v c
  n : Stage u v c → ℕ
  weight : ∀ q, Fin (n q) → ℝ
  nonneg : ∀ q j, 0 ≤ weight q j
  total : ∀ q, ∑ j, weight q j = 1

def single (x : Family A u v c) : Ensemble A u v c where
  points _ := x
  n _ := 1
  weight _ _ := 1
  nonneg _ _ := zero_le_one
  total _ := by simp

variable (D : Ensemble A u v c)

def mean (q : Stage u v c) (f : Family A u v c → ℝ) : ℝ :=
  ∑ j, D.weight q j * f (D.points j.val)

theorem mean_le (q : Stage u v c) {a b : Family A u v c → ℝ} (h : ∀ x, a x ≤ b x) :
    mean D q a ≤ mean D q b :=
  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h _) (D.nonneg q j)

theorem mean_const (q : Stage u v c) (z : ℝ) : mean D q (fun _ => z) = z := by
  rw [mean, ← Finset.sum_mul, D.total, one_mul]

theorem mean_add (q : Stage u v c) (a b : Family A u v c → ℝ) :
    mean D q (fun x => a x + b x) = mean D q a + mean D q b := by
  simp only [mean, mul_add, Finset.sum_add_distrib]

def reading (X : Restrictions A) (q : Stage u v c) : ℝ :=
  mean D q (fun x => Single.reading x X q)

theorem reading_single (x : Family A u v c) (X : Restrictions A) (q : Stage u v c) :
    reading (single x) X q = Single.reading x X q := by
  change (∑ _i : Fin 1, 1 * Single.reading x X q) = _
  simp

variable {U : Filter (Stage u v c)} (hU : Tendsto Stage.world U World.good)

include hU

theorem bounded {N : ℝ} (hc : ∀ᶠ q in U, Fits (M := q.world) u A q.i N)
    (X : Restrictions A) : ∀ᶠ q in U, reading D X q ∈ Set.Icc 0 N := by
  filter_upwards [Single.limited hU hc X] with q h
  unfold reading
  constructor
  · rw [← mean_const D q 0]
    exact mean_le D q (fun x => (h x).2.1)
  · rw [← mean_const D q N]
    exact mean_le D q (fun x => (h x).2.2)

theorem order {N : ℝ} (hc : ∀ᶠ q in U, Fits (M := q.world) u A q.i N)
    (h : X ≤ Y) : ∀ᶠ q in U, reading D X q ≤ reading D Y q :=
  (Single.order hU hc h).mono fun q a => mean_le D q a

theorem balance {N : ℝ} (hc : ∀ᶠ q in U, Fits (M := q.world) u A q.i N)
    (X Y : Restrictions A) :
    ∀ᶠ q in U, reading D X q + reading D Y q ≤
      reading D (X ⊓ Y) q + reading D (X ⊔ Y) q := by
  filter_upwards [Single.balance hU hc X Y] with q a
  unfold reading
  rw [← mean_add, ← mean_add]
  exact mean_le D q a

theorem hot {N : ℝ} (hc : ∀ᶠ q in U, Fits (M := q.world) u A q.i N)
    (h : X ≤ Y) {r : ℝ} (hx : Tendsto (indexCost u X Y) (indices hU) (𝓝 r)) :
    ∀ᶠ q in U, reading D Y q ≤ reading D X q + q.read (indexCost u X Y) := by
  filter_upwards [Single.hot hU hc h hx] with q a
  unfold reading
  rw [← mean_const D q (q.read _), ← mean_add]
  exact mean_le D q a

end

end SectionConjecture.LogBound.Register
