import SectionConjecture.LogBound.Volume.Tails

/-!
# Two operands on the full list of measurements

Lemma 22.1 (`lem:compile5`) and §23.7. Use one scale and
one pair of actual operands per entry. Keep the varying lattice
at that entry when reversing the directed test.
-/

open OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice
open MeasureTheory Set Filter Topology

namespace SectionConjecture.LogBound.Volume

noncomputable section

open Flags

/-- A full list in the local metric. The lattice can depend on
the marking and window. -/
structure Operands (n : ℕ) where
  pos : 0 < n
  R : ℝ
  positive : 0 < R
  X : Fin n → Type*
  [lattice : ∀ i, Lattice (X i)]
  [book : ∀ i, Book (X i)]
  [metric : ∀ i, MetricSpace (X i)]
  [priced : ∀ i, Priced (X i)]
  x : ∀ i, X i
  y : ∀ i, X i

attribute [local instance] Operands.lattice Operands.book Operands.metric Operands.priced

namespace Operands

variable {n : ℕ} (a : Operands n)

/-- Reverse the test without changing the list of local spaces. -/
def reverse : Operands n := { a with x := a.y, y := a.x }

/-- The approximating distances in signal units. -/
def distances (i : Fin n) : ℝ := dist (a.x i) (a.y i) / a.R

/-- One direction of the row comparison at all thresholds. -/
def increment : Increment :=
  mean a.pos (fun i => directed a.positive (a.x i) (a.y i))

/-- Ordered increment in the form used in §22. -/
theorem formula (q : ℝ) :
    a.increment.F q = ∑ i, (n : ℝ)⁻¹ *
      ((vol (a.x i ⊔ shift (a.y i) (-(a.R * q))) - vol (a.x i)) / a.R) := by
  simp only [increment, mean, directed_eq]

/-- The two signs of relative position account for the full
mean square. -/
theorem distance :
    meanSq a.distances = a.increment.area + a.reverse.increment.area :=
  distance_formula a.pos a.positive a.x a.y

/-- A pointwise tail estimate uniform in the labels. -/
def Controlled (b : Decay) : Prop :=
  ∀ i, b.Controls a.R (a.x i) (a.y i)

/-- Pass a normalized square tail bound to the integral with no
loss depending on the length of the list. -/
theorem tail_le {b : Decay} (ha : a.Controlled b) {M ε : ℝ}
    (hM : 0 ≤ M) (hb : b.start ≤ M) (he : b.bound M ^ 2 ≤ 2 * ε) :
    (∫ q in Ioi M, a.increment.F q) ≤ ε := by
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 2)
  rw [increment, tail_formula _ _ _ _ hM, meanSq]
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast a.pos.ne'
  calc
    _ ≤ ∑ _i : Fin n, (n : ℝ)⁻¹ * (2 * ε) := by
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (pow_le_pow_left₀ (div_nonneg (tail_nonneg ..) a.positive.le)
        (ha i M hb) 2).trans he
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ hn, one_mul]

end Operands

end
end SectionConjecture.LogBound.Volume
