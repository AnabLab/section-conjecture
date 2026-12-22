import SectionConjecture.LogBound.Flags.Atlas
import SectionConjecture.LogBound.Flags.Presentation
import Mathlib.Analysis.Real.Sqrt

/-!
# Finite means in Theorem 19.1 (`thm:pair5`)

Fix the outer scale after taking the cloud limit. Enumerate the finite
set of lifts, markings and windows by one Fin n. A receiver gives one
point at each index for all five tests. A permutation is allowed in
comparing it with the common calculation. No product decomposition of
the point on a single window is used.
-/

namespace SectionConjecture.LogBound.Flags

open Test

noncomputable section

variable {n : ℕ}

/-- Normalized sum over the windows and markings of §19. -/
def meanSq (a : Fin n → ℝ) : ℝ := ∑ i, (n : ℝ)⁻¹ * a i ^ 2

/-- The root mean square of a vector of distances. -/
def rms (a : Fin n → ℝ) : ℝ := Real.sqrt (meanSq a)

lemma meanSq_nonneg (a : Fin n → ℝ) : 0 ≤ meanSq a :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (sq_nonneg _)

lemma rms_sq (a : Fin n → ℝ) : rms a ^ 2 = meanSq a :=
  Real.sq_sqrt (meanSq_nonneg a)

/-- Theorem 19.1, the exact matching at p. Relabelling a uniform
family after taking the window leaves its mean unchanged. -/
theorem rms_perm (a : Fin n → ℝ) (e : Equiv.Perm (Fin n)) :
    rms (a ∘ e) = rms a := by
  unfold rms meanSq
  exact congrArg Real.sqrt (Equiv.sum_comp e (fun i => (n : ℝ)⁻¹ * a i ^ 2))

/-- §23, accounting for the errors. This is the triangle inequality
on the full finite family. In particular its cost has no factor
depending on the number of windows. -/
theorem rms_add (a b : Fin n → ℝ) : rms (a + b) ≤ rms a + rms b := by
  have hn : 0 ≤ (n : ℝ)⁻¹ := by positivity
  unfold rms meanSq
  simp only [← Finset.mul_sum, Real.sqrt_mul hn, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  rw [Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]
  simp only [Pi.add_apply, add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  exact add_le_add_left (add_le_add_right
    (mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ a b) (by norm_num)) _) _

/-- The errors of the two endpoints of a distance are charged in
root mean square, as in §23 (`sec:choose5`). -/
theorem rms_close {a b : Fin n → ℝ} {ε : ℝ} (he : rms (a - b) ≤ ε) :
    |rms a - rms b| ≤ ε := by
  have h₁ := rms_add (a - b) b
  have h₂ := rms_add (b - a) a
  have hneg : rms (b - a) = rms (a - b) := by
    unfold rms meanSq
    simp only [← neg_sub a b, Pi.neg_apply, neg_sq]
  rw [sub_add_cancel] at h₁
  rw [hneg, sub_add_cancel] at h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A test distance after taking the finite window, with both
operand approximations at both places and the final geometric
distance at infinity. The same index need not designate the same
lift at the two places. -/
structure Window (n : ℕ) where
  actual : Fin n → ℝ
  finiteApprox : Fin n → ℝ
  infiniteApprox : Fin n → ℝ
  infinite : Fin n → ℝ
  geometric : Fin n → ℝ

/-- §23, the four links of the estimate costing 7σ in total.
The signed estimate is on the *means*. The reverse direction
is used only for V. There is no absolute value on the arc defect. -/
structure Window.Bounds (w : Window n) (j : Test) (σ : ℝ) : Prop where
  atFinite : rms (w.actual - w.finiteApprox) ≤ 2 * σ
  forward : j ≠ V → rms w.finiteApprox ≤ rms w.infiniteApprox + σ
  reverse : j = V → rms w.infiniteApprox ≤ rms w.finiteApprox + σ
  atInfinity : rms (w.infiniteApprox - w.infinite) ≤ 2 * σ
  realize : rms (w.infinite - w.geometric) ≤ 2 * σ

namespace Window.Bounds

variable {w : Window n} {j : Test} {σ : ℝ} (b : w.Bounds j σ)

include b in
theorem upper (hj : j ≠ V) : rms w.actual ≤ rms w.geometric + 7 * σ := by
  linarith only [(abs_le.mp (rms_close b.atFinite)).2, b.forward hj,
    (abs_le.mp (rms_close b.atInfinity)).2, (abs_le.mp (rms_close b.realize)).2]

include b in
theorem lower (hj : j = V) : rms w.geometric ≤ rms w.actual + 7 * σ := by
  linarith only [(abs_le.mp (rms_close b.atFinite)).1, b.reverse hj,
    (abs_le.mp (rms_close b.atInfinity)).1, (abs_le.mp (rms_close b.realize)).1]

end Window.Bounds

/-- The finite law of §19 before measuring the references. Each
atlas uses the same group and flag coordinates. Each z i is chosen
before the reference j. -/
structure Sample where
  p : Presentation
  [finite : Finite p.registers.AB]
  n : ℕ
  pos : 0 < n
  X : Type
  [metric : PseudoMetricSpace X]
  atlas : Fin n → Atlas p.registers.AB X (2 * (p.s+4))
  z : Fin n → X

attribute [instance] Sample.finite Sample.metric

namespace Sample

variable (s : Sample)

def reference (j : Test) (i : Fin s.n) : s.X :=
  (s.atlas i).ray (s.p.registers.reference j)

def distances (j : Test) (i : Fin s.n) := dist (s.z i) (s.reference j i)

def readings (j : Test) : Reading where
  anchorSq := meanSq fun i => dist (s.atlas i).cold (s.reference j i)
  rms := rms (s.distances j)
  nonneg := Real.sqrt_nonneg _

/-- A single law with the same weights and the same points for every test. -/
def law : Law s.readings where
  r := s.p.registers
  n := s.n
  w := fun _ => (s.n : ℝ)⁻¹
  nonneg := fun _ => by positivity
  mass := by
    have hn : (s.n : ℝ) ≠ 0 := by exact_mod_cast s.pos.ne'
    simp [nsmul_eq_mul, hn]
  X := s.X
  atlas := s.atlas
  z := s.z
  anchor _ := rfl
  rms j := rms_sq (s.distances j)

end Sample

/-- The matching of §19 (`eq:realproduct5`) and Lemma 21.5 (`lem:fixD`). At H the
window already uses the actual arc point. At all other tests the
permutation identifies it with the common point, including the
translation to the requested V. -/
structure Matched where
  sample : Sample
  w : Test → Window sample.n
  reindex : Equiv.Perm (Fin sample.n)
  arc : (w H).actual = sample.distances H
  common : ∀ j, j ≠ H → (w j).actual = sample.distances j ∘ reindex

theorem Matched.exact_rms (s : Matched) (j : Test) :
    (s.sample.readings j).rms = rms (s.w j).actual := by
  by_cases hj : j = H
  · subst j
    rw [s.arc]
    rfl
  · rw [s.common j hj, rms_perm]
    rfl

end
end SectionConjecture.LogBound.Flags
