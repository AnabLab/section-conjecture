import SectionConjecture.LogBound.Requests
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# The five distances in (17.3)

Only an ordinary triangle inequality and the squared-distance inequality
at three midpoints are needed on the receiving side. We keep the numerator
of the reading throughout, so passing to a weighted family is linear.
-/

namespace SectionConjecture.LogBound

/-- Which of the five readings? Only V has the reversed comparison sign. -/
inductive Test where
  | H | F | E | graph | V
  deriving DecidableEq

open Test

instance : Fintype Test := ⟨{H, F, E, graph, V}, by intro x; cases x <;> simp⟩

/-- Numerator of the reading in §15, equal to twice the time times `b_z`. -/
noncomputable def gain {X : Type*} [PseudoMetricSpace X] (c z x : X) : ℝ :=
  dist c x ^ 2 - dist z x ^ 2

variable {X : Type*} [PseudoMetricSpace X]

/-- The origin, time-t point and time-2t point of a single template ray.
Zero speed is allowed. -/
structure Doubled (c x x₂ : X) : Prop where
  far : dist c x₂ = 2 * dist c x
  step : dist x x₂ = dist c x

theorem Doubled.gain_le {c x x₂ : X} (h : Doubled c x x₂) (z : X) :
    2 * gain c z x ≤ gain c z x₂ := by
  have htri := dist_triangle z x x₂
  rw [h.step] at htri
  have hsq := pow_le_pow_left₀ dist_nonneg htri 2
  unfold gain
  rw [h.far]
  linarith only [hsq, sq_nonneg (dist z x - dist c x)]

/-- The CAT(0) midpoint inequality, with equality for the cold anchor in
the same flat as the two rays. -/
structure FlatMid (c a b m : X) : Prop where
  convex : ∀ z, 4 * dist z m ^ 2 ≤
    2 * dist z a ^ 2 + 2 * dist z b ^ 2 - dist a b ^ 2
  anchor : 4 * dist c m ^ 2 =
    2 * dist c a ^ 2 + 2 * dist c b ^ 2 - dist a b ^ 2

/-- The geometric output of Lemma 15.1 (`lem:convolution`).
The midpoint concerns the two points at double time. -/
def Convolution (c x y m : X) : Prop :=
  ∃ x₂ y₂, Doubled c x x₂ ∧ Doubled c y y₂ ∧ FlatMid c x₂ y₂ m

/-- Equation (15.1) (`eq:combine`), with the positive common denominator cleared. -/
theorem Convolution.combine {c x y m : X} (h : Convolution c x y m) (z : X) :
    gain c z x + gain c z y ≤ gain c z m := by
  obtain ⟨a, b, ha, hb, hm⟩ := h
  have havg : gain c z a + gain c z b ≤ 2 * gain c z m := by
    unfold gain
    linarith only [hm.convex z, hm.anchor]
  linarith only [ha.gain_le z, hb.gain_le z, havg]

/-- The parentheses of Lemma 16.1 (`lem:slot`), represented by two
intermediate points. These are all template conditions independent of z. -/
def Template (c : X) (r : Test → X) : Prop :=
  ∃ w u, Convolution c (r H) (r F) w ∧ Convolution c (r E) w u ∧
    Convolution c (r graph) u (r V)

/-- Theorem 16.2 (`thm:metric`), equation (16.1) (`eq:fivemetric`). -/
theorem Template.five {c : X} {r : Test → X} (hr : Template c r) (z : X) :
    gain c z (r H) + gain c z (r F) + gain c z (r E) + gain c z (r graph) ≤
      gain c z (r V) := by
  obtain ⟨w, u, h₁, h₂, h₃⟩ := hr
  linarith only [h₁.combine z, h₂.combine z, h₃.combine z]

/-- Squared anchor distance and root mean square distance to the actual point. -/
structure Reading where
  anchorSq : ℝ
  rms : ℝ
  nonneg : 0 ≤ rms

def Reading.value (a : Reading) : ℝ := a.anchorSq - a.rms ^ 2

/-- All five readings come from the same finite family of points. A frame may
vary across the family, but each member has all five tests in a single space.
Allowing zero weights does not affect the conclusion. -/
def Realized (r : Test → Reading) : Prop :=
  ∃ (n : ℕ) (w : Fin n → ℝ) (X : Type) (_ : PseudoMetricSpace X)
    (c z : Fin n → X) (a : Fin n → Test → X),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ (∀ i, Template (c i) (a i)) ∧
    (∀ j, (r j).anchorSq = ∑ i, w i * dist (c i) (a i j) ^ 2) ∧
    (∀ j, (r j).rms ^ 2 = ∑ i, w i * dist (z i) (a i j) ^ 2)

/-- Taking the same mean for all terms of the theorem. -/
theorem Realized.five {r : Test → Reading} (h : Realized r) :
    (r H).value + (r F).value + (r E).value + (r graph).value ≤ (r V).value := by
  obtain ⟨n, w, Y, inst, c, z, a, hw, -, ha, hc, hz⟩ := h
  have he (j : Test) : (r j).value = ∑ i, w i * gain (c i) (z i) (a i j) := by
    simp only [Reading.value, hc, hz, gain, mul_sub, Finset.sum_sub_distrib]
  simp only [he, ← Finset.sum_add_distrib, ← mul_add]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((ha i).five (z i)) (hw i)

end SectionConjecture.LogBound
