import SectionConjecture.LogBound.BoundaryCosts.Book

/-!
# A uniform allowance before selecting a marked schedule

Theorem 19.1, §23.8 and Proof-NativePanel §3. The cap B on the full distances
must already be known at the chosen time. Neither the phase allowance nor the
regime accuracy uses a choice of schedule, cloud or chart.
-/

namespace SectionConjecture.LogBound.PassiveWindows

noncomputable section

open ProductDisks Construction

/-- Source error at tolerance σ. Reserve the same amount again to pass from
the full geometric readings to the rank distances. -/
def allowance (σ B : ℝ) : ℝ := min 1 ((σ / 2) ^ 2 / (1 + 2 * B)) / 4

variable {σ B : ℝ}

theorem allowance_pos (hσ : 0 < σ) (hB : 0 ≤ B) : 0 < allowance σ B := by
  unfold allowance
  positivity

/-- Both fees together suffice for the second moment estimate at σ itself. -/
theorem allowance_fee (hσ : 0 < σ) (hB : 0 ≤ B) :
    (allowance σ B + allowance σ B) * (allowance σ B + allowance σ B + 2 * B) ≤
      (σ - σ / 2) ^ 2 := by
  let a := min 1 ((σ / 2) ^ 2 / (1 + 2 * B))
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1 := min_le_left _ _
  have hu : a * (1 + 2 * B) ≤ (σ / 2) ^ 2 :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < 1 + 2 * B)).mp (min_le_right _ _)
  calc
    _ ≤ a * (1 + 2 * B) := by
      change (a / 4 + a / 4) * (a / 4 + a / 4 + 2 * B) ≤ _
      exact mul_le_mul (by linarith) (by linarith) (by positivity) ha.le
    _ ≤ (σ - σ / 2) ^ 2 := by rwa [show σ - σ / 2 = σ / 2 by ring]

/-- Half of the book threshold leaves room for vanishing errors. Clip length,
depth and the upper exponent are supplied by the physical construction. -/
def nativeRegime (h d : ℕ) (hσ : 0 < σ) (hB : 0 ≤ B)
    {L C βmax : ℝ} (hL : 0 < L) (hC : 0 < C) (hm : βmax < 1) : Regime where
  L := L
  C := C
  βmax := βmax
  span := hL
  depth := hC
  upper := hm
  ε := Book.accuracy (allowance σ B / 4 / 2) (5 * Request.count h d) / 2
  pos := by
    have ha := allowance_pos hσ hB
    exact half_pos (Book.accuracy_pos (by positivity) (Book.groups_pos h d))

theorem nativeRegime_small (h d : ℕ) (hσ : 0 < σ) (hB : 0 ≤ B)
    {L C βmax : ℝ} (hL : 0 < L) (hC : 0 < C) (hm : βmax < 1) :
    (nativeRegime h d hσ hB hL hC hm).ε ≤
      Book.accuracy (allowance σ B / 4 / 2) (5 * Request.count h d) := by
  have ha := allowance_pos hσ hB
  exact half_le_self (Book.accuracy_pos (by positivity) (Book.groups_pos h d)).le

end
end SectionConjecture.LogBound.PassiveWindows
