import SectionConjecture.LogBound.RaySizes.Bounds
import SectionConjecture.LogBound.Realization.Lifts

/-!
# The geometric measurements of a lift and its anchors

Table (17.3), §§21.7 and 23.8. Every entry uses the original
probability law. The four common readings at infinity and the
one arc reading can vary with the lift. The anchor is fixed
by the subgroup orders of its argument.
-/

namespace SectionConjecture.LogBound.SignalReadings

noncomputable section
open Filter Topology Flags Realization MeasuredFlags RaySizes
open scoped Classical

variable {h d i : ℕ} {Γ : ℕ → Type} [∀ i, Fintype (Γ i)]
    (P : ℕ → Flags.Presentation) (k : ℕ → ℕ) (t : ℝ)
    (w : Population Γ) (G : ∀ i, Set (Γ i)) (x : ∀ i, Γ i → MeasuredFlags.Reference h d → ℝ)

/-- The request chooses which common V to use. All requests give
the same subgroup sizes as the corresponding arc V. -/
def test : MeasuredFlags.Reference h d → Test
  | .H => .H
  | .E => .E
  | .F => .F
  | .graph => .graph
  | .V _ => .V

/-- Coordinates before discarding bad lifts. The geometric distance
x is already measured in signal units. -/
def lifts : Lifts h d where
  Γ := Γ
  law := w
  good := G
  x i b z := match z.2 with
    | .anchor => cost ((P i).registers.reference (test z.1)) (2 * ((P i).s + 4)) (k i) t
    | .distance => (x i b z.1) ^ 2

/-- The anchor is fixed before choosing any successful rotation. -/
theorem recorded (ν : Request h d) (a : Test) (b : Γ i) :
    (lifts P k t w G x).x i b (MeasuredFlags.Reference.probe ν a, .anchor) =
      cost ((P i).registers.reference a) (2 * ((P i).s + 4)) (k i) t := by
  cases a <;> rfl

/-- The height bound for the lift population only needs a bound
on the geometric distances, the register orders and the common
number of digit intervals. -/
theorem regular [∀ i, Finite (P i).registers.AB] {l : Filter ℕ}
    {N b : ℕ} {C : ℝ} (hk : ∀ᶠ i in l, 1 < k i)
    (hs : ∀ᶠ i in l, (P i).s ≤ b)
    (hr : ∀ᶠ i in l, Nat.card (P i).registers.AB ≤ (k i) ^ N)
    (hx : ∀ᶠ i in l, ∀ a j, (x i a j) ^ 2 ≤ C)
    (hg : Tendsto (w.loss G) l (𝓝 0)) : (lifts P k t w G x).Regular l := by
  refine ⟨⟨max C (t ^ 2 * (N * ((2 * (b + 4) : ℕ) : ℝ) ^ 2)), ?_⟩, hg⟩
  filter_upwards [hk, hs, hr, hx] with i hi hb ho he
  rintro a ⟨z, _ | _⟩
  · let D := (P i).registers.reference (test z)
    change cost D _ _ _ ∈ _
    refine ⟨?_, le_max_of_le_right ((cost_le D _ t hi ho).trans ?_)⟩
    · have hlog := Real.log_natCast_nonneg (k i)
      apply mul_nonneg (div_nonneg (sq_nonneg _) hlog)
      exact Finset.sum_nonneg fun j _ => mul_nonneg (by positivity)
        (Real.log_natCast_nonneg _)
    · have hcap : ((2 * ((P i).s + 4) : ℕ) : ℝ) ≤ ((2 * (b + 4) : ℕ) : ℝ) := by
        exact_mod_cast show 2 * ((P i).s + 4) ≤ 2 * (b + 4) by omega
      gcongr
  · exact ⟨sq_nonneg _, le_max_of_le_left (he a z)⟩

end
end SectionConjecture.LogBound.SignalReadings
