import SectionConjecture.LogBound.MeasuredFlags.Probes

/-!
# Transferring the original means through strict simultaneous tests

Theorem 19.1 (`thm:pair5`) and §23.8. Compute the targets
with the original weights on the entire population. Use a fixed
number of good representatives to realize the charts, preserving
both coordinates of every probe at the standard part.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.MeasuredFlags

noncomputable section

open Active Active.Stage Flags DigitBlocks
open FlagLimits (Part fromSquares)

variable {h d : ℕ} {u v w : ℕ → ℕ} {c n t : ℕ} {U : Ultrafilter (Stage u v c)}
variable {Γ : ℕ → Type*} {s : ∀ i, WeightedSample (Γ i) n}
variable {p : Diagram h d} [∀ k, Alphabet (p.A k)] [∀ k, Alphabet (p.B k)]
variable {a : ℕ → Registers} [∀ k, Alphabet (a k).A] [∀ k, Alphabet (a k).B]

/-- Decode the coordinates of all requests with the square root
only on the geometric term. -/
def targets (m : ℕ → Coordinates h d → ℝ) (i : ℕ) : Targets h d where
  anchor ν j := m i (Reference.probe ν j, .anchor)
  geometric ν j := Real.sqrt (m i (Reference.probe ν j, .distance))

/-- If the slots give the correct squared measurements at the
standard part, one set of charts gives the actual RMS readings. -/
theorem Probes.reads {X : Points p.r w u v c} {Y : Points a w u v c}
    {x : Stage u v c → Fin n → Coordinates h d → ℝ} {m : ℕ → Coordinates h d → ℝ}
    (b : Probes p s X Y U t x) (hU : Tendsto Stage.world U.toFilter World.good)
    (hm : ∀ j, Evaluates U (fun i => m i j) (fun q =>
      ∑ i, WeightedSample.stageWeight s q i * x q i j)) :
    ∃ z : Charts p (paired p.r s X) (paired a s Y) U, z.Reads t (targets m) := by
  obtain ⟨z, hz⟩ := b.charts hU
  refine ⟨z, ⟨fun ν j => ?_, fun ν j => ?_⟩⟩
  · exact (hm (Reference.probe ν j, .anchor)).congr
      ((hz ν j).mono fun q hq => congrArg Reading.anchorSq hq.symm)
  · exact (Evaluates.sqrt hU (hm (Reference.probe ν j, .distance))).congr
      ((hz ν j).mono fun q hq => congrArg Reading.rms hq.symm)

/-- The ordinary measurements of each selected index read at q. -/
def slots (s : ∀ i, WeightedSample (Γ i) n) (x : ∀ i, Γ i → Coordinates h d → ℝ)
    (q : Stage u v c) (j : Fin n) (k : Coordinates h d) : ℝ :=
  q.read fun i => x i ((s i).index j) k

/-- Select a single bounded list of good representatives before
choosing the registers. Given pointwise probes on this list, the
strict comparison on the original means passes to the charts.
The ordinary test may use all coordinates simultaneously. -/
theorem Population.joint [∀ i, Fintype (Γ i)]
    (D : Population Γ) (x : ∀ i, Γ i → Coordinates h d → ℝ) (G : ∀ i, Set (Γ i))
    (hU : Tendsto Stage.world U.toFilter World.good) (hz : PreservesZero U (indices hU))
    {B : ℕ → ℝ} (hd : ∀ᶠ i in indices hU, ∀ a b j, |x i a j - x i b j| ≤ B i)
    (hm : ∀ᶠ i in indices hU, D.loss G i < 1)
    (ht : Tendsto (fun i => D.loss G i * B i) (indices hU) (𝓝 0))
    (hb : ∀ j, ∃ C : ℝ, ∀ᶠ i in indices hU, ∀ a ∈ G i, |x i a j| ≤ C) :
    ∃ s : ∀ i, WeightedSample (Γ i) (Fintype.card (Coordinates h d) + 1),
      (∀ᶠ i in indices hU, ∀ j, (s i).index j ∈ G i) ∧
      ∀ (X : Points p.r w u v c) (Y : Points a w u v c),
        Probes p s X Y U t (slots s x) →
        ∃ z : Charts p (paired p.r s X) (paired a s Y) U,
          ∀ (ok : ℕ → Targets h d → ℝ → Prop),
            (∀ ε : ℝ, 0 < ε → ∀ᶠ i in indices hU, ok i (targets (D.mean x) i) ε) →
              z.Local t ok := by
  obtain ⟨s, hs, he⟩ := D.select_readings x G hU hz hd hm ht hb
  refine ⟨s, hs, fun X Y h => ?_⟩
  obtain ⟨z, hread⟩ := h.reads (m := D.mean x) hU he
  exact ⟨z, fun _ ho => hread.local_of_eventually hU ho⟩

end
end SectionConjecture.LogBound.MeasuredFlags
