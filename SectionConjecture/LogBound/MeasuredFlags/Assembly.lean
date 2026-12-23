import SectionConjecture.LogBound.MeasuredFlags.FiniteStage
import SectionConjecture.LogBound.MeasuredFlags.Late

/-!
# Assembly with the successful arithmetic replicas

Lemmas 17.1–17.3, Theorems 17.4 and 19.1. The comparisons
can be supplied at fixed tolerances on the raw measured charts.
The choices of ordinary targets and of successful replicas are
made here after the charts and amplitudes have been fixed.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.MeasuredFlags

noncomputable section

open Ranks Flags DigitBlocks
open Active Active.Stage

variable {u v : ℕ → ℕ} {c N h d : ℕ} {U : Ultrafilter (Stage u v c)}
variable {hU : Tendsto Stage.world U.toFilter World.good}
variable {p : Diagram h d} [∀ k, Alphabet (p.A k)] [∀ k, Alphabet (p.B k)]
variable {a : ℕ → Registers} [∀ k, Alphabet (a k).A] [∀ k, Alphabet (a k).B]
variable {s : Survey} {r : s.Schedule} {g : Calibration r}
variable {P : States p.r r.scale u v c} {Q : States a r.scale u v c}
variable {R t b : ℕ} {η₀ δ : ℝ}

/-- Assemble the moving comparisons from one chart family. The
local tests refer only to ordinary existence inside rational boxes.
No limiting target or speed estimate is an input. -/
theorem system (l : indices hU = g.l) (A : g.Amplitudes)
    (B : Ready P hU N) (D : Ready Q hU N) (hs : p.s ≤ b)
    (x : Values P hU) (y : Values Q hU) (rows : Rows (table p x y) R η₀)
    (z : Charts p P Q U) (ho : z.Local t (Late A δ)) :
    Nonempty (System h d R t η₀ (cap (b + 4) N) δ) := by
  obtain ⟨e⟩ := z.result x y B D hs
  have hcap : Tendsto g.cap (indices hU) atTop := by rw [l]; exact g.grows
  obtain ⟨_, _, hf, he, hs'⟩ := e.approximate hU hcap ho
  obtain ⟨m⟩ := calculations A l (e.complex rows t) hf he hs'
  exact ⟨m.system⟩

/-- Reduction before choosing marginal limits, representatives or
charts. It suffices to prove the rank table and the local tests for
arbitrary choices on the prescribed register states. -/
theorem of_states (l : indices hU = g.l) (A : g.Amplitudes)
    (B : Ready P hU N) (D : Ready Q hU N) (hs : p.s ≤ b)
    (hr : ∀ (x : Values P hU) (y : Values Q hU), Nonempty (Rows (table p x y) R η₀))
    (ho : ∀ z : Charts p P Q U, z.Local t (Late A δ)) :
    Nonempty (System h d R t η₀ (cap (b + 4) N) δ) := by
  obtain ⟨x⟩ := B.values
  obtain ⟨y⟩ := D.values
  obtain ⟨z⟩ := charts p P Q hU
  exact system l A B D hs x y (hr x y).some z (ho z)

end
end SectionConjecture.LogBound.MeasuredFlags
