import SectionConjecture.LogBound.MeasuredFlags.Table
import SectionConjecture.LogBound.MeasuredFlags.Trace

/-!
# One family for all five references

Theorem 17.4 (`thm:short`) and (17.3). The common samples for
the four common references are literally identical. The chart for
V may vary with the request, on these same points.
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

variable {u v w : ℕ → ℕ} {c N h d : ℕ} {U : Ultrafilter (Stage u v c)}
variable {hU : Tendsto Stage.world U.toFilter World.good}
variable (p : Diagram h d) [∀ k, Alphabet (p.A k)] [∀ k, Alphabet (p.B k)]
variable {a : ℕ → Registers} [∀ k, Alphabet (a k).A] [∀ k, Alphabet (a k).B]
variable {P : States p.r w u v c} {Q : States a w u v c}

/-- The measured representatives and probes precede the choice of
reading time. The V flag uses the hyperplane of the given request. -/
structure Charts (P : States p.r w u v c) (Q : States a w u v c)
    (U : Ultrafilter (Stage u v c)) where
  centre : FlagLimits.Sampling P.both U
  arc : FlagLimits.Sampling Q.both U
  H : Run arc (Steps.H a)
  F : Run centre (Steps.F p)
  E : Run centre (Steps.E p.r)
  graph : Run centre (Steps.graph p.r)
  V : ∀ ν, Run centre (Steps.V p ν)

/-- Choose once on the original ultrafilter, simultaneously for
every requested reference. -/
theorem charts (P : States p.r w u v c) (Q : States a w u v c)
    (hU : Tendsto Stage.world U.toFilter World.good) :
    Nonempty (Charts p P Q U) := by
  obtain ⟨l⟩ := P.sampling U
  obtain ⟨r⟩ := Q.sampling U
  exact ⟨l, r, (run hU r (Steps.H a)).some, (run hU l (Steps.F p)).some,
    (run hU l (Steps.E p.r)).some, (run hU l (Steps.graph p.r)).some,
    fun ν => (run hU l (Steps.V p ν)).some⟩

namespace Charts

variable {p} (z : Charts p P Q U)

/-- The actual stage-wise readings of the measured charts. -/
def raw (ν : Request h d) : Test → ℕ → Stage u v c → Reading
  | .H => z.H.target
  | .F => z.F.target
  | .E => z.E.target
  | .graph => z.graph.target
  | .V => (z.V ν).target

/-- Even before the outer limit, the common probes F, E and the
graph are independent of ν. The same holds for the arc probe. -/
theorem fixed (ν μ : Request h d) (j : Test) (hj : j ≠ .V) :
    z.raw ν j = z.raw μ j := by
  cases j <;> first | rfl | contradiction

/-- Uniform bound with a maximum number of digit cuts chosen before
the diagram. The case of a single interval uses four levels for V. -/
theorem measured (x : Values P hU) (y : Values Q hU)
    (b : Ready P hU N) (g : Ready Q hU N) {s : ℕ} (hs : p.s ≤ s)
    (ν : Request h d) (j : Test) :
    Trace U (cap (s + 4) N) ((table p x y).lengths ν j) (z.raw ν j) := by
  cases j with
  | H => exact trace z.H g (show 1 ≤ s + 4 by omega) (report_H p x y g)
  | F => exact trace z.F b (show p.s + 2 ≤ s + 4 by omega) (report_F p x y b)
  | E => exact trace z.E b (show 1 ≤ s + 4 by omega) (report_E p x y b)
  | graph => exact trace z.graph b (show 1 ≤ s + 4 by omega) (report_graph p x y b)
  | V => exact trace (z.V ν) b (show p.s + 4 ≤ s + 4 by omega) (report_V p x y b ν)

end Charts

end
end SectionConjecture.LogBound.MeasuredFlags
