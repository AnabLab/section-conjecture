import SectionConjecture.LogBound.MeasuredFlags.Result
import SectionConjecture.LogBound.FlagLimits.Ordinary

/-!
# Complex data for the ordinary comparison

Lemmas 17.1 and 17.3, Theorems 17.4 and 19.1. Separate the
rank estimates on the actual measured lengths from the comparison
between finite targets and measured charts.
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
variable {p : Diagram h d} [∀ k, Alphabet (p.A k)] [∀ k, Alphabet (p.B k)]
variable {a : ℕ → Registers} [∀ k, Alphabet (a k).A] [∀ k, Alphabet (a k).B]
variable {P : States p.r w u v c} {Q : States a w u v c}

variable {z : Charts p P Q U} {x : Values P hU} {y : Values Q hU}
variable {t R s : ℕ} {C η₀ δ : ℝ}

/-- The two parts of the rank table on this one set of marginal
lengths. The active length has the prescribed lower bound. -/
structure Rows {α : Type} (m : Readings h d α) (R : ℕ) (η₀ : ℝ) where
  b : Hodge h d R
  η : ℝ
  interval : η₀ ≤ η ∧ η ≤ 1
  upper : Upper m b.costs η
  induced : Induced m b.costs η

namespace Charts

/-- Both discrepancies at the requested time are measured before
choosing any limit of the chart profiles. -/
structure Tracks (z : Charts p P Q U) (t : ℕ) (f : ℕ → Targets h d) : Prop where
  anchor : ∀ ν j, FlagLimits.Tracks U (fun i => (f i).anchor ν j)
    fun q => (z.raw ν j t q).anchorSq
  distance : ∀ ν j, FlagLimits.Tracks U (fun i => (f i).geometric ν j)
    fun q => (z.raw ν j t q).rms

namespace Result

variable (e : z.Result (table p x y).lengths C) (b : Rows (table p x y) R η₀)

/-- The geometry is determined on the same common lattice as the
rank table. The maps to the paired labels use w only once. -/
def complex (t : ℕ) : ComplexData h d R t η₀ C ((indices hU).map w) where
  A := p.A
  a := table p x y
  common := MeasuredFlags.common p x y
  b := b.b
  η := b.η
  interval := b.interval
  upper := b.upper
  induced := b.induced
  g := e.g t
  fixed ν μ j _ hj := e.fixed t ν μ j hj
  positive := e.positive
  speed := e.speed t
  geometric := e.geometric t

/-- The finite comparisons refer to the same measurements, even
when the targets are merely approximations at fixed time. -/
theorem limits {f : ℕ → Targets h d} (hf : z.Tracks t f) :
    Limits (indices hU) f (e.complex b t).g where
  anchor ν j := (hf.anchor ν j).tendsto hU (e.anchor t ν j)
  geometric ν j := (hf.distance ν j).tendsto hU (e.rms t ν j)

end Result
end Charts

end
end SectionConjecture.LogBound.MeasuredFlags
