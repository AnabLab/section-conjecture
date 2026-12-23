import SectionConjecture.LogBound.MeasuredFlags.Charts
import SectionConjecture.LogBound.Flags.System

/-!
# Limiting the actual five profiles

Sections 15–17 and 23. The limits are taken at each finite time
on the given ultrafilter. Fixed readings are deduced from equality
of their actual chart measurements, independently of the ordinary
approximations chosen in the comparison.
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

namespace Charts

variable (z : Charts p P Q U)

/-- The geometric data with the two convergence statements for
the particular profiles. -/
structure Result (m : Request h d → Test → ℝ) (C : ℝ) where
  g : ℕ → Request h d → Test → Reading
  positive : ∀ ν j, 0 ≤ m ν j
  speed : ∀ t ν j, (g t ν j).anchorSq ≤ (t : ℝ)^2 * C
  geometric : ∀ t ν j, Geometric t C (m ν j) (g t ν j)
  anchor : ∀ t ν j, Tendsto (fun q => (z.raw ν j t q).anchorSq)
    U.toFilter (𝓝 (g t ν j).anchorSq)
  rms : ∀ t ν j, Tendsto (fun q => (z.raw ν j t q).rms) U.toFilter (𝓝 (g t ν j).rms)

/-- Existence of the limiting readings for all the tests, with the
exact lengths of the common lattice and arc. -/
theorem result (x : Values P hU) (y : Values Q hU)
    (b : Ready P hU N) (a' : Ready Q hU N) {s : ℕ} (hs : p.s ≤ s) :
    Nonempty (z.Result (table p x y).lengths (cap (s + 4) N)) := by
  have h := z.measured x y b a' hs
  choose g hg using fun ν j => (h ν j).2
  exact ⟨fun t ν j => g ν j t, fun ν j => (h ν j).1,
    fun t ν j => (hg ν j t).1, fun t ν j => (hg ν j t).2.1.some,
    fun t ν j => (hg ν j t).2.2.1, fun t ν j => (hg ν j t).2.2.2⟩

namespace Result

variable {z} {m : Request h d → Test → ℝ} {C : ℝ} (e : z.Result m C)

private theorem eq {x y : Reading} (a : x.anchorSq = y.anchorSq) (b : x.rms = y.rms) :
    x = y := by
  cases x
  cases y
  congr

/-- Fixed readings persist even if the approximants varied. -/
theorem fixed (t : ℕ) (ν μ : Request h d) (j : Test) (hj : j ≠ .V) :
    e.g t ν j = e.g t μ j := by
  have h₁ := e.anchor t ν j
  have h₂ := e.rms t ν j
  rw [z.fixed ν μ j hj] at h₁ h₂
  exact eq (tendsto_nhds_unique h₁ (e.anchor t μ j))
    (tendsto_nhds_unique h₂ (e.rms t μ j))

end Result
end Charts

end
end SectionConjecture.LogBound.MeasuredFlags
