import SectionConjecture.LogBound.MeasuredFlags.Levels

/-!
# Reading all positive levels together

Sections 15–17. The ordered list can have repeated or zero
terms. No convergence statement for an unbounded sum is used.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.MeasuredFlags

noncomputable section

open Ranks Flags
open Shear (twice whole)
open Active Active.Stage

variable {u v w : ℕ → ℕ} {c N : ℕ} {U : Ultrafilter (Stage u v c)}
variable {r : ℕ → Registers} [∀ k, Alphabet (r k).A] [∀ k, Alphabet (r k).B]

variable {P : States r w u v c} {hU : Tendsto Stage.world U.toFilter World.good}

/-- Length of a flag with n prescribed levels above position zero.
The first level has index zero in Y. -/
def Reports (P : States r w u v c) (U : Ultrafilter (Stage u v c))
    (Y : ℕ → Restrictions (fun k => (r k).AB)) (n : ℕ) (z : ℝ) : Prop :=
  ∃ m : ℕ → ℝ, (∀ j < n, Gives P U (Y j) (m j)) ∧ (∑ j ∈ Finset.range n, m j) = z

variable {Y : ℕ → Restrictions (fun k => (r k).AB)} {n : ℕ} {a z : ℝ}

/-- A flag with a single positive level. -/
theorem Gives.single (h : Gives P U (Y 0) a) :
    Reports P U Y 1 a := by
  refine ⟨fun _ => a, ?_, by simp⟩
  intro j hj
  obtain rfl : j = 0 := by omega
  exact h

/-- Prepend a level, including a possible repeat of the next level. -/
theorem Reports.cons (h : Gives P U (Y 0) a)
    (t : Reports P U (fun i => Y (i+1)) n z) :
    Reports P U Y (n+1) (a + z) := by
  obtain ⟨m, hm, he⟩ := t
  refine ⟨fun j => Nat.casesOn (motive := fun _ => ℝ) j a m, ?_, ?_⟩
  · rintro (_ | i) hj
    · exact h
    · exact hm i (Nat.lt_of_succ_lt_succ hj)
  · rw [Finset.sum_range_succ', add_comm, ← he]
    rfl

/-- The trailing levels of F and V are copies from the first register.
The empty tail is allowed. -/
theorem Values.tail (x : Values P hU) (b : Ready P hU N)
    (S : ℕ → Restrictions (fun k => (r k).A))
    (e : ∀ j < n, ∀ k, Y j k = (r k).copy (S j k)) :
    Reports P U Y n (∑ j ∈ Finset.range n, x.m (S j)) := by
  refine ⟨fun j => x.m (S j), ?_, rfl⟩
  intro j hj
  rw [show Y j = (fun k => (r k).copy (S j k)) from funext (e j hj)]
  exact x.copy b (S j)

end
end SectionConjecture.LogBound.MeasuredFlags
