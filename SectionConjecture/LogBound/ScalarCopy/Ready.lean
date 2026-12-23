import SectionConjecture.LogBound.ScalarCopy.Batch
import SectionConjecture.LogBound.ScalarCopy.Order

/-!
# Geometric hypotheses from the scalar sublist

Sections 14–17. The weights and samples may vary by stage. The
power bound on the ordinary digit lengths is uniform in the
comparison parameters.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.ScalarCopy

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Groups
open MeasuredFlags Active Stage Flags

namespace Labels

variable {u v w : ℕ → ℕ} {c N b : ℕ} {U : Ultrafilter (Stage u v c)}
variable {I J : FI} {r : ℕ → Registers}
variable [∀ k, Alphabet (r k).A] [∀ k, Alphabet (r k).B]
variable {p : Labels (fun j => (r (w j)).f) I J} {P : States r w u v c}

/-- An upper bound on the sizes of the individual digit words.
It concerns only the band and the ordinary scale. -/
def Depth {A B : ℕ → Type} [∀ j, AddCommGroup (A j)] [∀ j, AddCommGroup (B j)]
    {f : ∀ j, B j →+ A j} (l : Labels f I J) (w : ℕ → ℕ) (L : Filter ℕ) (b : ℕ) : Prop :=
  ∀ᶠ j in L, 2 ^ (l.region j).len ≤ w j ^ b

/-- Build the geometric hypotheses for either the common or the
arc ensemble. In particular the subgroup restrictions need no
separate compatibility tests. -/
theorem Drawn.ready (hU : Tendsto Stage.world U.toFilter World.good)
    (hw : StrictMono w) (h : ∀ᶠ j in indices hU, u j = w j ^ 2)
    (depth : p.Depth w (indices hU) b) (hN : exponent I J b ≤ N)
    (d : p.Drawn P U) : Ready P hU N := by
  refine ⟨h, ?_, d.compatible hU⟩
  have ew : ∀ᶠ j in indices hU, 1 ≤ w j :=
    ((hw.tendsto_atTop.mono_left (large_indices hU)).eventually (eventually_ge_atTop 1))
  filter_upwards [depth, ew] with j hd hj
  exact (p.bound hd).trans (Nat.pow_le_pow_right hj hN)

end Labels

end
end SectionConjecture.LogBound.ScalarCopy
