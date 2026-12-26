import SectionConjecture.LogBound.PointRoots.Rename
import SectionConjecture.LogBound.PointRoots.Sample

/-!
# The two omitted ramp coordinates

Proof-OrdinaryRun §§9.1–9.2. A sample on any subset of the slots
retains its original values and marked roots after adjoining unused
coordinates. In particular the two ramp slots may vary freely.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PointRoots

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open scoped Classical

variable {I J L K : Type} [Fintype L] [Fintype J] [Field K] [CharZero K]
  {N : ℕ} [NeZero N] {v : Option Nat.Primes} {σ : K →+* completedAt v}
  {e : L → ℕ+} {g : L → ℝ} {z : L → completedAt v}
open ScalarGates

namespace Sample

variable (ι : J ↪ L) (a : Sample I N σ (z ∘ ι) (e ∘ ι) (g ∘ ι))
  (hz : ∀ j, ‖z j‖ < rad e g j)

def extend : Sample I N σ z e g where
  P := a.P
  nonzero := a.nonzero
  f i := rename ι (a.f i)
  based i := based_rename ι (a.based i)
  bill i := bill_rename ι (a.bill i)
  strict := hz

omit [CharZero K] [NeZero N] in
theorem extend_value : (extend ι a hz).value = a.value := by
  funext i
  simp only [value, extend, eval_rename]

theorem extend_roots (τ : completedAt v →+* ℂ) : (extend ι a hz).roots τ = a.roots τ := by
  funext i
  apply Units.ext
  rw [← evaluates, ← evaluates]
  simp only [extend, eval_radical_rename ι z (a.based i)]

omit [CharZero K] [NeZero N] in
theorem extend_free {u₀ u : L} (h₀ : u₀ ∉ Set.range ι) (h : u ∉ Set.range ι) :
    (∀ i, (extend ι a hz).f i ∈ freeOf u₀) ∧ (∀ i, (extend ι a hz).f i ∈ freeOf u) :=
  ⟨fun _ => free_rename ι h₀, fun _ => free_rename ι h⟩

end Sample

end
end SectionConjecture.LogBound.PointRoots
