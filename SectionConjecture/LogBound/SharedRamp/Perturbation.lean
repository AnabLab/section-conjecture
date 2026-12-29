import SectionConjecture.LogBound.ShutterRoots.Displacements

/-!
# Displacement estimates on every stationary coordinate

Proof-OrdinaryRun §3. The added constants have zero displacement.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ShutterRoots.Marking

noncomputable section

open OAI.NumberTheory.Transcendence Arith Groups
open PadicSchanuel Encoding EncodingParameters VolumeComparison Puiseux
open Coding.OutputJets ShutterMonomials ScalarGates ArcGates

variable {K : Type} [Field K] {V : FI} {L : Type} (f : V.α → Puiseux L K)

/-- A condition on the displacement extends to the physical
coordinates if it holds on each point entry and on zero. -/
theorem perturb_all {C : Puiseux L K → Prop} (h : ∀ i, C (f i)) (h₀ : C 0)
    (i : output V) : C (perturb (V := V) f i) := by
  rcases i with (i | i) | i
  · exact h i
  · exact h₀
  · exact h₀

theorem based_perturb (h : ∀ i, Based (f i)) (i : output V) :
    Based (perturb (V := V) f i) :=
  perturb_all f h based_zero i

theorem free_perturb {u : L} (h : ∀ i, f i ∈ freeOf u) (i : output V) :
    perturb (V := V) f i ∈ freeOf u :=
  perturb_all f (C := fun w => w ∈ freeOf u) h (zero_mem _) i

variable [Fintype L]

theorem bill_perturb {e : L → ℕ+} {v : Option Nat.Primes} {σ : K →+* completedAt v}
    {ρ : L → ℝ} {b : ℝ} (h : ∀ i, Bill e v σ ρ 0 b (f i)) (i : output V) :
    Bill e v σ ρ 0 b (perturb (V := V) f i) :=
  perturb_all f h bill_zero i

end
end SectionConjecture.LogBound.ShutterRoots.Marking
