import SectionConjecture.LogBound.PointArc.Prices
import SectionConjecture.LogBound.PointArc.Values
import SectionConjecture.LogBound.PointArc.Sum

/-!
# Arithmetic samples for the ordinary point coordinates

Trperiod 981–1009. On the common side the coordinates are fixed.
On the arc each has a time polynomial and its own error slot.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PointArc

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open PointRoots
open scoped Classical

variable {I J L M K : Type} [Field K] [Fintype L] [Fintype M] [Fintype I]
  {N : ℕ} {v : Option Nat.Primes}
  {σ : K →+* completedAt v} {z : L → completedAt v} {e : L → ℕ+} {g : L → ℝ}
  {z' : M → completedAt v} {e' : M → ℕ+} {g' : M → ℝ}
  (ι : I ↪ M) (t : I) (b : J → I) (n : ℕ) (c : J → ℕ → K)
  (P Q : J → K) (hP : ∀ i, P i ≠ 0) (hQ : ∀ i, Q i ≠ 0)
  (hc : ∀ i, c i 0 ≠ 0)
  (hz : ∀ j, ‖z j‖ < rad e g j) (ha : ∀ j, ‖z' j‖ < rad e' g' j)
  (hp : ∀ i, Priced (c i) ι t (b i) n v σ N g')

/-- The constant common coordinates, with the supplied marked roots. -/
def constant (N : ℕ) (σ : K →+* completedAt v) : Sample J N σ z e g where
  P := P
  nonzero := hP
  f _ := 0
  based _ := based_zero
  bill _ := bill_zero
  strict := hz

/-- The centres may differ from the ones on the common calculation. -/
def arc : Sample J N σ z' e' g' where
  P := Q
  nonzero := hQ
  f i := relative (c i) ι e' t (b i) n
  based _ := based_relative _ _ _ _ _ _
  bill i := bill_relative _ _ _ _ _ _ (hc i) (hp i)
  strict := ha

omit [Fintype I] in
theorem constant_value (i : J) :
    (constant P hP hz N σ).value i = σ (P i ^ N) := by
  simp [Sample.value, constant, eval_zero]

omit [Fintype I] in
theorem constant_free (a : L) :
    ∀ i, (constant P hP hz N σ).f i ∈ ScalarGates.freeOf a :=
  fun _ => Subring.zero_mem _

theorem arc_free {a : M} (h : a ∉ Set.range ι) :
    ∀ i, (arc ι t b n c Q hQ hc ha hp).f i ∈ ScalarGates.freeOf a :=
  fun i => free_relative (c i) ι e' t (b i) n h

variable {θ : completedAt v} {err : J → completedAt v}
  (ht : z' (ι t) ^ (e' (ι t) : ℕ) = θ)
  (hb : ∀ i, z' (ι (b i)) ^ (e' (ι (b i)) : ℕ) = err i)
  (hQ₀ : ∀ i, Q i ^ N = c i 0)

include ht hb hQ₀ in
theorem arc_value (i : J) :
    (arc ι t b n c Q hQ hc ha hp).value i = partialSum (c i) n σ θ + err i := by
  change σ (Q i ^ N) * (1 + eval σ z' (relative (c i) ι e' t (b i) n)) = _
  rw [hQ₀]
  exact eval_relative (c i) ι e' t (b i) n σ z' ht (hb i) (hc i)

include ht hb hQ₀ in
/-- Specialize time and the errors to recover the exact common tuple. -/
theorem value_match (x : J → K) (hx : ∀ i, P i ^ N = x i)
    (he : ∀ i, err i = σ (x i) - partialSum (c i) n σ θ) :
    (constant P hP hz N σ).value = (arc ι t b n c Q hQ hc ha hp).value := by
  funext i
  rw [constant_value, hx, arc_value ι t b n c Q hQ hc ha hp ht hb hQ₀, he, add_sub_cancel]

end
end SectionConjecture.LogBound.PointArc
