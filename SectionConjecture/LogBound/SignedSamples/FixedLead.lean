import SectionConjecture.LogBound.PriceRows.Frost
import SectionConjecture.LogBound.SignedSamples.LeadGates

/-!
# Fixed charges of the positive receiver

Sections 22.3, 23.4–5 and Addendum Proposition 44. The coefficient
charge at the request embedding is bounded directly over the rationals.
It is fixed before the cloud, even when the coefficient fields vary.
Use the actual time depth and round only the other coordinates.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SignedSamples.MarkedRows

noncomputable section

open OAI.NumberTheory.Transcendence
open VolumeComparison VolumeComparison.Puiseux
open Schanuel.ThermalPrice PeriodBounds PeriodBounds.ExactCosts Arith
open PadicSchanuel.LocalWeights Schanuel.Presentation
open scoped EmbeddingLaw OAI.Analysis.Harmonic
open PriceRows RowMean Scales Volume PriceBounds FullRows

attribute [local instance] primes_fact Suite.field Suite.number Suite.finite
  Suite.rows Suite.cols Suite.inhabited MarkedRows.field MarkedRows.number MarkedRows.fintype

variable {k a s G count Z : ℝ} {hk : 2 ≤ k} {b j h o : ℕ} {q : ℝ}
  {v : MarkedRows hk b j h q o} {B : Band} {p : Nat.Primes}

open Filter Schanuel.Pairing Pivot CostedLists
open scoped Classical

/-- Local charge for the rational entries of the scalar minors. -/
def localCost (p : Nat.Primes) (Q : Finset ℚ) : ℝ :=
  ∑ x ∈ Q, |Real.log ‖(x : ℂ_[p.val])‖|

/-- No degree factor at the chosen embedding, even for varying fields,
numbers of marks and repetitions of a coefficient. -/
theorem local_scalar {Q : Finset ℚ} (σ : v.K →+* ℂ_[p.val])
    (hs : v.t = rowsScalarBudget v.e v.rows)
    (hr : ∀ i, ratEntries (v.rows i).u (v.rows i).v ⊆ Q) :
    v.t.b p σ ≤ localCost p Q := by
  let f : ℚ ↪ v.K := ⟨algebraMap ℚ v.K, (algebraMap ℚ v.K).injective⟩
  have hsub : rowsScalarEntries v.rows ⊆ Q.map f := by
    intro x hx
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hi
    exact Finset.mem_map.mpr ⟨q, hr i ((ratEntries_finite _ _).mem_toFinset.mp hq), rfl⟩
  rw [hs, rowsScalarBudget_b]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)).trans_eq ?_
  rw [Finset.sum_map]
  simp [localCost, f]

/-- At a fixed scale the cutoff absorbs all rational charges and the
constant part of the gate prices at once, independently of the replica. -/
def Cheap (p : Nat.Primes) (Q : Finset ℚ) (C k : ℝ) (b : ℕ) : Prop :=
  ∀ j, tick b * (2 * localCost p Q + 5 * C) ≤ k⁻¹ * signal k j

theorem eventually_cheap (p : Nat.Primes) (Q : Finset ℚ) (C : ℝ) (hk : 2 ≤ k) :
    ∀ᶠ b in atTop, Cheap p Q C k b :=
  PriceBounds.fixed hk _

/-- The part of the local price determined by the marked gates and their
orders. Only the request embedding is tested. The rational set and
offset can be fixed independently of that embedding. -/
structure LeadGates (v : MarkedRows hk b j h q o) (B : Band) (s G count : ℝ)
    (p : Nat.Primes) (Q : Finset ℚ) (C : ℝ) (τ : qbar →+* ℂ_[p.val]) where
  D : ℝ
  T : ℝ
  orders : Orders k b j D T G
  format : v.N ≤ count
  scalar : v.t = rowsScalarBudget v.e v.rows
  rational : ∀ i, ratEntries (v.rows i).u (v.rows i).v ⊆ Q
  time : v.L
  errors : Set v.L
  distinct : time ∉ errors
  regular : ∀ l ∈ errors, v.s.m l = 0
  pole : ℝ
  pole_le : 5 * pole ≤ k
  order : (v.s.m time : ℝ) ≤ v.e time * (pole * T)
  zero : v.s.h p (τ.comp v.ι) time = 0
  slopes : ∀ l, l ≠ time → v.s.h p (τ.comp v.ι) l + 1 ≤ G * ordinary B k
  depths : ∀ l, l ≠ time → k ^ s ≤ G * v.S l
  gate : v.s.b p (τ.comp v.ι) ≤ C + G / 5 * (D * ordinary B k + Real.log (2 * D))

namespace LeadGates

variable {Q : Finset ℚ} {C : ℝ} {τ : qbar →+* ℂ_[p.val]}
  (g : v.LeadGates B s G count p Q C τ)
  {env : Envelope} {u : ℝ} (hr : env.Ready B k u)
  (ha : B.admits a s) (hz : Size k s env.F env.C env.degree count Z G)
  (hc : Cheap p Q C k b)

/-- Round the shared coordinates as in the common test. At the correction
variables use the unrounded depth. -/
def ordinaryDepth (a : ℝ) (l : v.L) : ℝ :=
  if l ∈ g.errors then v.S l / k ^ a else roundDepth p.val v.S (k ^ a) k l

theorem rounded (a : ℝ) : Rounded v.S (k ^ a) k (g.ordinaryDepth a) := by
  have hS := (v.bounded true ⟨0, v.pos⟩).depth
  have hk' : 0 < k := by linarith
  intro l
  by_cases hl : l ∈ g.errors
  · rw [ordinaryDepth, ite_eq_left hl, sub_self, abs_zero]
    have := hS l
    positivity
  rw [ordinaryDepth, ite_eq_right hl]
  exact rounded_roundDepth p.val hS (by positivity) hk' l

/-- Round the ordinary coordinates at the actual charge. The depth excess
at the time variable is supplied by the arc specialization. -/
def price (excess : ℝ) (hx : excess ∈ Set.Icc 0 G) :
    v.LeadPrice B a s G count Z τ where
  D := g.D
  T := g.T
  orders := g.orders
  admits := ha
  size := ⟨_, _, _, _, hz, hr⟩
  format := g.format
  scalar := g.scalar
  time := g.time
  pole := g.pole
  pole_le := g.pole_le
  order := g.order
  zero := g.zero
  slopes := g.slopes
  depths := g.depths
  fixed := C
  gate := g.gate
  cheap := by
    refine le_trans ?_ (hc j)
    have h := local_scalar (p := p) (τ.comp v.ι) g.scalar g.rational
    exact mul_le_mul_of_nonneg_left (by linarith only [h]) (tick_pos b).le
  W := g.ordinaryDepth a
  rounded := g.rounded a
  excess := excess
  extra := hx

end LeadGates

end
end SectionConjecture.LogBound.SignedSamples.MarkedRows
