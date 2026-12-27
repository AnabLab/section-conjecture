import SectionConjecture.LogBound.MarkedCatalogue.PadRows
import SectionConjecture.LogBound.SignedSamples.ArcTuple

/-!
# Repeating windows preserves the lead price at the receiver

Sections 23.4–5 and Proof-PrescribedRows §§3, 8–9. The scalar
budget is a sum over a set of coefficients. Every original row
occurs and repeating a row contributes no new coefficient.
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

open CostedLists VolumeComparison.PriceSelection
open scoped Classical

variable {N : ℕ} (c : WindowCopies N h)
  {Q : Finset ℚ} {C : ℝ} {τ : qbar →+* ℂ_[p.val]}

theorem index_surjective : Function.Surjective c.index := by
  have hi := (c.order ⟨0, c.pos⟩).2
  intro i
  exact ⟨c.order.symm (i, hi), by simp [WindowCopies.index]⟩

theorem scalar_entries_pad (m : MarkedRows hk b j h q o) :
    rowsScalarEntries (m.pad c).rows = rowsScalarEntries m.rows := by
  let f : Fin h → Finset m.K := fun i =>
    (ratEntries_finite (m.rows i).u (m.rows i).v).toFinset.map
      ⟨algebraMap ℚ m.K, (algebraMap ℚ m.K).injective⟩
  change Finset.univ.biUnion (fun i => f (c.index i)) = Finset.univ.biUnion f
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ => ⟨c.index i, hi⟩, fun ⟨j, hj⟩ => by
    obtain ⟨i, rfl⟩ := index_surjective c j
    exact ⟨i, hj⟩⟩

theorem scalar_budget_pad (m : MarkedRows hk b j h q o) :
    rowsScalarBudget (m.pad c).e (m.pad c).rows = rowsScalarBudget m.e m.rows := by
  unfold rowsScalarBudget
  rw [scalar_entries_pad]
  rfl

namespace LeadGates

variable (g : v.LeadGates B s G count p Q C τ)

/-- Keep the original time and correction axes, pole bound and
offset. All coefficient estimates are unchanged at the actual place. -/
def pad : (v.pad c).LeadGates B s G count p Q C τ where
  D := g.D
  T := g.T
  orders := g.orders
  format := g.format
  scalar := g.scalar.trans (scalar_budget_pad c v).symm
  rational i := g.rational (c.index i)
  time := g.time
  errors := g.errors
  distinct := g.distinct
  regular := g.regular
  pole := g.pole
  pole_le := g.pole_le
  order := g.order
  zero := g.zero
  slopes := g.slopes
  depths := g.depths
  gate := g.gate

theorem roots_pad {θ : ℂ_[p.val]} {corr x : v.L → ℂ_[p.val]}
    (hr : g.Roots a θ corr x) : (g.pad c).Roots a θ corr x :=
  ⟨hr.time, hr.error, hr.shared⟩

/-- Extend the one time marking to the order of the table, retaining
all lower markings and all the shared values. The corrections can be
zero. No choice of receiver units enters this lift. -/
theorem with_markings {M : ℕ} (hd : M ∣ (v.e g.time : ℕ)) {θ t : ℂ_[p.val]}
    (ht : t ^ M = θ) (corr y : v.L → ℂ_[p.val])
    (hy : ∀ l, l ≠ g.time → l ∉ g.errors →
      ‖y l‖ = rad v.e (roundDepth p.val v.S (k ^ a) k) l) :
    ∃ x, g.Roots a θ corr x ∧
      (∀ n : ℕ, n ∣ M → x g.time ^ ((v.e g.time : ℕ) / n) = t ^ (M / n)) ∧
      ∀ l, l ≠ g.time → l ∉ g.errors → x l = y l := by
  obtain ⟨w, hw, hm⟩ := marked_time (v.e g.time).pos hd ht
  obtain ⟨x, hx, htime, hs⟩ := g.roots hw corr y hy
  exact ⟨x, hx, by rw [htime]; exact hm, hs⟩

end LeadGates
end
end SectionConjecture.LogBound.SignedSamples.MarkedRows
