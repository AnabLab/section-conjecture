import SectionConjecture.LogBound.BoundaryCosts.Book
import SectionConjecture.LogBound.CatalogueLevels.MeasuredLeaf
import SectionConjecture.LogBound.RecoveredTables.FullPopulation

/-!
# Measured replicas from the charts of the five tests

Theorem 19.1, §23.8, Appendix A (eq:realucal), addendum Proposition 15 with A-3 and A-5.
Fix the groups of charts and the receiver list before the private phase. Bound each of
the two boundary errors separately on the original charts. At a successful rotation
choose the raw pairs before the receiver specializes the units.
-/

namespace SectionConjecture.LogBound.JointInputs

noncomputable section

open Filter Topology Flags Volume Sampling Construction Planning JointPlan RowLaws
open Hubs UnitGrid Realization
open OAI.NumberTheory.Transcendence PadicSchanuel.LocalWeights
open MeasuredFlags ProductDisks RecoveredTables

variable {Bm : Model} {h d q N m : ℕ} {v : RowLaws.Batch Bm h N q}
  {r : Reports v} {sel : ℕ → ℕ}
  {u : (v.stage.T.retain sel).experiment.Outcome} {z : Regime}
  {p : ℕ} [Fact p.Prime] {i : ℕ} {place : Reverse.Place p}
  {Γ : ℕ → Type} [∀ i, Fintype (Γ i)]
  {P : ℕ → Flags.Presentation} {k : ℕ → ℕ} {t : ℝ} {ω : Population Γ}
  {G : ∀ i, Set (Γ i)} {x : ∀ i, Γ i → MeasuredFlags.Reference h d → ℝ}
  {σ β B ε ρ ξ D η : ℝ}

/-- §23.8 (trsync.tex 112–164). One family of grouped charts for all five tests
of every request, with the two separate mean costs. Each display is made on the
full population of markings and windows. -/
structure ChartReplica (place : Reverse.Place p) (r : Reports v) (sel : ℕ → ℕ)
    (u : (v.stage.T.retain sel).experiment.Outcome) (m : ℕ)
    (P : ℕ → Flags.Presentation) (k : ℕ → ℕ) (t : ℝ) (ω : Population Γ)
    (G : ∀ i, Set (Γ i)) (x : ∀ i, Γ i → MeasuredFlags.Reference h d → ℝ) (i : ℕ)
    (σ β ε ρ D η : ℝ) (z : Regime) where
  Q : Request h d × Test → Grouped z (((k i) ^ 2 : ℕ) : ℝ) v.stage.B.d
  costs : ∀ a b, BoundaryCosts.Cost.Paid ((Q a).v b)
    (Book.accuracy (η / 2) (5 * Request.count h d))
  receivers : Lists p h d u.cloud (u.ok m)
  display : ∀ j, (∀ a, rms ((Q a).read (angle v.stage.setup sel u j)) < η / 2) →
    (∀ᶠ i in u.cloud, u.ok m i j) →
    letI := place.valuation
    ∃ (n : Request h d → ℕ) (pairs : ∀ ν a, Pair r.book sel u m j a (n ν) σ),
      ∀ v₀, receivers.Chosen j v₀ → ∀ ν, ∃ (g : Flags.Transport) (h₀ : g.arc.n = n ν),
        FullPopulation P k t ω G x β ε ρ D i receivers v₀ ν g (h₀.symm ▸ pairs ν)

/-- Issue the book on these very charts, reserve `η` in the native panel units,
and pay the discarded-lift cost `ξ` separately. The population mean bound is
taken before discarding any labels. -/
theorem ChartReplica.measured (a : ChartReplica place r sel u m P k t ω G x i σ β ε ρ D η z)
    (hη : 0 < η) (he : z.ε ≤ Book.accuracy (η / 2) (5 * Request.count h d))
    (hk : 1 < k i) (hβ : 0 ≤ β) (hσ : β < σ) (hB : 0 ≤ B)
    (hε : (ε + ξ) * (ε + ξ + 2 * B) ≤ (σ - β) ^ 2)
    (hx : ∀ a j, 0 ≤ x i a j) (hb : ∀ a j, (x i a j) ^ 2 ≤ B ^ 2)
    (htr : Transfer P k t ω G x ρ ξ D i) :
    ∃ e : ReplicaLeaf place r sel u m P k t ((k i : ℝ) / 2) (m + 4) ω G x i σ β B
      (ε + ξ) z (((k i) ^ 2 : ℕ) : ℝ), ∀ j, e.book.Fits j := by
  have hki : 0 < k i := Nat.zero_lt_of_lt hk
  have mean (j) : ω.mean (SignalReadings.lifts P k t ω G x).x i (j, .distance) ≤ B ^ 2 := by
    calc
      _ ≤ ∑ b, ω.weight i b * B ^ 2 := Finset.sum_le_sum fun b _ =>
        mul_le_mul_of_nonneg_left (hb b j) (ω.nonneg i b)
      _ = _ := by rw [← Finset.sum_mul, ω.total, one_mul]
  refine ⟨⟨hk, by positivity, hβ, hσ, hB, hε, hx, mean, Book.ofTests a.Q hη he, a.receivers, ?_⟩,
    Book.ofTests_fits a.Q hη he fun i j => BoundaryCosts.Cost.estimates _ (a.costs i j)⟩
  intro j hj hs
  let _ := place.valuation
  obtain ⟨n, pairs, h⟩ := a.display j ((Book.ofTests_good a.Q hη he _).mp hj) hs
  refine ⟨n, pairs, fun v₀ hv ν => ?_⟩
  obtain ⟨g, h₀, hm⟩ := h v₀ hv ν
  exact ⟨g, h₀, hm.measures hki htr⟩

end
end SectionConjecture.LogBound.JointInputs
