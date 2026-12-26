import SectionConjecture.LogBound.CatalogueLevels.ChartReplica
import SectionConjecture.LogBound.RecoveredTables.Native
import SectionConjecture.LogBound.PassiveWindows.Allowance

/-!
# Late successful replicas on the native source charts

Theorem 19.1, §23.8. Reserve the full-law comparison fee before fixing
any marked chart. Only test the charts at their own phase.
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

open PassiveWindows

/-- A book and a receiver list fixed before the phase, with the calibration and
program estimates on precisely these charts. The full reading and the rank
distance are both bounded by B, so allow twice B on discarded lifts. -/
def NativeReplica (place : Reverse.Place p) (r : Reports v) (sel : ℕ → ℕ)
    (u : (v.stage.T.retain sel).experiment.Outcome) (m : ℕ)
    (P : ℕ → Flags.Presentation) (k : ℕ → ℕ) (t : ℝ) (ω : Population Γ)
    (G : ∀ i, Set (Γ i)) (x : ∀ i, Γ i → MeasuredFlags.Reference h d → ℝ) (i : ℕ)
    (σ B : ℝ) (z : Regime) : Prop :=
  let ε := allowance σ B
  ∃ Q : Request h d × Test → Grouped z (((k i) ^ 2 : ℕ) : ℝ) v.stage.B.d,
    (∀ a b, BoundaryCosts.Cost.Paid ((Q a).v b)
      (Book.accuracy (ε / 4 / 2) (5 * Request.count h d))) ∧
    ∃ receivers : Lists p h d u.cloud (u.ok m),
      ∀ j, (∀ a, rms ((Q a).read (angle v.stage.setup sel u j)) < ε / 4 / 2) →
      (∀ᶠ i in u.cloud, u.ok m i j) →
      let _ := place.valuation
      ∃ (n : Request h d → ℕ) (pairs : ∀ ν a, Pair r.book sel u m j a (n ν) σ),
        ∀ v₀, receivers.Chosen j v₀ → ∀ ν, ∃ (g : Flags.Transport) (h₀ : g.arc.n = n ν),
          Native P k t ω G x (σ / 2) ε (ε / 2) B i receivers v₀ ν g
            (h₀.symm ▸ pairs ν) Q (angle v.stage.setup sel u j)

/-- Assemble the source points and the two compilations at the common fee. -/
theorem NativeReplica.charts (a : NativeReplica place r sel u m P k t ω G x i σ B z)
    (hσ : 0 < σ) (hB : 0 ≤ B)
    (he : z.ε ≤ Book.accuracy (allowance σ B / 4 / 2) (5 * Request.count h d))
    (hb : ∀ b j, x i b j ^ 2 ≤ B ^ 2) :
    let ε := allowance σ B
    Nonempty (ChartReplica place r sel u m P k t ω G x i σ (σ / 2) ε (ε / 2) (2 * B)
      (ε / 4) z) := by
  have hη : 0 < allowance σ B / 4 := div_pos (allowance_pos hσ hB) (by norm_num)
  obtain ⟨Q, hc, receivers, hd⟩ := a
  refine ⟨⟨Q, hc, receivers, fun j hj hs => ?_⟩⟩
  let _ := place.valuation
  obtain ⟨n, pairs, hf⟩ := hd j hj hs
  refine ⟨n, pairs, fun v₀ hv ν => ?_⟩
  obtain ⟨g, h₀, h⟩ := hf v₀ hv ν
  exact ⟨g, h₀, h.full hη he le_rfl hj hB hb⟩

end
end SectionConjecture.LogBound.JointInputs
