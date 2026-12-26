import SectionConjecture.LogBound.CatalogueLevels.NativeReplica
import SectionConjecture.LogBound.RecoveredTables.StableKeys
import SectionConjecture.LogBound.RecoveredTables.MarkedNative

/-!
# From the issued menu and the marked charts to a native replica

Proof-PrescribedRows §§7–10 and Proof-NativePanel §4. On each
successful phase first freeze the prices and lengths on one cell
of the cloud. The private units can now be arbitrary. At each
request use one transport, with the actual signed trials from
this cell, and read the marked sources in arithmetic order.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointInputs

noncomputable section

open Filter Topology Flags Volume Sampling Construction Planning JointPlan RowLaws
open Hubs UnitGrid Realization
open OAI.NumberTheory.Transcendence PadicSchanuel.LocalWeights PeriodBounds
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

private theorem rp_cast {j n n' : ℕ} (h : n = n')
    (pairs : ∀ a, Pair r.book sel u m j a n σ) (a : Test) :
    ((h ▸ pairs : ∀ a, Pair r.book sel u m j a n' σ) a).Rp = (pairs a).Rp := by
  subst n'
  rfl

/-- Use every test and both orders on one stabilized cell before
choosing the private units. The source and receiver prices in the
trials are read at the original keys, including at equal prices. -/
theorem NativeReplica.of_menu (hσ : 0 < σ) (hB : 0 ≤ B)
    (hu : ∀ b, ω.weight i b = (Fintype.card (Γ i) : ℝ)⁻¹)
    (Q : Request h d × Test → Grouped z (((k i) ^ 2 : ℕ) : ℝ) v.stage.B.d)
    (hc : ∀ a b, BoundaryCosts.Cost.Paid ((Q a).v b)
      (Book.accuracy (allowance σ B / 4 / 2) (5 * Request.count h d)))
    (receivers : Lists p h d u.cloud (u.ok m))
    (hd : ∀ j, (∀ a, rms ((Q a).read (angle v.stage.setup sel u j)) < allowance σ B / 4 / 2) →
      (∀ᶠ i in u.cloud, u.ok m i j) →
      let _ := place.valuation
      ∃ M : Menu r sel u d m j σ,
        (∀ ν a, M.Rp ν a = signal ((k i : ℝ) ^ 2) m) ∧
        ∀ e : M.Cell, ∀ v₀, receivers.Chosen j v₀ → ∀ ν,
          ∃ (g : Flags.Transport) (h₀ : g.arc.n = e.n ν),
            MarkedTests P k t G x (σ / 2) (allowance σ B) (allowance σ B / 2) B i receivers
              v₀ ν g (h₀.symm ▸ e.pair ν) Q (angle v.stage.setup sel u j)) :
    NativeReplica place r sel u m P k t ω G x i σ B z := by
  refine ⟨Q, hc, receivers, fun j hj hs => ?_⟩
  let _ := place.valuation
  obtain ⟨M, hM, h⟩ := hd j hj hs
  obtain ⟨e⟩ := M.exists_cell
  refine ⟨e.n, e.pair, fun v₀ hv ν => ?_⟩
  obtain ⟨g, h₀, hg⟩ := h e v₀ hv ν
  refine ⟨g, h₀, hg.native (allowance_pos hσ hB).le hu fun a => ?_⟩
  exact (rp_cast h₀.symm (e.pair ν) a).trans (hM ν a)

end
end SectionConjecture.LogBound.JointInputs
