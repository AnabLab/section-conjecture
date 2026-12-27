import SectionConjecture.LogBound.Active.Floor
import SectionConjecture.LogBound.JointPlan.Centres.GenericExponent
import SectionConjecture.LogBound.JointPlan.Centres.PageAgreement

/-!
# The grid retained by the physical layer

Trsync 112–131. The raw representatives and the sampled exponent
sequence stay fixed across all later radii, rates and stage filters.
The marked probe is on the same nodes.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid Filter Topology
open Active Active.Stage GridInputs

variable {V : Flags.Survey} {sch : V.Schedule} {Q : Input sch} {N : ℕ} {vr : Grid.Rates}

/-- The actual layer and its raw sheet, before any angle or sample is selected. -/
def GridInputs.Layer.OnGrid (G : Layer Q N vr) (u v : ℕ → ℕ) (B : Scales.Band)
    (σ : ℕ → ℝ) (W : ∀ i, LocalScale (Q.engine i).arena) : Prop :=
  ∀ {P : ℕ}, P + 1 ≤ N →
    ∀ c : ℕ, 1 ≤ c → ∀ (U : Ultrafilter (Stage u v c))
      (hU : Tendsto Stage.world U.toFilter World.good),
      indices hU = Q.Z.U → PreservesZero U Q.Z.U →
      ∀ᶠ q in U.toFilter, let : World := q.world
        q.read σ ∈ Active.interval B ∧
        ∃ m : GridSystem (value u q.i) (Q.arenaAt q.i) c,
          m.W = Q.sheetAt W q.i ∧ m.Generic (sample σ q.i) ∧
          ∀ j, Grid.In P j →
            m.Sound (I := Unit) (cellAt (Q.sheetAt G.sheet q.i) j) (m.node j)

/-- Proof-GridProfiles §5. Use one certified path for the raw sheet,
the generic limiting exponent and the measurements of all marked layers.
This is the common choice in the sampling and issued page arguments. -/
theorem GridInputs.Input.exists_on_grid {u v : ℕ → ℕ} (Q : Input sch)
    (hu : ∀ i, u i = sch.scale i ^ 2) (B : Scales.Band) {E : Set ℝ} (hE : E.Countable) :
    ∃ (W : ∀ i, LocalScale (Q.engine i).arena) (s : ℝ),
      s ∈ Active.interval B ∧ s ∉ E ∧ Q.Represents W ∧
      ∀ σ : ℕ → ℝ, Tendsto σ Q.Z.U (𝓝 s) →
        ∀ {N : ℕ} {vr : Grid.Rates} (G : Layer Q N vr), G.OnGrid u v B σ W := by
  obtain ⟨n, x, hn, hx⟩ := Q.exists_certified
  obtain ⟨W, rep, hW⟩ := Q.exists_representing_grids (u := u) (v := v) hu hn hx
  have hδ : 0 < B.δ := div_pos B.positive (by norm_num)
  have hδ₁ : B.δ ≤ 1 := by
    unfold Scales.Band.δ
    linarith only [B.small, B.gamma.2]
  obtain ⟨s, hs, hsE, hgen⟩ := Q.exists_generic (u := u) (v := v)
    (fun i => Tuning.wave (x i)) (a := 1 - B.δ) (b := 1 - B.δ / 2)
    (by linarith) (by linarith) (by linarith) hE
  refine ⟨W, s, hs, hsE, rep, ?_⟩
  intro σ hσ N vr G P hP c hc U hU hl hz
  filter_upwards [hW c hc U hU hl hz, G.sound hu hn hx hP hU hl hz, hgen σ hσ U hU hl hz]
    with q hw hp hg
  let : World := q.world
  obtain ⟨m, eq, hm⟩ := hw
  exact ⟨hg.1, m, eq, hg.2 m fun r => ⟨hm (north r), hm (south r)⟩, hp m fun j _ => hm j⟩

end SectionConjecture.LogBound
