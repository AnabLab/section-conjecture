import SectionConjecture.LogBound.SeedEstimates.Average

/-!
# Finite phase tests for one wire

[M], §K3.6, `eq:K3-recover`, applied to the two side estimates
and the actual diagonal on the common phase space.
-/

namespace SectionConjecture.LogBound.SeedEstimates

noncomputable section

open OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Circuit Presentation CAT HodgeBounds HodgeBounds.DiagramBounds
open Filter MeasureTheory
open scoped Alphabet Topology

variable [Digit] [OriginalSpaceLaws] {F : ThermalInput} [F.Policy]
    [Fact (FlagTests.FlagTemplateLaws F.C)]
    {r : F.SynchronizedShift F.A} {s : Study r}
    {b : Study.Cast r} {θ : Torus} {A η δ : ℝ}

open VolumeComparison
open scoped NNReal ENNReal

variable {K : ℝ≥0} {ρ ε : ℝ} {m : Finset Torus}

/-- Error inputs on a single filter of actual casts. The radius
is chosen before the net. The threshold for a side estimate can
depend on the individual phase. -/
structure Tests (s : Study r) (L : Filter (Study.Cast r)) (A ε : ℝ) : Prop where
  low : 0 ≤ s.J
  high : 0 ≤ s.J'
  amplitude : ∀ᶠ b in L, s.amp b.n ≤ A
  accuracy : ∃ (δ ρ : ℝ) (K : ℝ≥0), 0 ≤ δ ∧ 0 < ρ ∧
    3 * ((6 + 5 * K) * (2 * δ)) ≤ ε ^ 2 ∧
    (∀ᶠ b in L, Resolution s b ρ (2 * δ) ∧ Lower s b K (2 * δ)) ∧
    ∀ θ, ∀ᶠ b in L, Sides s δ b θ

variable {L : Filter (Study.Cast r)}

/-- The same cast works for the whole net, all choices of
nearest point, and every positive recovery time. -/
theorem Tests.finite (h : Tests s L A ε) (hk : 1 < F.k) (he : 0 ≤ ε) :
    ∃ ρ > 0, ∀ m, Net m ρ → ∀ᶠ b in L, s.amp b.n ≤ A ∧
      ∀ t : unitInterval, 0 < (t : ℝ) →
        MeshError m (t : ℝ) (s.amp b.n) (fun θ => s.fee b θ t) ε := by
  obtain ⟨δ, ρ, K, hδ, hρ, htiny, hmean, hside⟩ := h.accuracy
  refine ⟨ρ, hρ, fun m hm => ?_⟩
  filter_upwards [h.amplitude, hmean, (eventually_all_finset m).mpr fun θ _ => hside θ]
    with b ha hv hu
  exact ⟨ha, mesh hk h.low h.high hδ hm hv.1 hv.2 hu he htiny⟩

/-- Supply the per-wire bound used by `DiagramBounds.mesh_run`
without choosing a realization simultaneously over the phase torus. -/
theorem Tests.tip (h : Tests s L A ε) (hk : 1 < F.k) (he : 0 ≤ ε)
    (t : unitInterval) (ht : 0 < (t : ℝ)) :
    Tip L (fun b θ => s.fee b θ t) ((t : ℝ) * A) ε := by
  obtain ⟨ρ, hρ, use⟩ := h.finite hk he
  refine ⟨ρ, hρ, fun m hm q hq => ?_⟩
  filter_upwards [use m hm] with b hb
  exact ((hb.2 t ht).nearest q hq).mono (fun _ => le_rfl)
    (mul_le_mul_of_nonneg_left hb.1 ht.le) le_rfl

end
end SectionConjecture.LogBound.SeedEstimates
