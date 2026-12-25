import SectionConjecture.LogBound.SeedEstimates.Recovery
import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.MeanCost
import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.MeshCosts

/-!
# Conditional mean and recovery on a finite net

[M], §K3.6, `eq:K3-square`. Use the lower density comparison
of exit measure with Haar measure and the upper bound for each
fixed phase in the finite net.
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

/-- A conditional lower bound for the diagonal, together with
the sole comparison of exit law and Haar law that is needed.
The law can vary with the sample. -/
def Lower (s : Study r) (b : Study.Cast r) (K : ℝ≥0) (η : ℝ) : Prop :=
  ∃ ν : Measure Circle, IsProbabilityMeasure ν ∧
    circleMeasure ≤ (K : ℝ≥0∞) • ν ∧ ∀ x,
      2 * s.amp b.n ^ 2 ≤ (∫ w, s.diag b.n (pair x w) ^ 2 ∂ν) + η

/-- The diagonal alone must vary little off the net. -/
structure Resolution (s : Study r) (b : Study.Cast r) (ρ η : ℝ) : Prop where
  continuous : Continuous (s.diag b.n)
  close (θ θ' : Torus) : dist θ' θ ≤ ρ →
    |s.diag b.n θ ^ 2 - s.diag b.n θ' ^ 2| ≤ η

/-- The upper bound controls the negative part of the deficit.
The conditional estimate then gives an absolute mean bound on
each slice and hence also on the product. -/
theorem mean (hδ : 0 ≤ δ) (hR : s.MeshScale) (hm : Net m ρ)
    (hc : Resolution s b ρ (2 * δ)) (hl : Lower s b K (2 * δ))
    (hu : ∀ θ ∈ m, Sides s δ b θ) :
    ∃ V : Set (Measure Circle),
      Settlement m V (s.amp b.n) (s.diag b.n) ((6 + 5 * K) * (2 * δ)) := by
  obtain ⟨ν, hp, hn, hl⟩ := hl
  refine ⟨insert circleMeasure {ν}, settle (V := {ν}) (K := K)
    ?_ ⟨ν, rfl, hn⟩ hc.continuous (by positivity) hm hc.close ?_ ?_⟩
  · rintro _ rfl
    exact hp
  · intro θ hθ
    unfold gap
    linarith only [(hu θ hθ).upper hR]
  · rintro _ rfl
    exact hl

/-- Simultaneous recovery at each positive time. Only the
finitely many side estimates in `m` enter. -/
theorem mesh (hk : 1 < F.k) (hJ : 0 ≤ s.J) (hJ' : 0 ≤ s.J')
    (hδ : 0 ≤ δ) (hm : Net m ρ)
    (hc : Resolution s b ρ (2 * δ)) (hl : Lower s b K (2 * δ))
    (hu : ∀ θ ∈ m, Sides s δ b θ) (he : 0 ≤ ε)
    (htiny : 3 * ((6 + 5 * K) * (2 * δ)) ≤ ε ^ 2)
    (t : unitInterval) (ht : 0 < (t : ℝ)) :
    MeshError m (t : ℝ) (s.amp b.n) (fun θ => s.fee b θ t) ε := by
  obtain ⟨V, h⟩ := mean hδ (s.ruler hk hJ hJ') hm hc hl hu
  refine h.gratuity (by positivity) (mul_nonneg ht.le (s.amp_nonneg hk _)) ?_ ?_ he htiny
  · exact fun θ => div_nonneg dist_nonneg (uMac_pos hk _).le
  · intro θ hθ
    refine ((hu θ hθ).recover hδ hJ hJ' t ht).trans (add_le_add le_rfl ?_)
    exact le_mul_of_one_le_left (by positivity) (by linarith [K.coe_nonneg])

end
end SectionConjecture.LogBound.SeedEstimates
