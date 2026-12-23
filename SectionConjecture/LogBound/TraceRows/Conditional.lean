import SectionConjecture.LogBound.TraceRows.Fixed
import OAI.NumberTheory.Transcendence.VolumeComparison.TensorSeries.SmallMean

/-!
# The full mean at fixed other complex data

Lemma 22.4 and (23.3). Zero contributions can occur, for
example, when the embedding fails the fixed ground condition.
-/

namespace SectionConjecture.LogBound.TraceRows

noncomputable section

open MeasureTheory Filter Set Trace
open OAI.NumberTheory.Transcendence.VolumeComparison

variable {g m : ℕ} {r : Region g} {K L M A : ℝ}
  {X Y Ω : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Ω]
  {μ : Measure X} {ν : Measure Y} {ρ : Measure Ω}

/-- At fixed other data, only the labelled fibre and the
perturbation must have their prescribed joint law. The arc
endpoint can depend arbitrarily on the point of this fibre. -/
def Slice (r : Region g) (m : ℕ) (K L M : ℝ) (ν : Measure Y) (f : Y → ℝ) : Prop :=
  (∀ᵐ z ∂ν, f z = 0) ∨
  ∃ (T : Internal r.B r.D r.U r.b L M m)
    (x : Y → Index g m × (Fin g → ℝ)) (y : Y → Space g),
    MeasurePreserving x ν (Trace.law g m) ∧
    ∀ᵐ z ∂ν, ((x z).1 ∈ T.good → y z ∈ r.C) ∧ f z ≤ T.error r.κ K (x z) (y z)

/-- For one such slice the loss is bounded by the trace fee.
The argument only needs integrability of the actual loss. -/
theorem Slice.mean {f : Y → ℝ} (h : Slice r m K L M ν f)
    (hr : r.Controls m K L M A) (hm : 1 ≤ m) (hp : 0 ≤ fee m K L M A)
    (hf : Integrable f ν) :
    (∫ z, f z ∂ν) ≤ fee m K L M A := by
  rcases h with h | ⟨T, x, y, hx, he⟩
  · rw [integral_congr_ae (g := fun _ => 0) h, integral_zero]
    exact hp
  obtain ⟨w, -, hw, hu, ht⟩ := hr T
  have h' := cost_le hm hx hu (Z := 1) hf (he.mono fun z hz => by
    rw [one_mul]
    exact hz.2.trans (hw _ _ hz.1))
  rw [one_mul] at h'
  exact h'.trans ht

/-- Take the mean over the label and the perturbation before
integrating over the rest. No measurable selection of atlases,
chart lifts, or maximizing points across the slices is needed. -/
theorem integrate [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {rep : X × Y → Ω} (hd : MeasurePreserving rep (μ.prod ν) ρ) {f : Ω → ℝ}
    (hn : ∀ᵐ z ∂ρ, 0 ≤ f z) (hf : Integrable f ρ) (hr : r.Controls m K L M A)
    (hm : 1 ≤ m) (hp : 0 ≤ fee m K L M A)
    (hs : ∀ᵐ x ∂μ, Slice r m K L M ν (fun y => f (rep (x, y)))) :
    Fund ρ f (fee m K L M A) := by
  refine ⟨hn, hf, ?_⟩
  have hi : Integrable (fun z => f (rep z)) (μ.prod ν) := hd.integrable_comp_of_integrable hf
  have he := integral_map hd.measurable.aemeasurable (f := f)
    (by rw [hd.map_eq]; exact hf.aestronglyMeasurable)
  rw [hd.map_eq] at he
  rw [he, integral_prod _ hi]
  refine le_trans (integral_mono_ae hi.integral_prod_left
    (integrable_const (fee m K L M A)) ?_) ?_
  · exact (hs.and hi.prod_right_ae).mono fun _ hx => hx.1.mean hr hm hp hx.2
  · simp

end
end SectionConjecture.LogBound.TraceRows
