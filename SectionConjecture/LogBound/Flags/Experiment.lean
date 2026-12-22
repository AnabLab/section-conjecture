import SectionConjecture.LogBound.Flags.Maximal
import SectionConjecture.LogBound.Flags.Orbit
import SectionConjecture.LogBound.Flags.Phases

/-!
# Common arithmetic samples before the geometric choices

Lemma 23.2 (`lem:orbit`) and the first part of §23's application to
Theorem 19.1. The finite data can include the sheet and the restrictions
of all embeddings to the finite data field. The failure event is joint
over all requests and retained prescriptions.

The bound here uses failure threshold one half, as in `Prefixes`. The
smaller tolerances for row means go into the definition of failure.
-/

open Filter MeasureTheory Set ProbabilityTheory Topology
open scoped Classical ENNReal

namespace SectionConjecture.LogBound.Flags

noncomputable section

/-- The law at a fixed scale in §23. The phase includes both the nonprivate
angles and the starting point for translation on the private torus. The map
`shift` moves the latter and preserves the joint law with the auxiliary data.
Every replica is tested on the same sample. -/
structure Experiment where
  Θ : Type
  [space : MeasurableSpace Θ]
  Y : ℕ → Type
  [aux : ∀ b, MeasurableSpace (Y b)]
  μ : Measure Θ
  [prob : IsProbabilityMeasure μ]
  κ : ∀ b, Kernel Θ (Y b)
  [markov : ∀ b, IsMarkovKernel (κ b)]
  shift : Θ → Θ
  invariant : ∀ b, MeasurePreserving (Prod.map shift (id : Y b → Y b)) (μ ⊗ₘ κ b) (μ ⊗ₘ κ b)
  fail : ∀ b, ℕ → Set (Θ × Y b)
  measurable : ∀ b j, MeasurableSet (fail b j)
  colors : ℕ
  color : ∀ b, Θ × Y b → Fin colors

attribute [instance] Experiment.space Experiment.aux Experiment.prob Experiment.markov

namespace Experiment

variable (e : Experiment)

/-- A quarter of the mass suffices for §23. The starting index is allowed
to depend on the replica, as in the iterated limit in `lem:orbit`. -/
def Sparse : Prop := ∀ j, ∀ᶠ b in atTop, (e.μ ⊗ₘ e.κ b).real (e.fail b j) ≤ 1 / 4

/-- One phase, a subsequence of cloud indices, one sample at each index
and a common choice of the finite data. -/
structure Run where
  phase : e.Θ
  index : ℕ → ℕ
  asc : StrictMono index
  sample : ∀ l, e.Y (index l)
  mark : Fin e.colors
  fixed : ∀ l, e.color (index l) (phase, sample l) = mark

/-- At replica `j`, index `l`, and orbit position `i`, all arithmetic tests pass. -/
def Run.ok {e : Experiment} (r : e.Run) (j l i : ℕ) : Prop :=
  ((Prod.map e.shift id)^[i] (r.phase, r.sample l)) ∉ e.fail (r.index l) j

/-- Successful replica along the chosen sequence, before fixing an ultrafilter. -/
def Run.success {e : Experiment} (r : e.Run) (j : ℕ) : Prop :=
  ∀ᶠ l in atTop, ∀ N : ℕ, (N : ℝ) / 2 ≤ ∑ i : Fin N, if r.ok j l i then (1 : ℝ) else 0

/-- The choices available at the start of the geometric construction in §23.
One free ultrafilter works for all successful replicas. -/
structure Outcome extends e.Run where
  often : ∃ᶠ j in atTop, toRun.success j
  cloud : Ultrafilter ℕ
  free : cloud.toFilter ≤ atTop

/-- The prefix counts persist on every free ultrafilter. -/
theorem Outcome.prefixes {e : Experiment} (r : e.Outcome) (j : ℕ) (hj : r.success j) :
    Prefixes r.cloud (r.ok j) :=
  fun N => (hj.filter_mono r.free).mono fun _ h => h N

private def safe (b j : ℕ) :=
  Phases.controlled (Prod.map e.shift id) (e.fail b j) (1 / 2)

private theorem safe_measurable (b j : ℕ) : MeasurableSet (e.safe b j) :=
  Phases.measurableSet_controlled (e.invariant b).measurable (e.measurable b j) _

private theorem safe_mass (h : e.Sparse) (j : ℕ) :
    ENNReal.ofReal (1 / 2) ≤ liminf (fun b => (e.μ ⊗ₘ e.κ b) (e.safe b j)) atTop := by
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [h j] with b hb
  have hm : (e.μ ⊗ₘ e.κ b).real (e.safe b j)ᶜ * (1 / 2) ≤ (1 / 4 : ℝ) :=
    (Phases.maximal (e.invariant b) (e.measurable b j) _).trans hb
  rw [measureReal_compl (e.safe_measurable b j), probReal_univ] at hm
  apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr
  change 1 / 2 ≤ (e.μ ⊗ₘ e.κ b).real (e.safe b j)
  linarith

/-- Lemma 23.2 (`lem:orbit`) up to the choice of the ultrafilter.
Refine the sequence that realizes the prefixes to keep the finite labels
constant. This refinement works for all the successful replicas at once. -/
theorem run (h : e.Sparse) : ∃ r : e.Run, ∃ᶠ j in atTop, r.success j := by
  let X (b : ℕ) (z : e.Θ × e.Y b) (j : ℕ) := if z ∈ e.safe b j then true else false
  have hx (b) : Measurable (X b) :=
    Measurable.of_eval fun j =>
      Measurable.ite (e.safe_measurable b j) measurable_const measurable_const
  have hm (j) : ENNReal.ofReal (1 / 2) ≤
      liminf (fun b => (e.μ ⊗ₘ e.κ b) {z | X b z j = true}) atTop := by
    simpa [X] using e.safe_mass h j
  obtain ⟨θ, x, ho, s, hs, y, hy⟩ :=
    Phases.fixed_phase e.κ X hx e.μ (ENNReal.ofReal_pos.mpr (by norm_num)) hm
  have he : ∃ᶠ l in atTop, ∃ c, e.color (s l) (θ, y l) = c :=
    (Eventually.of_forall fun _ => ⟨_, rfl⟩).frequently
  obtain ⟨c, hc⟩ := frequently_exists.mp he
  obtain ⟨g, hg, hg'⟩ := extraction_of_frequently_atTop hc
  refine ⟨⟨θ, s ∘ g, hs.comp hg, fun l => y (g l), c, hg'⟩, ho.mono fun j hj => ?_⟩
  filter_upwards [hg.tendsto_atTop.eventually (eventually_gt_atTop j)] with l hl
  have hsafe : (θ, y (g l)) ∈ e.safe (s (g l)) j := by
    simpa [X, hj] using hy (g l) j hl
  simpa [Run.ok] using Phases.count hsafe

/-- The free ultrafilter is chosen after the common sequence and before any
geometric tests are specified. -/
theorem outcome (h : e.Sparse) : Nonempty e.Outcome := by
  obtain ⟨r, hr⟩ := e.run h
  exact ⟨⟨r, hr, Ultrafilter.of atTop, Ultrafilter.of_le atTop⟩⟩

end Experiment

end

end SectionConjecture.LogBound.Flags
