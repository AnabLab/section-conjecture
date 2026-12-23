import SectionConjecture.LogBound.ValuedWindow.Samples
import SectionConjecture.LogBound.WindowPrice.Samples

/-!
# Pass from bounded internal prices to actual limits

Lemma 22.2 (`lem:pivot`) and Corollary 23.5 (`cor:orduse`).
At p use bounds before specializing the units. At infinity the
two filters are ultrafilters, so the sampled bound controls
the original internal program.
-/

open Matrix

namespace SectionConjecture.LogBound.ValuedWindow

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Schanuel.Pairing Filter Topology
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open Output.Family (weight)
open Volume
open scoped Classical

variable {α : Type} {u v : Term α} {n : ℕ} {p r s : ℝ}
  {l h d j : ℕ} [Fact l.Prime] {U : Ultrafilter ℕ} {ok : ℕ → ℕ → Prop}
  {L : Hubs.Lists l h d U ok} {w : ∀ i ν, UnitGrid.Torus l (L.dim i ν)}
  {ν : Request h d} {k : Test} {b : ℕ → Signed.Block n}

/-- Eventual boundedness on the chosen arithmetic cloud. -/
def Limited (U : Ultrafilter ℕ) (f : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, ∀ᶠ i in U, |f i| ≤ c

/-- A real limit exists on this very ultrafilter. -/
theorem Limited.limit {f : ℕ → ℝ} (hf : Limited U f) :
    ∃ x : ℝ, Tendsto f U.toFilter (𝓝 x) := by
  obtain ⟨c, h⟩ := hf
  have hm : ∀ᶠ i in U.toFilter, f i ∈ Set.Icc (-c) c := h.mono fun _ hi => abs_le.mp hi
  obtain ⟨x, _, ht⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map f) hm
  exact ⟨x, ht⟩

/-- For a matched row an internal bound on the suprema suffices.
Selection of the whole tuple makes the loss negligible. -/
theorem Limited.specialized {f g : ℕ → ℝ} (hf : Limited U f) (hs : L.Chosen j w)
    (hg : Signed.Matched L j w ν f g) : ∃ x : ℝ, Tendsto g U.toFilter (𝓝 x) := by
  obtain ⟨x, hx⟩ := hf.limit
  have he : Tendsto (fun i => f i - g i) U.toFilter (𝓝 0) := by
    refine L.loss_tendsto hs ?_
    filter_upwards [hg] with i hi hj
    obtain ⟨a, ha, hb⟩ := hi hj
    exact ⟨ν, a, congrArg₂ (· - ·) ha hb⟩
  exact ⟨x, by simpa only [sub_sub_cancel, sub_zero] using hx.sub he⟩

/-- Recover a complex internal limit on the original cloud using
only the corresponding bound on the sampled rows. -/
theorem source_converges [Presentation.Sound] {a : Fin n → WindowPrice.Reading u v p}
    {t : ℝ} {z : ℕ → Terms n} (hs : WindowPrice.Samples U a t z)
    (hm : ∀ i, Limited U (fun j => (z j).minus i)) (i : Fin n) :
    (a i).Converges t := by
  obtain ⟨g, hg, he⟩ := hs i
  obtain ⟨x, hx⟩ := (hm i).limit
  have e : U.map g = (a i).W.U := Ultrafilter.eq_of_le hg
  apply (a i).converges_of_limit t (b := x)
  rw [← e]
  change Tendsto _ (Filter.map g U.toFilter) _
  rw [tendsto_map'_iff]
  exact hx.congr' (he.mono fun j hj => hj.2)

end
end SectionConjecture.LogBound.ValuedWindow
