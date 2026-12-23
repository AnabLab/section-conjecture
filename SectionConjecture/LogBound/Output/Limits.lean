import SectionConjecture.LogBound.Output.Price
import SectionConjecture.LogBound.Scored.Control

/-!
# Separate limits of the two actual prices

Lemma 22.2 (`lem:pivot`), (22.2) and Lemma 22.4. Read the two
prices using the same cloud with the cost bounds on the full programs.
-/

open Matrix

namespace SectionConjecture.LogBound.Output

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Scored
open scoped Classical

open Pivot Stack Stack.Window Schanuel.Pairing

variable {ι α : Type} {W : Env ι} {R : Reg ι} {u v : Term α}

open OAI.Analysis ShiftedLattice Filter Topology

namespace Family

variable (S : Family W R u v)
variable (L : ∀ i, Bool → (Matrix (R i) (R i) ℂ)ˣ) (Z : ∀ i, Matrix (R i) (R i) ℂ)

/-- Positive price, read along the specified cloud. -/
def positive : ℝ := (trim W.U (S.plus L Z)).toReal

/-- Negative price. The definition itself has no last gates, marking
changes or permutation argument. -/
def negative : ℝ := (trim W.U S.minus).toReal

private theorem of_bound {U : Ultrafilter ι} {f : ι → ℝ} {c : ℝ}
    (h : ∀ᶠ i in U.toFilter, |f i| ≤ c) :
    Tendsto f U (𝓝 (trim U f).toReal) ∧ |(trim U f).toReal| ≤ c := by
  have hm : ∀ᶠ i in U.toFilter, f i ∈ Set.Icc (-c) c := h.mono fun _ hi => abs_le.mp hi
  obtain ⟨x, hx, ht⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map f) hm
  have e : trim U f = algebraMap ℝ _ x := trim_tendsto_iff.mpr ht
  rw [e, RealGerm.toReal_ofReal]
  exact ⟨ht, abs_le.mpr hx⟩

variable {k r E : ℝ}

/-- Control of the positive scored program implies its own real limit. -/
theorem positive_limit
    (h : ∀ᶠ i in W.U, ((S.T i).tensor (L i) (Z i)).Control (W.bell i) k r E) :
    Tendsto (S.plus L Z) W.U (𝓝 (S.positive L Z)) ∧
      |S.positive L Z| ≤ r * (3 * E + E ^ 3) :=
  of_bound (h.mono fun _ hi => hi.volume)

/-- Only control of the fixed internal program is needed for this limit. -/
theorem negative_limit
    (h : ∀ᶠ i in W.U, (S.T i).internal.Control (W.bell i) k r E) :
    Tendsto S.minus W.U (𝓝 S.negative) ∧ |S.negative| ≤ r * (3 * E + E ^ 3) :=
  of_bound (h.mono fun _ hi => hi.volume)

/-- Lemma 22.2 on the complex cloud, with the raw prices computed from
the actual scored matrices. The remaining geometric calculation is the
reading of the two independent images in (22.1) (`eq:sign5`). -/
theorem pivot [Presentation.Sound] (p : ℝ)
    (hp : ∀ᶠ i in W.U, ((S.T i).tensor (L i) (Z i)).Control (W.bell i) k r E)
    (hn : ∀ᶠ i in W.U, (S.T i).internal.Control (W.bell i) k r E)
    (x y : Cell W ((pair R).post W.thermalScale)) (hx : x.val = (S.independent L Z).lat)
    (hy : y.val = (S.independent L 0).lat) :
    2 * p * (vol x - vol y) = weight u v p * (S.positive L Z - S.negative) :=
  S.cell L Z p (S.positive_limit L Z hp).1 (S.negative_limit hn).1 x y hx hy

end Family

end
end SectionConjecture.LogBound.Output
