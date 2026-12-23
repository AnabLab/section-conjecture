import SectionConjecture.LogBound.WindowPrice.List
import SectionConjecture.LogBound.Signed.Evaluation

/-!
# Match a signed arithmetic evaluation to the window calculation

Equations (22.1)–(22.2), §23.7. Both signs at an entry are pulled
back along the same index map. Matching the prices is an eventual
condition along the prescribed ultrafilter, before taking the means.
-/

open Matrix

namespace SectionConjecture.LogBound.WindowPrice

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.ShiftedLattice
open OAI.Analysis Filter Topology
open scoped Classical

open Output Output.Family Scored

variable {ι α : Type} {W : Env ι} {R : Reg ι} {u v : Term α}

open Volume

variable [Presentation.Sound] {p r : ℝ} {n : ℕ} {U : Ultrafilter ℕ}
  {a : Fin n → Reading u v p} {z : ℕ → Terms n} {t : ℝ}

/-- Match both signs of each arithmetic row with a fixed reading.
The index may be relabelled, preserving its cloud filter. -/
def Samples (U : Ultrafilter ℕ) (a : Fin n → Reading u v p) (t : ℝ)
    (z : ℕ → Terms n) : Prop :=
  ∀ i, ∃ g : ℕ → (a i).ι, Tendsto g U (a i).W.U ∧
    ∀ᶠ j in U, (z j).plus i = (a i).plus t (g j) ∧ (z j).minus i = (a i).minus t (g j)

/-- Limits of the original signed arithmetic rows realize the exact
window increment. There is no need to identify the two limits
separately with chosen representatives of real germs. -/
theorem Samples.increment (h : Samples U a t z) (v₀ : Terms n)
    (hp : ∀ i, Tendsto (fun j => (z j).plus i) U.toFilter (𝓝 (v₀.plus i)))
    (hm : ∀ i, Tendsto (fun j => (z j).minus i) U.toFilter (𝓝 (v₀.minus i))) (i : Fin n) :
    (a i).increment t = weight u v p * (v₀.plus i - v₀.minus i) := by
  obtain ⟨g, hg, he⟩ := h i
  have h₁ := ((a i).difference t).comp hg
  have h₂ := ((hp i).sub (hm i)).const_mul (weight u v p)
  refine tendsto_nhds_unique h₁ (h₂.congr' ?_)
  filter_upwards [he] with j hj
  simp only [Function.comp_apply, hj.1, hj.2]

/-- Pull back the two actual price limits. Only the internal price
requires an independent convergence estimate. -/
theorem Samples.limits (h : Samples U a t z) (hp : 0 < p)
    (hm : ∀ i, (a i).Converges t) :
    (∀ i, Tendsto (fun j => (z j).plus i) U.toFilter (𝓝 ((prices a t).plus i))) ∧
    (∀ i, Tendsto (fun j => (z j).minus i) U.toFilter (𝓝 ((prices a t).minus i))) := by
  constructor
  · intro i
    obtain ⟨g, hg, he⟩ := h i
    have h₁ := (a i).positive_of_negative t hp (hm i)
    change Tendsto _ _ (𝓝 ((a i).positive t))
    rw [((a i).prices t (hm i) h₁).2]
    exact (h₁.comp hg).congr' (he.mono fun j hj => hj.1.symm)
  · intro i
    obtain ⟨g, hg, he⟩ := h i
    have h₁ : Tendsto ((a i).minus t) (a i).W.U (𝓝 ((a i).negative t)) := hm i
    exact (h₁.comp hg).congr' (he.mono fun j hj => hj.2.symm)

variable {l h d j : ℕ} [Fact l.Prime] {ok : ℕ → ℕ → Prop}
  {L : Hubs.Lists l h d U ok} {w : ∀ i ν, UnitGrid.Torus l (L.dim i ν)}
  {ν : Request h d} {k : Test} {b : ℕ → Signed.Block n}

/-- The complex half of the two pivot conditions in `Signed.Trials.Realized`
for an actual receiver evaluation at its selected tuple of units. -/
theorem Samples.source (hn : 0 < n) (hr : 0 < r) (q : ℝ)
    (E : Signed.Evaluation L j w ν k b)
    (hs : Samples U a (r * q) (fun i => (b i).source)) :
    E.infinite.Pivots (operands a hn hr) (weight u v p) q :=
  hs.increment E.infinite E.cp E.cm

end
end SectionConjecture.LogBound.WindowPrice
