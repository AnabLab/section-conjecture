import SectionConjecture.LogBound.Volume.Operands

/-!
# One finite test list for the two directions at both places

Lemma 22.1 (`lem:compile5`) and §23.7. The accuracy and the
finite list of decay estimates determine the normalized thresholds.
In particular neither the number of windows nor the lattice at any
one window is needed to choose the mesh.
-/

open OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice
open MeasureTheory Set Filter Topology

namespace SectionConjecture.LogBound.Volume

noncomputable section

open Flags

variable {n : ℕ} {σ : ℝ}

/-- A mesh within the chosen interval, with one tail estimate for
each item of the fixed list. -/
structure Thresholds {ι : Type*} (A : ι → Decay) (σ : ℝ) where
  positive : 0 < σ
  mesh : Increment.Mesh (σ ^ 2 / 12)
  range : ∀ q ∈ mesh.Q, q ∈ Icc 0 mesh.M
  small : ∀ j, (A j).start ≤ mesh.M ∧ (A j).bound mesh.M ^ 2 ≤ 2 * (σ ^ 2 / 12)

namespace Thresholds

variable {ι : Type*} {A : ι → Decay}

/-- Choose a single cutoff, then discretize below it. -/
def choose (A : ι → Decay) [Finite ι] (hσ : 0 < σ) : Thresholds A σ := by
  classical
  have he : 0 < σ ^ 2 / 12 := by positivity
  let M := (Decay.cutoff A he).choose
  have hm : 0 < M ∧ ∀ j, (A j).start ≤ M ∧
      (A j).bound M ^ 2 ≤ 2 * (σ ^ 2 / 12) := (Decay.cutoff A he).choose_spec
  let t := Increment.Mesh.regular he hm.1
  refine ⟨hσ, ⟨M, hm.1, t.Q.filter (· ∈ Icc 0 M), ?_⟩, ?_, hm.2⟩
  · intro x hx
    obtain ⟨q, hq, hq₀, hqx, h⟩ := t.gap x hx
    exact ⟨q, Finset.mem_filter.mpr ⟨hq, hq₀, hqx.trans hx.2⟩, hq₀, hqx, h⟩
  · exact fun _ hq => (Finset.mem_filter.mp hq).2

variable (t : Thresholds A σ)

/-- Allowance per directed increment, in signal units. -/
def allowance : ℝ := (σ ^ 2 / 12) / (1 + t.mesh.M)

/-- The fixed row allowance at each mesh point is strictly positive. -/
theorem allowance_pos : 0 < t.allowance := by
  have := t.positive
  have := t.mesh.pos
  unfold allowance
  positivity

/-- Specialize to any family of one of the listed types. -/
theorem tail {a : Operands n} (ha : ∃ j, a.Controlled (A j)) :
    (∫ q in Ioi t.mesh.M, a.increment.F q) ≤ σ ^ 2 / 12 := by
  obtain ⟨j, hj⟩ := ha
  exact a.tail_le hj t.mesh.pos.le (t.small j).1 (t.small j).2

end Thresholds

end
end SectionConjecture.LogBound.Volume
