import SectionConjecture.LogBound.JointPlan.Phases
import SectionConjecture.LogBound.Construction.Disks

/-!
# Combining the boundary estimates on the same root cover

Equation (21.1) and addendum Propositions `prop:prep`
and `prop:markings`. The coordinates used for one moving
or Tate occurrence may be reused at many others.
-/

namespace SectionConjecture.LogBound.JointPlan

noncomputable section

open MeasureTheory Filter Topology
open OAI.NumberTheory.Transcendence.VolumeComparison
open OAI.Analysis.Harmonic
open Flags Flags.PhaseTests

open Construction

variable {d m n : ℕ} {ε b o a k : ℝ} {r : Regime}

/-- A preparation estimate in the coordinates of one occurrence,
before taking the common root cover. -/
structure Piece (d : ℕ) (ε : ℝ) where
  m : ℕ
  roots : Roots d m
  f : (Fin m → Circle) × Circle → ℝ
  positive : ∀ x, 0 ≤ f x
  integrable : Integrable (fun x => f x ^ 2) ((hue (Fin m)).prod circleMeasure)
  small : (∫ x, f x ^ 2 ∂((hue (Fin m)).prod circleMeasure)) ≤ ε ^ 2

/-- One occurrence at its actual phases on the joint sample. -/
theorem Piece.estimate (z : Piece d ε) :
    Expression ((law d).prod circleMeasure) ε (z.f ∘ z.roots.read) 1 := by
  have h := z.roots.preserves
  refine .leaf _ (fun _ => z.positive _) (h.integrable_comp_of_integrable z.integrable) ?_
  have ha := z.integrable.aestronglyMeasurable
  rw [← h.map_eq] at ha
  have he := integral_map h.measurable.aemeasurable ha
  rw [h.map_eq] at he
  exact he.symm.trans_le z.small

/-- Pointwise comparison to the sum of the occurrence errors.
The separate bounds are at the original phases, while the total
error g is evaluated after pulling everything to one sample. -/
structure Preparation (d : ℕ) (b : ℝ) where
  n : ℕ
  ε : ℝ
  nonneg : 0 ≤ ε
  budget : n * ε ≤ b
  leaves : Fin n → Piece d ε
  g : UnitAddTorus (Fin d) × Circle → ℝ
  positive : ∀ x, 0 ≤ g x
  integrable : Integrable (fun x => g x ^ 2) ((law d).prod circleMeasure)
  compare : ∀ x, g x ≤ ∑ i, (leaves i).f ((leaves i).roots.read x)

/-- Energy on the boundary circle, before integrating in the
private angles. -/
def Preparation.energy (z : Preparation d b) (w : UnitAddTorus (Fin d)) :=
  ∫ u, z.g (w, u) ^ 2 ∂circleMeasure

/-- Pull back each occurrence separately, combine by Minkowski,
then separate the sampling circle. No uniform error in a phase
or maximum over markings is needed. -/
theorem Preparation.average (z : Preparation d b) :
    (∫ w, z.energy w ∂law d) ≤ b ^ 2 := by
  have hh : Expression ((law d).prod circleMeasure) z.ε z.g (∑ _ : Fin z.n, 1) :=
    .node z.g z.positive z.integrable (fun i => (z.leaves i).f ∘ (z.leaves i).roots.read)
      (fun _ => 1) (fun i => (z.leaves i).estimate) z.compare
  have he := hh.estimate z.nonneg
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at he
  rw [integral_prod _ z.integrable] at he
  exact he.trans (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) z.nonneg) z.budget 2)

/-- The raw disk and boundary measurements of one label. All
private angles refer to the same realization of the boundary. -/
structure CirclesAt (r : Regime) (k : ℝ) (W : Windows d n) (b o a : ℝ)
    (j : Fin W.rows) : Prop where
  samples : ∃ z : Preparation d b, ∀ w,
    ∃ s : DiskSample r k o (meanSq (W.inner j w)),
      Nonempty (Boundary s (W.boundary w j) (z.energy w))
  centre : ∀ i, dist (W.centre j i) (W.target j i) ≤ a

/-- Obtain the averaged hypothesis of (21.1) for one label. -/
theorem CirclesAt.circles {W : Windows d n} {j : Fin W.rows}
    (z : CirclesAt r k W b o a j) : Circles r k W b o a j := by
  obtain ⟨u, hu⟩ := z.samples
  exact ⟨⟨u.energy, u.average, hu⟩, z.centre⟩

end
end SectionConjecture.LogBound.JointPlan
