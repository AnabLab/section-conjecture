import SectionConjecture.LogBound.RowLaws.Thermal
import SectionConjecture.LogBound.PeriodBoxes.Auxiliary

/-!
# Local laws on the common parameter space

Section 23.8, items 1–4 and addendum Supplement 4. Use one
cloud index, all the positive parameters of that cloud, a
single alternative and the ordinary and private angles.
-/

namespace SectionConjecture.LogBound.RowLaws

noncomputable section

open MeasureTheory ProbabilityTheory
open OAI.NumberTheory.Transcendence
open PeriodBounds ExactCosts Arith VolumeComparison
open scoped EmbeddingLaw OAI.Analysis.Harmonic
open Flags Flags.PhaseTests PeriodBoxes

/-- The retained levels at one scale and the sizes of the
two independent products of root circles. -/
structure Parameters where
  Λ : Type
  [finite : Fintype Λ]
  weight : Λ → ℝ
  positive : ∀ a, 0 < weight a
  ordinary : ℕ
  privateDim : ℕ

attribute [local instance] Parameters.finite

namespace Parameters

variable (c : Parameters) (p : ℕ) [Fact p.Prime] (I J : Type) [MeasurableSpace I] [Fintype J]

/-- At the receivers the parameter is multiplied by the
prescribed weight, independently of the replica index. -/
abbrev charge (b : ℕ) (a : c.Λ) := c.weight a * VolumeComparison.tick b

/-- All the retained charges are strictly positive. -/
theorem charge_pos (b : ℕ) (a : c.Λ) : 0 < c.charge b a :=
  mul_pos (c.positive _) (VolumeComparison.tick_pos b)

/-- The ordinary angles, alternative and all full embeddings.
These are shared through the entire cloud limit. -/
abbrev Base :=
  UnitAddTorus (Fin c.ordinary) × I × JointSampling.Arch × (J → JointSampling.Receive p)

/-- A copy of each parameter for the current cloud index. -/
abbrev Prices (b : ℕ) :=
  Copy (Warm none (VolumeComparison.tick b)) ×
    (J → ∀ a, Copy (Warm (JointSampling.prime p) (c.charge b a)))

/-- The complete sample on which to list the exceptional sets
and row functions before making any subsequence choice. -/
abbrev Point (b : ℕ) :=
  (c.Base p I J × c.Prices p J b) × UnitAddTorus (Fin c.privateDim)

variable (r : Roof qbar Set.univ)
  (bad : ∀ b : ℕ, ℕ → Set (c.Point p I J b)) (hm : ∀ b j, MeasurableSet (bad b j))

/-- The local kernels from the adelic comparison, used on the
same marked data and ordinary angles. One colour suffices
because the whole base is shared. -/
def auxiliary :
    Auxiliary I JointSampling.Arch (fun _ : J => JointSampling.Receive p) where
  Θ := UnitAddTorus (Fin c.ordinary)
  θ := law c.ordinary
  Y b := Copy (Warm none (VolumeComparison.tick b))
  V b _ := ∀ a, Copy (Warm (JointSampling.prime p) (c.charge b a))
  L b := atInfinity r (VolumeComparison.tick_pos b) I
  archMarkov b := infinity_markov r (VolumeComparison.tick_pos b)
  R b _ := atPlace r (JointSampling.prime p) (c.charge_pos b) I
  markov b _ := place_markov r (JointSampling.prime p) (c.charge_pos b)
  d := c.privateDim
  colors := 1
  label _ _ := 0
  bad := bad
  measurable := hm

end Parameters

end
end SectionConjecture.LogBound.RowLaws
