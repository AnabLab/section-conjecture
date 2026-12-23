import SectionConjecture.LogBound.PeriodBoxes.Shared

/-!
# The draws and measurable tests on a single experiment

Section 23.8. The local kernel at each place acts on the
same alternative and the embedding selected at that place.
Keep every such choice as part of the draw.
-/

namespace SectionConjecture.LogBound.PeriodBoxes

noncomputable section

open MeasureTheory ProbabilityTheory

/-- One list of local distributions, with finite labels and
exceptional sets on the same arithmetic experiment. The ordinary
angle space is common to all cloud indices. -/
structure Auxiliary (I Z : Type) [MeasurableSpace I] [MeasurableSpace Z]
    {J : Type} [Fintype J] (X : J → Type) [∀ j, MeasurableSpace (X j)] where
  Θ : Type
  [angle : MeasurableSpace Θ]
  θ : Measure Θ
  [prob : IsProbabilityMeasure θ]
  Y : ℕ → Type
  [archSpace : ∀ b, MeasurableSpace (Y b)]
  V : ℕ → J → Type
  [space : ∀ b j, MeasurableSpace (V b j)]
  L : ∀ b, Kernel (I × Z) (Y b)
  [archMarkov : ∀ b, IsMarkovKernel (L b)]
  R : ∀ b j, Kernel (I × X j) (V b j)
  [markov : ∀ b j, IsMarkovKernel (R b j)]
  d : ℕ
  colors : ℕ
  label : ∀ b, (Θ × I × Z × ∀ j, X j) × (Y b × ∀ j, V b j) → Fin colors
  bad : ∀ b, ℕ → Set (((Θ × I × Z × ∀ j, X j) × (Y b × ∀ j, V b j)) ×
    UnitAddTorus (Fin d))
  measurable : ∀ b j, MeasurableSet (bad b j)

attribute [local instance] Auxiliary.angle Auxiliary.prob Auxiliary.archSpace
  Auxiliary.space Auxiliary.archMarkov Auxiliary.markov

variable {I Z : Type} [MeasurableSpace I] [MeasurableSpace Z]
  {J : Type} [Fintype J] {X : J → Type} [∀ j, MeasurableSpace (X j)]
  (u : Auxiliary I Z X) (b : ℕ)

/-- The parameter law at the chosen alternative and tuple
of embeddings. -/
abbrev Auxiliary.joint : Kernel (I × Z × ∀ j, X j) (u.Y b × ∀ j, u.V b j) :=
  LocalDraw.family (π := fun x => (x.1, x.2.1)) (ρ := fun j x => (x.1, x.2.2 j))
    (by fun_prop) (fun _ => by fun_prop) (u.L b) (u.R b)

/-- Add the ordinary angles and keep all the original data. -/
abbrev Auxiliary.draw := shared u.θ (u.joint b)

/-- Rearranging the original sample preserves the Markov property. -/
theorem Auxiliary.draw_markov : IsMarkovKernel (u.draw b) :=
  Kernel.IsMarkovKernel.map (LocalDraw.sample u.θ (u.joint b)) (by fun_prop)

/-- The experiment after conditioning on the chosen event. -/
def Auxiliary.experiment (ν : Measure (I × Z × ∀ j, X j)) [IsProbabilityMeasure ν] :
    Sampling.Model where
  Ω := u.Θ × I × Z × ∀ j, X j
  μ := u.θ.prod ν
  Y b := u.Y b × ∀ j, u.V b j
  κ b := Kernel.prodMkLeft u.Θ (u.joint b)
  d := u.d
  colors := u.colors
  label := u.label
  bad := u.bad
  measurable := u.measurable

attribute [local instance] Sampling.Model.space Sampling.Model.aux Sampling.Model.prob
  Sampling.Model.markov

/-- Push forward the original law to the draw for this cloud.
The angle distribution is independent of the cloud index. -/
theorem Auxiliary.after (ν : Measure (I × Z × ∀ j, X j)) [IsProbabilityMeasure ν] :
    (u.draw b) ∘ₘ ν = (u.experiment ν).μ ⊗ₘ (u.experiment ν).κ b :=
  shared_law u.θ (u.joint b) ν

/-- At the complex place the distribution includes the same
ordinary angles as the task for the entire cloud. -/
theorem Auxiliary.atArch (x : I × Z × ∀ j, X j) :
    MeasurePreserving (fun y => ((y.1.2.1, y.1.2.2.1), y.1.1, y.2.1))
      (u.draw b x)
      (((Kernel.const _ u.θ ×ₖ u.L b) (x.1, x.2.1)).map (Prod.mk (x.1, x.2.1))) :=
  shared_project u.θ (u.joint b) x
    (π := fun y => ((y.2.1.1, y.2.1.2.1), y.1, y.2.2.1)) <|
    LocalDraw.arch u.θ (π := fun y => (y.1, y.2.1)) (ρ := fun j y => (y.1, y.2.2 j))
      (by fun_prop) (fun _ => by fun_prop) (u.L b) (u.R b) x

/-- A single receiver sees precisely its own local law at the
chosen alternative. -/
theorem Auxiliary.atReceiver (x : I × Z × ∀ j, X j) (j : J) :
    MeasurePreserving (fun y => ((y.1.2.1, y.1.2.2.2 j), y.2.2 j))
      (u.draw b x) ((u.R b j (x.1, x.2.2 j)).map (Prod.mk (x.1, x.2.2 j))) :=
  shared_project u.θ (u.joint b) x
    (π := fun y => ((y.2.1.1, y.2.1.2.2 j), y.2.2.2 j)) <|
    LocalDraw.receiver u.θ (π := fun y => (y.1, y.2.1)) (ρ := fun j y => (y.1, y.2.2 j))
      (by fun_prop) (fun _ => by fun_prop) (u.L b) (u.R b) x j

end
end SectionConjecture.LogBound.PeriodBoxes
