import SectionConjecture.LogBound.PeriodBoxes.Channels
import SectionConjecture.LogBound.PeriodBoxes.Auxiliary

/-!
# All receiver observations from the same cloud

Proposition 12.1 and §23.8. Once the point, alternative laws,
local parameters and tests are given, the one working condition
produces a probability model and the observations on that model.
-/

namespace SectionConjecture.LogBound.PeriodBoxes

noncomputable section


open SAV OAI.NumberTheory.Transcendence
open MeasureTheory ProbabilityTheory
open PeriodBounds PeriodBounds.ReturnBounds PeriodBounds.ExactCosts Arith
open scoped EmbeddingLaw
open Marking Vertical AGp.Mark Topology Filter JointPlan ReceiverCost AffinePackets Sampling
open scoped Classical
attribute [local instance] Model.space Model.prob Model.aux Model.markov

variable {F : Type} [Field F] [Algebra F ℂ] {A : AbVar F} {h : ℕ}
  {W : Set ((model A).pt (base F ℂ))}
  [NumberField F] {K ι : Type} [Field K] [Algebra F K]
  {L E : IntermediateField F K} {T : Tower} {x : ι → K}
  {G : Graph E x L} {D : Generic A L h T.n} {B : D.Charts}
  (w : Box A h W) (P : G.Points B) (s : Sample E (G.model B))
  [Algebra F s.L] [IsScalarTower F E s.L]
  (z : Records h T.n)
  {M : Type} [Field M] [CharZero M] [Algebra.IsAlgebraic ℚ M]
  (g : s.L →+* M)
  {J : Type} [Fintype J] {X : J → Type} [∀ j, MeasurableSpace (X j)]
  [NeZero T.D] [MeasurableSpace (Records h T.D)] [MeasurableSingletonClass (Records h T.D)]
  {μ : Records h T.D → ∀ j, Measure (X j)} [∀ i j, IsProbabilityMeasure (μ i j)]
  (e : ∀ i j, Event (μ i j))
attribute [local instance] lawOver_prob

attribute [local instance] Auxiliary.angle Auxiliary.prob Auxiliary.archSpace
  Auxiliary.space Auxiliary.archMarkov Auxiliary.markov

variable [IsAlgClosed K] {a : ℕ}
  (ha : topologicalKrullDim A.sch.left = (a : WithBot ℕ∞))
  (hh : h = 2 * a) (hd : 2 * (w.q + 1) ≤ T.D)
  (u : Auxiliary (Records h T.D) (M →+* ℂ) X) (b : ℕ)

/-- The arithmetic model after the one working condition. -/
def Box.experiment : Model := by
  have := w.selected_prob P s z g e ha hh hd
  exact u.experiment (selected P s z g e W)

/-- Original joint distribution and its projection to this
experiment. No comparison of different cloud indices is needed. -/
def Box.draw : JointPlan.Source (w.experiment P s z g e ha hh hd u) b h := by
  have := w.selected_prob P s z g e ha hh hd
  let S := u.experiment (selected P s z g e W)
  have hu : IsMarkovKernel (show Kernel _ (S.Ω × S.Y b) from u.draw b) :=
    u.draw_markov b
  exact w.source P s z g e S b (u.draw b)
    ha hh hd (u.after b (selected P s z g e W))

/-- The complex projection retains the original ordinary angles. -/
def Box.complex : JointPlan.Channel (w.draw P s z g e ha hh hd u b) := by
  have := w.selected_prob P s z g e ha hh hd
  let S := u.experiment (selected P s z g e W)
  have hu : IsMarkovKernel (show Kernel _ (S.Ω × S.Y b) from u.draw b) :=
    u.draw_markov b
  exact w.arch P s z g e S b (u.draw b)
    ha hh hd (u.after b (selected P s z g e W)) (fun _ => Kernel.const _ u.θ ×ₖ u.L b)
    (fun y => ((y.1.2.1, y.1.2.2.1), y.1.1, y.2.1))
    (by dsimp [S, Auxiliary.experiment]; fun_prop)
    (fun _ => Eventually.of_forall (u.atArch b))

/-- Each local request is a projection of that very draw. -/
def Box.localAt (j : J) : JointPlan.Channel (w.draw P s z g e ha hh hd u b) := by
  have := w.selected_prob P s z g e ha hh hd
  let S := u.experiment (selected P s z g e W)
  have hu : IsMarkovKernel (show Kernel _ (S.Ω × S.Y b) from u.draw b) :=
    u.draw_markov b
  exact w.receiver P s z g e S b (u.draw b)
    ha hh hd (u.after b (selected P s z g e W)) j (fun _ => u.R b j)
    (fun y => ((y.1.2.1, y.1.2.2.2 j), y.2.2 j))
    (by dsimp [S, Auxiliary.experiment]; fun_prop)
    (fun _ => Eventually.of_forall fun x => u.atReceiver b x j)

end
end SectionConjecture.LogBound.PeriodBoxes
