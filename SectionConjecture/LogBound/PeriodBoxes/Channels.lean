import SectionConjecture.LogBound.PeriodBoxes.Draw

/-!
# Receiver and complex observations of the same draw

Proposition 12.1 (`prop:two`) and §23.8. The local
kernel hypotheses here concern a single projection, before
the working event. Conditioning on that event may change
the distribution of the alternatives.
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

variable [IsAlgClosed K] {a : ℕ} (S : Model) (b : ℕ)
  (κ : Kernel (Records h T.D × (M →+* ℂ) × ∀ j, X j) (S.Ω × S.Y b)) [IsMarkovKernel κ]
  (ha : topologicalKrullDim A.sch.left = (a : WithBot ℕ∞))
  (hh : h = 2 * a) (hd : 2 * (w.q + 1) ≤ T.D)
  (hk : κ ∘ₘ ProbabilityTheory.cond
    (average (component (lawOver (g.comp (algebraMap F s.L))) e))
    (working P s z g W X) = S.μ ⊗ₘ S.κ b)
  {V : Type} [MeasurableSpace V]

/-- Only the law of this particular receiver under the local
kernel remains to be supplied. Its embedding and counted
sheets are already determined by the actual simultaneous draw. -/
def Box.receiver (j : J) (K₁ : Records h T.D → Kernel (Records h T.D × X j) V)
    [∀ i, IsMarkovKernel (K₁ i)] (f : S.Ω × S.Y b → (Records h T.D × X j) × V)
    (hf : Measurable f)
    (hl : ∀ i, ∀ᵐ x ∂component (lawOver (g.comp (algebraMap F s.L))) e i,
      MeasurePreserving f (κ x) ((K₁ i (x.1, x.2.2 j)).map (Prod.mk (x.1, x.2.2 j)))) :
    JointPlan.Channel (w.source P s z g e S b κ ha hh hd hk) where
  Z := Records h T.D × X j
  V := V
  μ := fun (i : Records h T.D) => (Measure.dirac i).prod (μ i j)
  prob := fun (i : Records h T.D) => by infer_instance
  K := K₁
  markov := fun (i : Records h T.D) => by infer_instance
  L := ceiling e
  nonneg := (e 0 j).positive.le.trans (by
    rw [← Event.tagged_loss (e 0 j) (0 : Records h T.D)]
    exact tagged_le e 0 j)
  cost := fun (i : Records h T.D) => ((e i j).tagged i).loss
  price := fun (i : Records h T.D) => tagged_le e i j
  sheets := fun (i : Records h T.D) => ((e i j).tagged i).sheets
  π x := (x.1, x.2.2 j)
  marginal := fun (i : Records h T.D) => component_receiver _ e i j
  f := f
  measurable := hf
  localLaw := hl

/-- At infinity the same draw gives the original marked law
conditioned only on the ground data. The extra working event
is handled once by the joint marginal estimate. -/
def Box.arch (K₀ : Records h T.D → Kernel (Records h T.D × (M →+* ℂ)) V)
    [∀ i, IsMarkovKernel (K₀ i)]
    (f : S.Ω × S.Y b → (Records h T.D × (M →+* ℂ)) × V) (hf : Measurable f)
    (hl : ∀ i, ∀ᵐ x ∂component (lawOver (g.comp (algebraMap F s.L))) e i,
      MeasurePreserving f (κ x) ((K₀ i (x.1, x.2.1)).map (Prod.mk (x.1, x.2.1)))) :
    JointPlan.Channel (w.source P s z g e S b κ ha hh hd hk) := by
  have hp : IsProbabilityMeasure (sky M none) := instIsProbabilityMeasureRingHomCompletedAtSky _
  let v := extending (g.comp (algebraMap F s.L)) (algebraMap F ℂ)
  exact {
    Z := Records h T.D × (M →+* ℂ)
    V := V
    μ := fun (i : Records h T.D) => (Measure.dirac i).prod (sky M none)
    prob := fun (i : Records h T.D) => by infer_instance
    K := K₀
    markov := fun (i : Records h T.D) => by infer_instance
    L := Module.finrank ℚ F
    nonneg := Nat.cast_nonneg _
    cost := fun (i : Records h T.D) => (v.tagged i).loss
    price := fun (i : Records h T.D) => by
      rw [Event.tagged_loss, extending_loss]
    sheets := fun (i : Records h T.D) => (v.tagged i).sheets
    π x := (x.1, x.2.1)
    marginal := fun (i : Records h T.D) =>
      component_arch (g.comp (algebraMap F s.L)) (algebraMap F ℂ) e i
    f := f
    measurable := hf
    localLaw := hl }

end
end SectionConjecture.LogBound.PeriodBoxes
