import SectionConjecture.LogBound.PeriodBoxes.Embedding
import SectionConjecture.LogBound.JointPlan.Projections

/-!
# Initial draws from all the receivers at the same marked point

Proposition 12.1 and §23.8. The compound law is the product of
the actual conditional receivers at a fixed alternative, with a
single complex embedding over the fixed ground coefficients.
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

/-- Data at infinity before conditioning on the box. -/
def lawOver (ι : F →+* M) : Measure (M →+* ℂ) :=
  ProbabilityTheory.cond (sky M none) (extending ι (algebraMap F ℂ)).set

/-- There are extensions of the prescribed embedding. -/
theorem lawOver_prob (ι : F →+* M) : IsProbabilityMeasure (lawOver ι) := by
  have hp : IsProbabilityMeasure (sky M none) := instIsProbabilityMeasureRingHomCompletedAtSky _
  exact (extending ι (algebraMap F ℂ)).prob

attribute [local instance] lawOver_prob

omit [IsScalarTower F E s.L] [NeZero T.D] [MeasurableSingletonClass (Records h T.D)] in
/-- Forget all but the complex embedding on the marked field. -/
theorem marginal (i : Records h T.D) :
    MeasurePreserving (fun x => x.2.1.comp g)
      (component (lawOver (g.comp (algebraMap F s.L))) e i)
      (lawOver (algebraMap F s.L)) :=
  (extending_restrict (algebraMap F s.L) (algebraMap F ℂ) g).comp
    (component_base _ _ i)

/-- Working condition in the full space of all the receivers. -/
def working (W : Set ((model A).pt (base F ℂ))) (X : J → Type) :
    Set (Records h T.D × (M →+* ℂ) × ∀ j, X j) :=
  {v | accepted (W := W) P s z v.1 (v.2.1.comp g)}

omit [NumberField F] [CharZero M] [Algebra.IsAlgebraic ℚ M] [Fintype J] in
/-- This test is on just the finite sample field, even when
the ambient coefficient field is infinite. -/
theorem measurable_working : MeasurableSet (working P s z g W X) := by
  let U : Set (Records h T.D × (s.L →+* ℂ)) :=
    {v | accepted (W := W) P s z v.1 v.2}
  exact U.toFinite.measurableSet.preimage
    (measurable_fst.prodMk ((EmbeddingLaw.meas_pull g).comp (measurable_fst.comp measurable_snd)))

/-- Original law conditioned on the single complex working event,
before adding the cloud-dependent parameters. -/
def selected (W : Set ((model A).pt (base F ℂ))) :=
  ProbabilityTheory.cond (average (component (lawOver (g.comp (algebraMap F s.L))) e))
    (working P s z g W X)

variable [IsAlgClosed K] {a : ℕ}
  (ha : topologicalKrullDim A.sch.left = (a : WithBot ℕ∞))
  (hh : h = 2 * a) (hd : 2 * (w.q + 1) ≤ T.D)

include ha hh in
/-- The actual event follows from the single-label box test. -/
theorem Box.inside (i : Records h T.D) :
    ∀ᵐ x ∂component (lawOver (g.comp (algebraMap F s.L))) e i,
      box w.q (w.loc P s z (x.2.1.comp g) i) → x ∈ working P s z g W X := by
  have ht := (PeriodBoxes.marginal s g e i).quasiMeasurePreserving.tendsto_ae.eventually
    (w.ready P s z ha hh)
  filter_upwards [ht, component_label _ e i] with x hx he hbox
  change accepted (W := W) P s z x.1 (x.2.1.comp g)
  rw [he]
  exact hx.2 i hbox

include ha hh hd in
/-- For every sufficiently deep division there is positive mass
on the actual working event. This uses the translated-grid count
and the integrated mass lemma before the model is chosen. -/
theorem Box.selected_prob : IsProbabilityMeasure (selected P s z g e W) := by
  let β := component (lawOver (g.comp (algebraMap F s.L))) e
  have hi : ∀ i, IsProbabilityMeasure (β i) := fun i => component_prob _ _ i
  have hβ : IsProbabilityMeasure (average β) := average_prob _
  have hw : (average β (working P s z g W X))⁻¹ ≤ ENNReal.ofReal (boxCost h w.q) := by
    refine work_mass β (PeriodBoxes.marginal s g e) (measurable_working P s z g)
      (G := fun i => {σ | box w.q (w.loc P s z σ i)})
      (fun i => Set.Finite.measurableSet (Set.toFinite _))
      (w.inside P s z g e ha hh) (by unfold boxCost; positivity) ?_
    exact (w.ready P s z ha hh).mono fun _ hz =>
      box_count (hz.1.grid (NeZero.pos _)) hd
  apply cond_isProbabilityMeasure
  intro hn
  rw [hn, ENNReal.inv_zero] at hw
  exact ENNReal.ofReal_ne_top (top_unique hw)

variable (S : Model) (b : ℕ)
  (κ : Kernel (Records h T.D × (M →+* ℂ) × ∀ j, X j) (S.Ω × S.Y b)) [IsMarkovKernel κ]

/-- Build the very source needed in Section 23.8 from those
original regular conditional laws. -/
def Box.source (ha : topologicalKrullDim A.sch.left = (a : WithBot ℕ∞))
    (hh : h = 2 * a) (hd : 2 * (w.q + 1) ≤ T.D)
    (hk : κ ∘ₘ ProbabilityTheory.cond
      (average (component (lawOver (g.comp (algebraMap F s.L))) e))
      (working P s z g W X) = S.μ ⊗ₘ S.κ b) :
    JointPlan.Source S b h where
  I := Records h T.D
  Ω := Records h T.D × (M →+* ℂ) × ∀ j, X j
  before := component (lawOver (g.comp (algebraMap F s.L))) e
  prob i := component_prob _ _ i
  Z := s.L →+* ℂ
  law := lawOver (algebraMap F s.L)
  embedding x := x.2.1.comp g
  marginal i := PeriodBoxes.marginal s g e i
  q := w.q
  D := T.D
  large := hd
  loc := w.loc P s z
  fibre := (w.ready P s z ha hh).mono fun _ hv => hv.1
  test _ := Set.Finite.measurableSet (Set.toFinite _)
  work := working P s z g W X
  measurable := measurable_working P s z g
  inside := w.inside P s z g e ha hh
  aux := κ
  after := hk

end
end SectionConjecture.LogBound.PeriodBoxes
