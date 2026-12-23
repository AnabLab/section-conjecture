import SectionConjecture.LogBound.JointPlan.Cloud

/-!
# Cloud draws from the initial distribution

Section 23.8. The common field and all retained auxiliary
data can be sampled jointly. Keep the working condition confined
to the initial draw.
-/

namespace SectionConjecture.LogBound.JointPlan

noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
open Sampling Construction
attribute [local instance] Model.space Model.prob Model.aux Model.markov

open Flags

/-- The labels, embeddings and working condition before
sampling the cloud parameters and private angles. At fixed
alternative the receiver embeddings may already be conditioned.
The complex period coordinates have a common law. -/
structure Source (B : Model) (b h : ℕ) where
  I : Type
  [finite : Fintype I]
  [inhabited : Nonempty I]
  Ω : Type
  [space : MeasurableSpace Ω]
  before : I → Measure Ω
  [prob : ∀ i, IsProbabilityMeasure (before i)]
  Z : Type
  [base : MeasurableSpace Z]
  law : Measure Z
  [complex : IsProbabilityMeasure law]
  embedding : Ω → Z
  marginal : ∀ i, MeasurePreserving embedding (before i) law
  q : ℕ
  D : ℕ
  large : 2 * (q + 1) ≤ D
  loc : Z → I → UnitAddTorus (Fin h)
  fibre : ∀ᵐ z ∂law, Fibre D (loc z)
  test : ∀ i, MeasurableSet {z | box q (loc z i)}
  work : Set Ω
  measurable : MeasurableSet work
  inside : ∀ i, ∀ᵐ x ∂before i, box q (loc (embedding x) i) → x ∈ work
  aux : Kernel Ω (B.Ω × B.Y b)
  [markov : IsMarkovKernel aux]
  after : aux ∘ₘ ProbabilityTheory.cond (average before) work = B.μ ⊗ₘ B.κ b

attribute [local instance] Source.finite Source.inhabited Source.space Source.prob
  Source.base Source.complex Source.markov

variable {B : Model} {b h : ℕ}

/-- Take the very same kernel at every alternative before and
after imposing the working condition. The kernel can read the
label from the input. -/
def Source.draw (w : Source B b h) : Draw B b h where
  I := w.I
  Ω := (w.Ω × (B.Ω × B.Y b)) × UnitAddTorus (Fin B.d)
  before i := extend (w.before i) w.aux (PhaseTests.law B.d)
  Z := w.Z
  law := w.law
  embedding := w.embedding ∘ (Prod.fst ∘ Prod.fst)
  marginal i := (w.marginal i).comp (extend_base _ _ _)
  q := w.q
  D := w.D
  large := w.large
  loc := w.loc
  fibre := w.fibre
  test := w.test
  work := (Prod.fst ∘ Prod.fst) ⁻¹' w.work
  measurable := w.measurable.preimage (measurable_fst.comp measurable_fst)
  inside i :=
    (extend_base (w.before i) w.aux (PhaseTests.law B.d)).quasiMeasurePreserving.tendsto_ae
      |>.eventually (w.inside i)
  take := Prod.map Prod.snd id
  after := by
    have ha := extend_work w.before w.aux (PhaseTests.law B.d) w.measurable
    rw [w.after] at ha
    exact ha

end
end SectionConjecture.LogBound.JointPlan
