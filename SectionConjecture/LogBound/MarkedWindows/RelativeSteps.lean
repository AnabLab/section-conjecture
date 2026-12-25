import SectionConjecture.LogBound.ArcGates.CompositeTame
import SectionConjecture.LogBound.MarkedWindows.RelativeGates

/-!
# The evaluated steps and the final corrections of the relative calculation

Theorem 19.1 (`thm:pair5`), part (2), Lemma 21.5 and Section 23: the two successive Taylor
transports `D` of the final correction (manuscript/trwindow.tex 340–358), along the two motions
`2 → 1 + θ − t → 1` of the moving coordinate (manuscript/pocode.tex 1–25 and 222–227).
`Row.Calculation.ofSteps` asks for evaluated steps `T₁`, `T₂` along the two routes of the final
correction at every cloud index. These hypotheses determine the steps (`Cloud.eq_firstStep`,
`Cloud.eq_secondStep`), so the actual relative calculation of a marked row needs only that its
final corrections are aligned.

* `TerminalFrames.Correction.ofEndpoint`: the final correction from the endpoint that ends the
  `J` steps, along `ArcGates.middleRoute` and `ArcGates.finalRoute`. It is aligned
  (`Correction.aligned_ofEndpoint`).
* `Cloud.firstStep`, `Cloud.secondStep`: the evaluated steps of a cloud. They satisfy the
  hypotheses `hT₁`, `hT₂` of `Position.Relative.ofSteps` and `Row.Calculation.ofSteps` at every
  index (`Cloud.firstStep_spec`, `Cloud.secondStep_spec`).
* `Row.Calculation.ofAligned`: the actual relative calculation of a marked row, from the
  alignment of its final corrections alone.
-/

namespace SectionConjecture.LogBound.TerminalFrames

noncomputable section
open OAI.NumberTheory.Transcendence PadicSchanuel
open Polylogarithm FourierFrames Matrix
open TorusActions TorusCovariance
open LocalWeights LocalWeights.UltrametricAbsoluteValue
open scoped Classical
variable [HasFullValueGroup] {S : Shape} {k : ℕ} {c : S.Code} {i : S.Q}

namespace Correction

/-- **The final correction at a receiver, from the end of the `J` steps** (Lemma 21.5;
manuscript/pocode.tex 1–25 and 222–227: the two motions `2 → 1 + θ − t → 1` of the moving
coordinate, which starts at `w₀ = 2`, manuscript/trwindow.tex 314–322). The first route goes
from the endpoint `a` that ends the `J` steps (value `2` at `i`) to the middle endpoint with
moving root `u`, the second from there to the endpoint with moving root `1`
(`ArcGates.middleRoute`, `ArcGates.finalRoute`). At a tame place the small arguments at both
ends are the last two components of `ArcGates.ArcStepAligned.of_bill`. -/
def ofEndpoint {x : S.Q → ℂˣ} (a : Endpoint (2 ^ k) x) (u : ℂˣ) (hu : u ^ 2 ^ k = 1)
    (second : S.Code) (odd : ν (2 : ℂ) = 1) (left : Small ν c i x)
    (right : Small ν c i (Function.update x i 1))
    (last : Small ν second i (Function.update x i 1)) (two : (x i).val = 2) :
    Correction c i k :=
  ofRoutes second (ArcGates.middleRoute a i u hu) (ArcGates.finalRoute a i u hu)
    (ArcGates.middleRoute_right_eq a i u hu) odd left right last two
    (ArcGates.update_self_one (x := x) (i := i))

/-- **The final correction from the end of the `J` steps is aligned** (Lemma 21.5;
manuscript/pocode.tex 1–25): the hypothesis `ha` of `Row.Calculation.ofAligned`. -/
theorem aligned_ofEndpoint {x : S.Q → ℂˣ} (a : Endpoint (2 ^ k) x) (u : ℂˣ)
    (hu : u ^ 2 ^ k = 1) (second : S.Code) (odd : ν (2 : ℂ) = 1) (left : Small ν c i x)
    (right : Small ν c i (Function.update x i 1))
    (last : Small ν second i (Function.update x i 1)) (two : (x i).val = 2) :
    (ofEndpoint a u hu second odd left right last two).Aligned :=
  aligned_ofRoutes _ _ _ _ _ _ _ _ _ _

/-- The reference of the final correction starts at the end `a` of the `J` steps
(manuscript/trwindow.tex 314–322), where the steps of a shared run end. -/
theorem ofEndpoint_reference_left {x : S.Q → ℂˣ} (a : Endpoint (2 ^ k) x) (u : ℂˣ)
    (hu : u ^ 2 ^ k = 1) (second : S.Code) (odd : ν (2 : ℂ) = 1) (left : Small ν c i x)
    (right : Small ν c i (Function.update x i 1))
    (last : Small ν second i (Function.update x i 1)) (two : (x i).val = 2) :
    (ofEndpoint a u hu second odd left right last two).reference.left = a :=
  rfl

end Correction

end
end SectionConjecture.LogBound.TerminalFrames

namespace SectionConjecture.LogBound.EndpointFlags

noncomputable section
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel.Presentation
open PadicSchanuel LocalWeights LocalWeights.UltrametricAbsoluteValue
open MarkedWires Matrix TorusCovariance
open scoped Classical Kronecker
attribute [local instance] TorusCovariance.Run.fin TorusCovariance.Run.dec

variable {h d : ℕ} {K : Region} {Z : Systems} {S : Polylogarithm.Shape}
  {I : Type} [Fintype I] [DecidableEq I] {d₀ : ℕ} [HasFullValueGroup]
  {b : RegisterMatch.Layout Z S I d₀} {i : S.Q} {C : b.shape.Code} {ι : Type}

namespace Cloud

variable (a : Cloud b K C i ι)

/-- **The first evaluated step** at `k` (Lemma 21.5; the first Taylor transport of `D`,
manuscript/trwindow.tex 340–358, on the first motion `2 → 1 + θ − t`, manuscript/pocode.tex
1–25): `Route.basic` along the first route of the final correction, with the rescaling
`diag((x_i)^j) ⊗ 1` at its start removed, as in `ArcGates.exists_actual_arcPairUnit`. -/
def firstStep (k : ι) : GL (Fin (a.first k) × (a.data k).run.labels) ℂ :=
  Route.basic (a.data k).run.act ν C (a.first k) (a.data k).final.firstRoute *
    (ArcGates.modeScaleUnit (a.first k) ((a.data k).final.start i))⁻¹

/-- The first step satisfies the hypothesis `hT₁` of `Position.Relative.ofSteps` and of
`Row.Calculation.ofSteps` at every index (manuscript/trwindow.tex 340–358). -/
theorem firstStep_spec (k : ι) :
    ((a.firstStep k : GL _ ℂ) : Matrix _ _ ℂ) *
        (ScalarGates.modeScale (a.first k) ((a.data k).final.start i : ℂ) ⊗ₖ
          (1 : Matrix (a.data k).run.labels (a.data k).run.labels ℂ)) =
      (Route.basic (a.data k).run.act ν C (a.first k) (a.data k).final.firstRoute :
        Matrix _ _ ℂ) := by
  rw [firstStep, Units.val_mul, mul_assoc]
  change _ * ((ArcGates.modeScaleUnit (a.first k) ((a.data k).final.start i))⁻¹.val *
    (ArcGates.modeScaleUnit (a.first k) ((a.data k).final.start i)).val) = _
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]

/-- **The second evaluated step** at `k` (Lemma 21.5; the second Taylor transport of `D`,
manuscript/trwindow.tex 340–358, on the second motion `1 + θ − t → 1`, manuscript/pocode.tex
1–25): `Route.basic` along the second route of the final correction, on the labels extended by
the modes of the first step. -/
def secondStep (k : ι) :
    GL (Fin (a.second k) × Fin (a.first k) × (a.data k).run.labels) ℂ :=
  Route.basic (extend (a.data k).run.act (a.first k)) ν (a.data k).final.second (a.second k)
    (a.data k).final.secondRoute

/-- The second step satisfies the hypothesis `hT₂` of `Position.Relative.ofSteps` and of
`Row.Calculation.ofSteps` at every index (manuscript/trwindow.tex 340–358). -/
theorem secondStep_spec (k : ι) :
    ((a.secondStep k : GL _ ℂ) : Matrix _ _ ℂ) =
      (Route.basic (extend (a.data k).run.act (a.first k)) ν (a.data k).final.second
        (a.second k) (a.data k).final.secondRoute :
        Matrix (Fin (a.second k) × Fin (a.first k) × (a.data k).run.labels)
          (Fin (a.second k) × Fin (a.first k) × (a.data k).run.labels) ℂ) :=
  rfl

/-- **The hypothesis `hT₁` determines the first step** (manuscript/trwindow.tex 340–358): any
`T₁` satisfying it at `k` is `firstStep`. -/
theorem eq_firstStep {k : ι} (T₁ : GL (Fin (a.first k) × (a.data k).run.labels) ℂ)
    (hT₁ : ((T₁ : GL _ ℂ) : Matrix _ _ ℂ) *
        (ScalarGates.modeScale (a.first k) ((a.data k).final.start i : ℂ) ⊗ₖ
          (1 : Matrix (a.data k).run.labels (a.data k).run.labels ℂ)) =
      (Route.basic (a.data k).run.act ν C (a.first k) (a.data k).final.firstRoute :
        Matrix _ _ ℂ)) :
    T₁ = a.firstStep k := by
  have h : T₁ * ArcGates.modeScaleUnit (a.first k) ((a.data k).final.start i) =
      a.firstStep k * ArcGates.modeScaleUnit (a.first k) ((a.data k).final.start i) :=
    Units.ext (hT₁.trans (a.firstStep_spec k).symm)
  exact mul_right_cancel h

/-- **The hypothesis `hT₂` determines the second step** (manuscript/trwindow.tex 340–358): any
`T₂` satisfying it at `k` is `secondStep`. -/
theorem eq_secondStep {k : ι}
    (T₂ : GL (Fin (a.second k) × Fin (a.first k) × (a.data k).run.labels) ℂ)
    (hT₂ : ((T₂ : GL _ ℂ) : Matrix _ _ ℂ) =
      (Route.basic (extend (a.data k).run.act (a.first k)) ν (a.data k).final.second
        (a.second k) (a.data k).final.secondRoute :
        Matrix (Fin (a.second k) × Fin (a.first k) × (a.data k).run.labels)
          (Fin (a.second k) × Fin (a.first k) × (a.data k).run.labels) ℂ)) :
    T₂ = a.secondStep k :=
  Units.ext hT₂

end Cloud

end
end SectionConjecture.LogBound.EndpointFlags

namespace SectionConjecture.LogBound.MarkedWindows

noncomputable section
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel.Presentation
open PadicSchanuel LocalWeights LocalWeights.UltrametricAbsoluteValue
open MarkedWires Matrix TorusCovariance EndpointFlags PhysicalWindows
open scoped Classical Kronecker
attribute [local instance] TorusCovariance.Run.fin TorusCovariance.Run.dec

variable {h d : ℕ} {K : Region} {Z : Systems} {S : Polylogarithm.Shape}
  {I : Type} [Fintype I] [DecidableEq I] {d₀ : ℕ} [HasFullValueGroup]
  {b : RegisterMatch.Layout Z S I d₀} {i : S.Q} {C : b.shape.Code}
  [OperatorBounds] {ι : Type} {β : ChargeScale ι} {s : ι → Side}
  {p : ∀ j, NonarchimedeanPrice ℂ (β.t j)} {X : Type} [PseudoMetricSpace X] {P : ℕ} [NeZero P]

namespace Row

attribute [local instance] ne

variable (a : Row b K C i h d P (β.envₚ s p) X)

/-- **The actual relative calculation of a marked row, from aligned final corrections**
(Theorem 19.1, part (2), Lemma 21.5 and Section 23; manuscript/trwindow.tex 340–358).
`Calculation.ofSteps` with the evaluated steps `Cloud.firstStep`, `Cloud.secondStep` of the
family with the retained frequency and of the run: once the final corrections of the row are
aligned (for instance by `TerminalFrames.Correction.aligned_ofEndpoint`), nothing else is
needed. -/
def Calculation.ofAligned (ha : ∀ᶠ k in (β.envₚ s p).U, (a.run.data k).final.Aligned) :
    a.Calculation :=
  Calculation.ofSteps a (family a.run a.m).firstStep (family a.run a.m).secondStep
    a.run.firstStep a.run.secondStep ha (.of_forall (family a.run a.m).firstStep_spec)
    (.of_forall (family a.run a.m).secondStep_spec) (.of_forall a.run.firstStep_spec)
    (.of_forall a.run.secondStep_spec)

end Row

end
end SectionConjecture.LogBound.MarkedWindows
