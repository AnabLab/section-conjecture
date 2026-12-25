import SectionConjecture.LogBound.MarkedWindows.RelativeCalculation
import SectionConjecture.LogBound.ScalarGates.RelativeBounds

/-!
# Bounded gates for the relative products

Theorem 19.1 (`thm:pair5`), part (2), Lemma 21.5 (`lem:fixD`) and Section 23, for the actual
relative products of manuscript/pojunction.tex (`prop:scajunction`). The gates `rP`, `rQ`, `aP`,
`aQ` that `Row.Calculation.ofActual` takes, and the gates `P`, `Q` of
`Position.Relative.ofActual`, are installed as the additive gates `Cloud.commonGate` and
`Cloud.arcGate` are (`OrderedBounds.install`), from the bounds of `ScalarGates/RelativeBounds.lean`
at the receiving place: a relative step costs `5 D` times the size of its two centre values, and
both relative products and their inverses satisfy the sum of these costs
(`OrderedBounds.relProducts`). This sum is `5/3` of the cost of the additive products
(`OrderedBounds.relTotal_eq`), so the scaled bound `Fits W run.cost` that a `Position` and a
`Row` carry for the additive gates also installs the relative ones.

* `Cloud.relCost`, `Cloud.relBounded`, `Cloud.relFits`: the cost of the relative products at
  each index, the bound in both directions, and its scaled control.
* `Cloud.relCommonGate`, `Cloud.relArcGate`: bounded gates whose matrices are the relative
  products with the identity on the two final mode factors, at every index
  (`Cloud.relCommonGate_mat`, `Cloud.relArcGate_mat`).
* `Position.Relative.ofSteps`: `Position.Relative.ofActual` with these gates.
* `Row.Calculation.ofSteps`: `Row.Calculation.ofActual` with these gates, on the register with
  the retained frequency (`rP`, `rQ`, for `PhysicalWindows.family`) and on the active register
  (`aP`, `aQ`).
-/

namespace SectionConjecture.LogBound.OrderedBounds

noncomputable section
open TorusCovariance
open OAI.NumberTheory.Transcendence PadicSchanuel LocalWeights
open UltrametricAbsoluteValue
open Polylogarithm

variable [UltrametricAbsoluteValue ℂ] {N : ℕ} {s : Shape} {o : Vertex s N}

/-- **The relative cost of a path is `5/3` of its additive cost**: each step costs `5 D`
instead of `3 D` times the same size. -/
theorem relTotal_eq {x : Vertex s N} (q : Ordered ν o x) : 3 * relTotal q = 5 * total q := by
  induction q with
  | start => simp only [relTotal, total, mul_zero]
  | add q i c D A B hx hz ih =>
    rw [relTotal, total, mul_add, mul_add, ih, relCost, cost]
    push_cast
    ring

end
end SectionConjecture.LogBound.OrderedBounds

namespace SectionConjecture.LogBound.EndpointFlags

noncomputable section
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel.Presentation
open PadicSchanuel LocalWeights LocalWeights.UltrametricAbsoluteValue
open MarkedWires Matrix TorusCovariance
open scoped Classical Kronecker
attribute [local instance] TorusCovariance.Run.fin TorusCovariance.Run.dec

variable {h d : ℕ} {K : Region} {Z : Systems} {S : Polylogarithm.Shape}
  {I : Type} [Fintype I] [DecidableEq I] {d₀ : ℕ} [HasFullValueGroup]
  {b : RegisterMatch.Layout Z S I d₀} {i : S.Q} {C : b.shape.Code}
  {ι : Type} {W : ValuedEnvironment ι}

namespace Cloud

variable (a : Cloud b K C i ι)

/-- The log cost of the relative products per cloud index. It involves neither of the two
marking choices. -/
def relCost (k : ι) : ℝ := OrderedBounds.relTotal (a.data k).steps

/-- Control both relative products at each index, in both directions, without discarding any
modes. -/
theorem relBounded (k : ι) :
    OrderedBounds.Bound (a.data k).relRun.common (a.relCost k) ∧
      OrderedBounds.Bound (a.data k).relRun.arc (a.relCost k) :=
  OrderedBounds.relProducts _ (IntegralFrames.tame _ (a.data k).final.odd) (a.data k).steps

variable {a}

/-- **The scaled bound of the additive products controls the relative products**, whose cost
is `5/3` of the additive cost at every index. -/
theorem relFits (hc : OrderedBounds.Fits W a.cost) : OrderedBounds.Fits W a.relCost := by
  obtain ⟨c, hc⟩ := hc
  refine ⟨5 / 3 * c, hc.mono fun k hk => ?_⟩
  change W.t k * OrderedBounds.total (a.data k).steps ≤ c at hk
  change W.t k * OrderedBounds.relTotal (a.data k).steps ≤ 5 / 3 * c
  have e : W.t k * OrderedBounds.relTotal (a.data k).steps =
      5 / 3 * (W.t k * OrderedBounds.total (a.data k).steps) := by
    linear_combination (W.t k / 3) * OrderedBounds.relTotal_eq (a.data k).steps
  rw [e]
  exact mul_le_mul_of_nonneg_left hk (by norm_num)

variable (hc : OrderedBounds.Fits W a.cost)

/-- Install the relative product on the common side, with the identity on the two final mode
factors. -/
def relCommonGate : ValuedAction.Gate W (a.labels.prod a.sweep.modes) :=
  OrderedBounds.install (R := a.labels) a.sweep.modes
    (fun k => (a.data k).relRun.common) (fun k => (a.relBounded k).1) (relFits hc)

/-- The relative product on the arc, on the same register. -/
def relArcGate : ValuedAction.Gate W (a.labels.prod a.sweep.modes) :=
  OrderedBounds.install (R := a.labels) a.sweep.modes
    (fun k => (a.data k).relRun.arc) (fun k => (a.relBounded k).2) (relFits hc)

/-- The matrix of `relCommonGate` at every index. -/
theorem relCommonGate_mat (k : ι) : (relCommonGate hc).mat k =
    (a.data k).relRun.common.val ⊗ₖ (1 : Matrix (a.sweep.modes k) (a.sweep.modes k) ℂ) :=
  rfl

/-- The matrix of `relArcGate` at every index. -/
theorem relArcGate_mat (k : ι) : (relArcGate hc).mat k =
    (a.data k).relRun.arc.val ⊗ₖ (1 : Matrix (a.sweep.modes k) (a.sweep.modes k) ℂ) :=
  rfl

end Cloud

namespace Position

variable {X : Type} [PseudoMetricSpace X] (a : Position b K C i h d W X)
    (T₁ : ∀ k, GL (Fin (a.run.first k) × (a.run.data k).run.labels) ℂ)
    (T₂ : ∀ k, GL (Fin (a.run.second k) × Fin (a.run.first k) × (a.run.data k).run.labels) ℂ)

/-- **The actual relative calculation with the installed relative products.** The gates `P`
and `Q` of `Relative.ofActual` are `Cloud.relArcGate` and `Cloud.relCommonGate` for the cost of
the position; the terminal gate is the actual terminal gate of the evaluated steps `T₁`, `T₂`. -/
def Relative.ofSteps
    (ha : ∀ᶠ k in W.U, (a.run.data k).final.Aligned)
    (hT₁ : ∀ᶠ k in W.U, ((T₁ k : GL _ ℂ) : Matrix _ _ ℂ) *
        (ScalarGates.modeScale (a.run.first k) ((a.run.data k).final.start i : ℂ) ⊗ₖ
          (1 : Matrix (a.run.data k).run.labels (a.run.data k).run.labels ℂ)) =
      (Route.basic (a.run.data k).run.act ν C (a.run.first k) (a.run.data k).final.firstRoute :
        Matrix _ _ ℂ))
    (hT₂ : ∀ᶠ k in W.U, ((T₂ k : GL _ ℂ) : Matrix _ _ ℂ) =
      (Route.basic (extend (a.run.data k).run.act (a.run.first k)) ν (a.run.data k).final.second
        (a.run.second k) (a.run.data k).final.secondRoute :
        Matrix (Fin (a.run.second k) × Fin (a.run.first k) × (a.run.data k).run.labels)
          (Fin (a.run.second k) × Fin (a.run.first k) × (a.run.data k).run.labels) ℂ)) :
    a.Relative :=
  Relative.ofActual a T₁ T₂ (P := Cloud.relArcGate a.cost) (Q := Cloud.relCommonGate a.cost)
    (.of_forall (Cloud.relArcGate_mat a.cost)) (.of_forall (Cloud.relCommonGate_mat a.cost))
    ha hT₁ hT₂

end Position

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
    (T₁' : ∀ k, GL (Fin ((family a.run a.m).first k) ×
      ((family a.run a.m).data k).run.labels) ℂ)
    (T₂' : ∀ k, GL (Fin ((family a.run a.m).second k) × Fin ((family a.run a.m).first k) ×
      ((family a.run a.m).data k).run.labels) ℂ)
    (T₁ : ∀ k, GL (Fin (a.run.first k) × (a.run.data k).run.labels) ℂ)
    (T₂ : ∀ k, GL (Fin (a.run.second k) × Fin (a.run.first k) × (a.run.data k).run.labels) ℂ)
    (ha : ∀ᶠ k in (β.envₚ s p).U, (a.run.data k).final.Aligned)

/-- **The actual relative calculation of a marked row with the installed relative products.**
The gates of `Calculation.ofActual` are `Cloud.relArcGate` and `Cloud.relCommonGate`: `rP`, `rQ`
for the family with the retained frequency (by `PhysicalWindows.fits`, the cost of the row
controls it), and `aP`, `aQ` for the run on the active register. Only the evaluated steps
`T₁'`, `T₂'` and `T₁`, `T₂` remain as hypotheses. -/
def Calculation.ofSteps
    (hT₁' : ∀ᶠ k in (β.envₚ s p).U, ((T₁' k : GL _ ℂ) : Matrix _ _ ℂ) *
        (ScalarGates.modeScale ((family a.run a.m).first k)
          (((family a.run a.m).data k).final.start i : ℂ) ⊗ₖ
          (1 : Matrix ((family a.run a.m).data k).run.labels
            ((family a.run a.m).data k).run.labels ℂ)) =
      (Route.basic ((family a.run a.m).data k).run.act ν C ((family a.run a.m).first k)
        ((family a.run a.m).data k).final.firstRoute : Matrix _ _ ℂ))
    (hT₂' : ∀ᶠ k in (β.envₚ s p).U, ((T₂' k : GL _ ℂ) : Matrix _ _ ℂ) =
      (Route.basic (extend ((family a.run a.m).data k).run.act ((family a.run a.m).first k)) ν
        ((family a.run a.m).data k).final.second ((family a.run a.m).second k)
        ((family a.run a.m).data k).final.secondRoute :
        Matrix (Fin ((family a.run a.m).second k) × Fin ((family a.run a.m).first k) ×
            ((family a.run a.m).data k).run.labels)
          (Fin ((family a.run a.m).second k) × Fin ((family a.run a.m).first k) ×
            ((family a.run a.m).data k).run.labels) ℂ))
    (hT₁ : ∀ᶠ k in (β.envₚ s p).U, ((T₁ k : GL _ ℂ) : Matrix _ _ ℂ) *
        (ScalarGates.modeScale (a.run.first k) ((a.run.data k).final.start i : ℂ) ⊗ₖ
          (1 : Matrix (a.run.data k).run.labels (a.run.data k).run.labels ℂ)) =
      (Route.basic (a.run.data k).run.act ν C (a.run.first k) (a.run.data k).final.firstRoute :
        Matrix _ _ ℂ))
    (hT₂ : ∀ᶠ k in (β.envₚ s p).U, ((T₂ k : GL _ ℂ) : Matrix _ _ ℂ) =
      (Route.basic (extend (a.run.data k).run.act (a.run.first k)) ν (a.run.data k).final.second
        (a.run.second k) (a.run.data k).final.secondRoute :
        Matrix (Fin (a.run.second k) × Fin (a.run.first k) × (a.run.data k).run.labels)
          (Fin (a.run.second k) × Fin (a.run.first k) × (a.run.data k).run.labels) ℂ)) :
    a.Calculation :=
  Calculation.ofActual a T₁' T₂' T₁ T₂ ha
    (rP := Cloud.relArcGate (PhysicalWindows.fits a.m a.cost))
    (rQ := Cloud.relCommonGate (PhysicalWindows.fits a.m a.cost))
    (aP := Cloud.relArcGate a.cost) (aQ := Cloud.relCommonGate a.cost)
    (.of_forall (Cloud.relArcGate_mat (PhysicalWindows.fits a.m a.cost)))
    (.of_forall (Cloud.relCommonGate_mat (PhysicalWindows.fits a.m a.cost)))
    (.of_forall (Cloud.relArcGate_mat a.cost)) (.of_forall (Cloud.relCommonGate_mat a.cost))
    hT₁' hT₂' hT₁ hT₂

end Row

end
end SectionConjecture.LogBound.MarkedWindows
