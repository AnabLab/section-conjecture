import SectionConjecture.LogBound.RowAssembly.Levels

/-!
# Using only levels that have actual marked packets

Proposition 12.1, §23.8 and Theorem 19.1. The data
for admissible levels use the original scale, even when
their eventual thresholds are not uniform in the depth.
-/

namespace SectionConjecture.LogBound.RowAssembly

noncomputable section

open SAV IntermediateField Filter Topology
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV Marking AffinePackets Fibres SmallDivision
open Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])}
  {t i : ℕ}

open MeasureTheory OAI.NumberTheory.Transcendence
open PeriodBounds PeriodBounds.ExactCosts VolumeComparison Arith ReceiverCost
open scoped EmbeddingLaw
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling Construction
attribute [local instance] Packet.positive

attribute [local instance] probability

variable [NumberField f.π.F] [Algebra f.π.F ℂ]

variable {d : ℕ} {R : Roof qbar Set.univ}

open RowLaws PadicSchanuel.LocalWeights VolumeComparison.PriceSelection

namespace Lists

variable (a : Lists r E D B t d R)

/-- Complete the double sequence away from the eligible
indices with any actual level at this list depth. -/
def index (i m : ℕ) : ℕ :=
  open Classical in
  if a.allowed i m then i else (a.late m).exists.choose

/-- The completion uses only levels already supplied. -/
theorem allowed_index (i m : ℕ) : a.allowed (a.index i m) m := by
  unfold index
  split
  · assumption
  · exact (a.late m).exists.choose_spec

/-- At a selected scale there is no reindexing. -/
theorem original {i m : ℕ} (h : a.allowed i m) : a.index i m = i := by
  simp [index, h]

/-- There is no new choice of experiment at the repeated
terms of the completion. -/
def atIndex (i m : ℕ) : Level r E B t d R (a.F m) (a.index i m) :=
  a.level _ m (a.allowed_index i m)

variable (place : Reverse.Place p)

/-- The estimates required of the original lists concern
only their named tests. The small exponent loss can be fixed
after the experiments and the catalogues. -/
def Costs : Prop :=
  let _ := place.valuation
  ∀ (m : ℕ) (δ : ℝ), 0 < δ → ∀ᶠ i in atTop, ∀ (hi : a.allowed i m)
    (h : Adequate r E t i δ), (a.level i m hi).cloud.Caps place.phases h (a.F m).C

variable {a place} (ha : r.Affine) (hc : a.Costs place)

include ha hc in
/-- The Kummer losses are eventually adequate for this
field, independently of the given lists. -/
theorem rates (m : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ i in atTop, a.allowed i m ∧
      (a.atIndex i m).stage.Rates r.window.toBand (r.round.k i) δ (a.F m).C := by
  let _ := place.valuation
  filter_upwards [a.late m, adequate E t ha hδ, hc m δ hδ] with i hi had hcost
  refine ⟨hi, ?_⟩
  have h₀ := (a.level i m hi).cloud.rates place.phases had hδ (hcost hi had)
  have h₁ : (a.atIndex i m).stage = (a.level i m hi).stage := by
    unfold atIndex
    have hz : (⟨a.index i m, a.allowed_index i m⟩ : {k // a.allowed k m}) =
        ⟨i, hi⟩ := Subtype.ext (a.original hi)
    exact congrArg (fun z : {k // a.allowed k m} => (a.level z.val m z.property).stage) hz
  rw [h₁]
  exact h₀

/-- The width and number of price tests are fixed at each
list depth, independently of the chosen scale. -/
def series (ha : r.Affine) (hc : a.Costs place) :
    Series r.window.toBand r.round (2 * f.π.a) where
  count m := (a.F m).count
  q m := (a.F m).w.q
  C m := (a.F m).C
  positive m := (a.F m).nonneg
  stage i m := (a.atIndex i m).stage
  allowed := a.allowed
  rates := rates ha hc

/-- The specific closed samples, together with the finite
catalogues on them, produce the required design. -/
def design (ha : r.Affine) (hc : a.Costs place) (z : Regime) :
    Design p r.window.toBand r.round (2 * f.π.a) where
  place := place
  regime := z
  series := series ha hc
  book i m := (a.atIndex i m).book

end Lists

end
end SectionConjecture.LogBound.RowAssembly
