import SectionConjecture.LogBound.CostedLists.Cloud
import SectionConjecture.LogBound.RowAssembly.Series

/-!
# Coefficient estimates on the original lists

§23.8 and the order of choices in Theorem 19.1.
-/

namespace SectionConjecture.LogBound.CostedLists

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

open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling
attribute [local instance] Packet.positive

attribute [local instance] probability

variable [NumberField f.π.F] [Algebra f.π.F ℂ]

variable {d : ℕ} {R : Roof qbar Set.univ}

open RowAssembly RowLaws VolumeComparison.PriceSelection
open PadicSchanuel.LocalWeights Construction

variable (a : Lists r E D B t d R) (place : Reverse.Place p)

/-- §23.8. At each fixed list depth the degree and constants
are independent of the scale. The unaveraged tests and their
estimates can be supplied before specifying a loss exponent. -/
def Bounds : Prop :=
  let _ := place.valuation
  ∀ m : ℕ, ∃ e : Envelope, (a.F m).C = e.cost ∧ (Module.finrank ℚ f.π.F : ℝ) ≤ e.F ∧
    ∀ᶠ i in atTop, ∀ hi : a.allowed i m, Checks (a.level i m hi).cloud place.phases e

/-- Pass from coefficient and geometric estimates on the
actual rows to arbitrarily small exponent losses on every
sufficiently late eligible level. -/
theorem costs (hb : Bounds a place) : a.Costs place := by
  let _ := place.valuation
  intro m δ hδ
  obtain ⟨env, hC, hF, hc⟩ := hb m
  have hk : Tendsto (fun i => (r.round.k i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp r.round.increasing.tendsto_atTop
  filter_upwards [hc, env.ready r.window.toBand hk hδ] with i hi hr
  intro hx h
  rw [hC]
  exact caps _ _ _ h hF hr (hi hx)

end
end SectionConjecture.LogBound.CostedLists
