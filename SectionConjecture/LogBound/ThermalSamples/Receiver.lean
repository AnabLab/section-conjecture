import SectionConjecture.LogBound.ThermalSamples.Bound
import SectionConjecture.LogBound.ThermalSamples.Template
import SectionConjecture.LogBound.MarkedDraws.Rows

/-!
# Thermal template at a specified receiver and level

Section 23.8, Proposition 12.1. Keep the actual local
price and the same embedding in all arithmetic observations.
-/

namespace SectionConjecture.LogBound.ThermalSamples

noncomputable section

open MarkedDraws SAV IntermediateField Filter Topology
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

open MeasureTheory ProbabilityTheory OAI.NumberTheory.Transcendence
open PeriodBounds PeriodBounds.ExactCosts VolumeComparison Arith ReceiverCost
open scoped EmbeddingLaw
attribute [local instance] Packet.ground Packet.tower

open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling
attribute [local instance] Packet.positive

attribute [local instance] probability

variable [NumberField f.π.F] [Algebra f.π.F ℂ]
  {U₀ : Set ((model f.π.A).pt (base f.π.F ℂ))}
  (w : Box f.π.A (2 * f.π.a) U₀)
  (P : Packet r E D B W t i w.q)
  (d : ℕ) (v : RowLaws.Parameters) (R : Roof qbar Set.univ)

attribute [local instance] Model.space Model.prob Model.aux Model.markov
open RowLaws
open scoped ENNReal

open FlagTests PriceRows PadicSchanuel.LocalWeights VolumeComparison.PriceSelection
open Construction
attribute [local instance] Observation.space JointPlan.Source.finite


local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable (L : Lease R (JointSampling.prime p) trivial)
    (ν : Request (2 * f.π.a) d) (a : v.Λ)

/-- The full receiver embedding and the price at one of the
charged levels, read from the very same cloud observation. -/
def receiver (n : ℕ)
    (z : (P.initial w d v R).Ω × (P.initial w d v R).Y n) :
    JointSampling.Receive p × Warm (JointSampling.prime p) (v.charge n a) :=
  (z.1.2.2.2 ν, decode _ (z.2.2 ν a))

/-- Receiver failure is tested without a private angle. -/
theorem receiver_measurable (n : ℕ) : Measurable (receiver w P d v R ν a n) := by
  change Measurable (fun z : v.Base p P.Label (Request (2 * f.π.a) d) ×
    v.Prices p (Request (2 * f.π.a) d) n => (z.1.2.2.2 ν, decode _ (z.2.2 ν a)))
  exact (by fun_prop : Measurable (fun z : v.Base p P.Label (Request (2 * f.π.a) d) ×
    v.Prices p (Request (2 * f.π.a) d) n => z.1.2.2.2 ν)).prodMk
      ((decode _).measurable.comp (by fun_prop))

/-- Failure at one receiver has vanishing mass even after
restriction to its event of specified sheets. The price can
depend on the level and the marked point, fixed at this stage. -/
theorem receiver_limit :
    Tendsto (fun n => ((P.initial w d v R).μ ⊗ₘ (P.initial w d v R).κ n).real
      (receiver w P d v R ν a n ⁻¹' bad L (fun b => v.charge b a) n)) atTop (𝓝 0) := by
  let q := fun n => P.receiver w d v R (fun _ _ => ∅) (fun _ _ => MeasurableSet.empty) n ν
  apply restricted L (fun b => v.charge b a) (fun b => v.charge_pos b a)
    ⟨v.weight a, .of_forall fun _ => le_rfl⟩
    (C := boxCost (2 * f.π.a) w.q * (q 0).L)
  intro n
  exact cost (q n).observe (p := PriceRows.price v n a)
    (fun i : P.Label => price_law v R n i a) (receiver_measurable w P d v R ν a n)
    (fun _ => rfl) (bad_measurable L _ n)

end
end SectionConjecture.LogBound.ThermalSamples
