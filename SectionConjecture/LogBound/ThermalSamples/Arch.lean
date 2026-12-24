import SectionConjecture.LogBound.ThermalSamples.Original
import SectionConjecture.LogBound.ThermalSamples.Bound
import SectionConjecture.LogBound.ThermalSamples.Template
import SectionConjecture.LogBound.MarkedDraws.Rows

/-!
# Complex template on the original marked experiment

Section 23.8, Proposition 12.1. Bound the failure probability
using the full marginal before conditioning on the box.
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

variable (L : Lease R none trivial)

/-- Projection of the complex part of a cloud draw. It uses
the chosen full embedding and forgets the private angle. -/
def arch (n : ℕ)
    (z : (P.initial w d v R).Ω × (P.initial w d v R).Y n) :
    JointSampling.Arch × Warm none (tick n) :=
  (z.1.2.2.1, decode _ z.2.1)

/-- Both coordinates are measurable on the original joint
space. -/
theorem arch_measurable (n : ℕ) : Measurable (arch w P d v R n) := by
  change Measurable (fun z : v.Base p P.Label (Request (2 * f.π.a) d) ×
    v.Prices p (Request (2 * f.π.a) d) n => (z.1.2.2.1, decode _ z.2.1))
  exact (by fun_prop : Measurable (fun z : v.Base p P.Label (Request (2 * f.π.a) d) ×
    v.Prices p (Request (2 * f.π.a) d) n => z.1.2.2.1)).prodMk ((decode _).measurable.comp
      (measurable_fst.comp measurable_snd))

/-- Failure at the complex place has vanishing mass *after*
both conditioning steps. The constants are fixed before the
cloud limit and the event ignores the replica exponent. -/
theorem arch_limit :
    Tendsto (fun n => ((P.initial w d v R).μ ⊗ₘ (P.initial w d v R).κ n).real
      (arch w P d v R n ⁻¹' bad L tick n)) atTop (𝓝 0) := by
  apply restricted L tick tick_pos ⟨1, .of_forall fun _ => (one_mul _).ge⟩
    (C := boxCost (2 * f.π.a) w.q * (Module.finrank ℚ f.π.F : ℝ))
  intro n
  let q := P.complex w d v R (fun _ _ => ∅) (fun _ _ => MeasurableSet.empty) n
  exact cost q.observe (p := prices v n)
    (fun i : P.Label => law v R n i) (arch_measurable w P d v R n)
    (fun _ => rfl) (bad_measurable L tick n)

end
end SectionConjecture.LogBound.ThermalSamples
