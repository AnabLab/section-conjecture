import SectionConjecture.LogBound.MarkedLimits.Local
import SectionConjecture.LogBound.Realization.Registers

/-!
# The actual short translation levels

The dyadic length used for the slots is the same as in the
marked packet of Proposition 12.1.
-/

namespace SectionConjecture.LogBound.MarkedSelection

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


open RowAssembly.Lists

variable {a : Lists r E D B t d R} {place : Reverse.Place p}
  {ha : r.Affine} {hc : a.Costs place} {z : Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  (u : ((design ha hc z).plan.experiments sel).s.Schedule)

open RowAssembly.Lists Realization

/-- The width used by the short translation estimate is exactly
the exponent of the original short division, including its floor. -/
theorem label (i : ℕ) : r.level (MarkedLimits.index u i) =
    ⌊r.window.lambda₀ * Real.logb 2 ((Register.retained u r.round).k i)⌋₊ := by
  rw [MarkedLimits.index, genuine u]
  rfl

/-- On every sufficiently late register the whole requested
block is available in the short torsion basis at this same point.
The bound is simultaneous over the requests and over the slots. -/
theorem available {F : Bands} {L : Filter ℕ}
    (K : Wires F r.window.lambda₀ (2 * f.π.a) d (Register.schedule u r.round).scale)
    (h : K.Short (Register.retained u r.round).k L) :
    ∀ᶠ i in L, ∀ ν : Request (2 * f.π.a) d, ∀ j,
      let W := ((K.P ((Register.schedule u r.round).scale i)).layout
        (F.common.levels r.window.lambda₀) ν).display.width j
      W ≤ r.level (MarkedLimits.index u i) ∧
        2 ^ W ∣ (retained u i).pkt.point.T.N := by
  filter_upwards [h] with i hi ν j
  intro W
  have hw : W ≤ r.level (MarkedLimits.index u i) := (hi ν j).trans_eq (label u i).symm
  refine ⟨hw, ?_⟩
  rw [(retained u i).pkt.point.shortLevel]
  exact pow_dvd_pow _ hw

end
end SectionConjecture.LogBound.MarkedSelection
