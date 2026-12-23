import SectionConjecture.LogBound.MarkedSelection.Retained
import SectionConjecture.LogBound.JointInputs.Assembly

/-!
# The order of choices for a geometric realization

Section 23.8. Fix the open conditions, then the sizes, individual
estimates and reports. Every schedule uses those same reports.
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


open CostedLists MarkedLimits

variable (hr : r.Affine) (place : Reverse.Place p)
  (F : Realization.Bands) (ε : ℝ) (d R₀ t₀ : ℕ) (δ : ℝ)

/-- The geometric reports and the raw row estimates. Supply
these at an arbitrary sufficiently late packet, after specifying
the two working neighborhoods and before any thinning. The
reported information must suffice for every selection satisfying
it. The small loss in the Kummer estimates is imposed later. -/
def Conditions (E : IntermediateField f.π.F ℂ_[p]) (B : Disk l.T ℂ_[p])
    (D : s.Ring c) (t : ℕ) (R : Roof qbar Set.univ) : Prop :=
  ∃ v : ℕ → Opens D, ∀ w : ∀ m, Working (v m),
    (∀ S ∈ 𝓝 (0 : (model f.π.A).pt (base f.π.F ℂ)), ∀ᶠ m in atTop, (w m).U ⊆ S) →
    ∃ data : ℕ → Format D,
      let g := fun m => (⟨v m, w m, data m⟩ : Frame D)
      ∃ (Q : ∀ m i, Level r E B t d R (g m).plan i → Prop),
        (∀ m, Fill r E B t d R place (g m) (Q m)) ∧
          ∃ z : Regime, ∀ a : Selection r E B t d R place g Q,
            JointInputs.Before hr a.costs z F ε R₀ t₀ δ

/-- Construct the lists and install all the bounds on their
original levels. In particular the geometric tests in the
conclusion refer to the chosen points and costed rows. -/
theorem use_conditions (h : Ready r E B t D)
    (hc : Conditions hr place F ε d R₀ t₀ δ E B D t R) :
    JointInputs.Inputs l hr F ε d R₀ t₀ δ := by
  obtain ⟨v, hv⟩ := hc
  obtain ⟨w, hw⟩ := shrinking v
  obtain ⟨data, Q, hf, z, hz⟩ := hv w hw
  obtain ⟨q⟩ := select h hf
  exact ⟨inferInstance, inferInstance, s, D, B, E, t, R, q.lists,
    place, q.costs, z, hz q⟩

end
end SectionConjecture.LogBound.MarkedSelection
