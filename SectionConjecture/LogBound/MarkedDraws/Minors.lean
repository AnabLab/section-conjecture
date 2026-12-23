import SectionConjecture.LogBound.MarkedDraws.Rows
import SectionConjecture.LogBound.PriceRows.Ordinary

/-!
# Ordinary frames on the marked complex sample

Section 17.3 and §23.8. Check the actual list at the
selected alternative before any working-condition loss.
-/

namespace SectionConjecture.LogBound.MarkedDraws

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

open PriceRows PadicSchanuel.LocalWeights VolumeComparison.PriceSelection
attribute [local instance] Observation.space JointPlan.Source.finite

variable {n j : ℕ}

attribute [local instance] Minors.field Minors.number Minors.finite

variable (H : P.Label → Minors)

/-- The threshold in §17.3, fixed before drawing the common
complex embedding. -/
def Packet.cutoff (r : Stages f C₁) (i : ℕ) : ℝ :=
  (r.round.k i : ℝ) ^ (r.window.α + 10 * r.window.upper)

/-- One indicator covers the entire finite list of entries
and minors at this alternative. -/
def Packet.ordinaryRow (n : ℕ) : Entry (P.draw w d v R n) :=
  RowLaws.entry (P.complex w d v R (fun _ _ => ∅) (fun _ _ => MeasurableSet.empty) n)
    (f := fun z : Arch v n P.Label => (H z.1.1.1).test v n (Packet.cutoff r i) z)
    zero_le_one (fun i₀ : P.Label =>
      ⟨1, arch_tag v R n i₀ (fun j => (H j).test v n (Packet.cutoff r i))
        ((H i₀).initial v R n i₀ (Packet.cutoff r i))⟩)

/-- At every successful rotation the logarithms of these
specific minors are small for the recorded embedding. -/
theorem Packet.ordinary_success {z : v.Point p P.Label (Request (2 * f.π.a) d) n}
    (hz : (P.ordinaryRow w d v R H n).cost z < 1) :
    let m := H z.1.1.2.1
    ∀ j, |Real.log ‖z.1.1.2.2.1 (m.ι (m.val j))‖| < Packet.cutoff r i := by
  let z₀ : Arch v n P.Label :=
    (((z.1.1.2.1, z.1.1.2.2.1), z.1.1.1, z.1.2.1), z.2)
  change 1 * (H z.1.1.2.1).test v n (Packet.cutoff r i) z₀ < 1 at hz
  rw [one_mul] at hz
  exact (H z.1.1.2.1).success v n (Packet.cutoff r i) (z := z₀) hz

/-- The sum of the heights over the actual list suffices to
fund the ordinary row at this scale and alternative. -/
theorem Packet.ordinary_rate {δ α σ A C : ℝ} (h : Adequate r E t i δ)
    (ha : r.window.admits α σ) (hA : 0 ≤ A)
    (hh : ∀ z, ∑ j, Arith.height ((H z).val j) ≤
      A * (r.round.k i : ℝ) ^ (r.window.τ₁ / 2) * (P.input h ha).H)
    (hG : Module.finrank ℚ f.π.F * (2 * A) ≤
      RowTests.factor r.window.toBand (r.round.k i) δ C) :
    (P.ordinaryRow w d v R H n).Rate r.window.toBand (r.round.k i) δ C := by
  refine RowLaws.uniform _ _ _ (P.input h ha)
    (r := 2 * A * (r.round.k i : ℝ) ^ (-9 * r.window.upper)) ?_ ?_
  · intro z
    exact arch_tag v (I := P.Label) R n z (fun j => (H j).test v n (Packet.cutoff r i))
      ((H z).bound (I := P.Label) v R n z (x := P.input h ha) P.size.le P.point.available.2.1 hA (hh z))
  · rw [one_mul]
    exact RowTests.Estimate.minor P.size.le (Nat.cast_nonneg _) le_rfl hG

end
end SectionConjecture.LogBound.MarkedDraws
