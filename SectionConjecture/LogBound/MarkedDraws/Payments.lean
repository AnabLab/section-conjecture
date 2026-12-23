import SectionConjecture.LogBound.MarkedDraws.Trace
import SectionConjecture.LogBound.MarkedDraws.Rows
import SectionConjecture.LogBound.RowLaws.Pointwise
import SectionConjecture.LogBound.RowLaws.Reports

/-!
# Paying the signed errors on the joint point

Lemma 22.4 (`lem:fixed5`) and §23.8. Use the very same
projection of the point as in each unconditioned row bound.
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

open Volume
variable {N : ℕ} (rows : Fin N → Entry (P.draw w d v R n))
  (z : v.Point p P.Label (Request (2 * f.π.a) d) n) {W₀ A : ℝ}

/-- The exact ordinary and private angles of this joint point. -/
abbrev Packet.atArch : Arch v n P.Label :=
  (((z.1.1.2.1, z.1.1.2.2.1), z.1.1.1, z.1.2.1), z.2)

/-- The exact embedding and p-adic charges at a particular
request, at the same point. -/
abbrev Packet.atReceiver (ν : Request (2 * f.π.a) d) : Frost v n P.Label p :=
  (((z.1.1.2.1, z.1.1.2.2.2 ν), z.1.2.2 ν), z.2)

variable (F : P.Label → Suite (P.two w) n j)

/-- The listed complex comparison pays for its actual error. -/
theorem Packet.pay_arch (g : ∀ a, ArchTest v (F a))
    (t : Fin N) (ht : rows t = (P.archRow w d v R F g).row)
    (hw : 5 * W₀ ≤ A * (F z.1.1.2.1).Z) :
    Paid rows z W₀ A
      |score (units (P.two w) n j).R ((g z.1.1.2.1).values (P.atArch w d v z)) -
        (F z.1.1.2.1).target R| := by
  intro a ha
  refine (g z.1.1.2.1).charge R (z := P.atArch w d v z) t ?_
    (hw.trans (mul_le_mul_of_nonneg_right ha (zero_le_one.trans (F _).one)))
  rw [ht]
  exact P.arch_cost w d v R F g z

/-- The matched price at a request controls the corresponding
error at that request, with the same target as at infinity. -/
theorem Packet.pay_local [HasFullValueGroup] (pool : Fountain p) (u : v.Λ)
    (ν : Request (2 * f.π.a) d) (g : ∀ a, FrostTest v (F a) pool u)
    (t : Fin N) (ht : rows t = (P.localRow w d v R F pool u ν g).row)
    (hw : 5 * W₀ ≤ A * (F z.1.1.2.1).Z) :
    Paid rows z W₀ A
      |score (units (P.two w) n j).R ((g z.1.1.2.1).values (P.atReceiver w d v z ν)) -
        (F z.1.1.2.1).target R| := by
  intro a ha
  refine (g z.1.1.2.1).charge R (z := P.atReceiver w d v z ν) t ?_
    (hw.trans (mul_le_mul_of_nonneg_right ha (zero_le_one.trans (F _).one)))
  rw [ht]
  exact P.local_cost w d v R F pool u ν g z

variable (φ : Arch v n P.Label → ℝ)
  (hi : Integrable φ (JointPlan.average (archLaw v R n)))
  (hp : ∀ᵐ x ∂JointPlan.average (archLaw v R n), 0 ≤ φ x)
  {Z : ℝ} (hZ : 0 ≤ Z)

/-- One internal trace price pays for the positive part of
the difference of the two actual means of the subtracted row. -/
theorem Packet.pay_trace (t : Fin N) (ht : rows t = P.traceRow w d v R φ hi hp hZ)
    (hw : 5 * W₀ ≤ A * Z) (hW : 0 < W₀) {m : ℕ} (x y : Fin m → ℝ) (Rc : ℝ)
    (he : max (score Rc x - score Rc y) 0 ≤ φ (P.atArch w d v z)) :
    Paid rows z W₀ A (max (score Rc x - score Rc y) 0) := by
  apply Paid.upper t _ hZ hw hW ((le_max_right _ _).trans he) he
  rw [ht]
  exact P.trace_cost w d v R φ hi hp hZ z

/-- On the arc a deterministic price suffices for the
one-sided error at the receiver. -/
theorem Packet.pay_upper {q : ℝ} (hq : 0 ≤ q) (t : Fin N)
    (ht : rows t = pointwise (P.draw w d v R n) hZ hq)
    (hw : 5 * W₀ ≤ A * Z) (hW : 0 < W₀) {e : ℝ} (he : e ≤ q) :
    Paid rows z W₀ A (max e 0) := by
  apply Paid.upper t _ hZ hw hW hq (max_le he hq)
  rw [ht]
  exact pointwise_cost _ hZ hq z

end
end SectionConjecture.LogBound.MarkedDraws
