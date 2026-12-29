import SectionConjecture.LogBound.MarkedCatalogue.PadRows
import SectionConjecture.LogBound.ValuedWindow.CopiedRows

/-!
# The two reported terms of a copied program

Proof-PrescribedRows §§8–9. The block at the issued key reads the
same signed terms in copy order. For H the complex negative term
is the arc reading of the registered loss, whose length has to
be transported to that of the rows.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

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
  {U₀ : Set ((model f.π.A).pt (base f.π.F ℂ))}
  (w : Box f.π.A (2 * f.π.a) U₀)
  (P : Packet r E D B W t i w.q)
  (d : ℕ) (v : RowLaws.Parameters) (R : Roof qbar Set.univ)

attribute [local instance] Model.space Model.prob Model.aux Model.markov
open RowLaws PriceRows
attribute [local instance] Observation.space JointPlan.Source.finite

variable {n j : ℕ}

open TraceRows

open CostedLists Volume
open SignedSamples

variable {w P v R} {h N : ℕ} {q W₀ : ℝ}

open PadicSchanuel.LocalWeights VolumeComparison.PriceSelection
namespace MarkedCatalogue

variable {d} [HasFullValueGroup] (pool : Fountain p)
  (ν : Request (2 * f.π.a) d) (hn : 3 ≤ n)
  (z : v.Point p P.Label (Request (2 * f.π.a) d) n) (Rp Rc : ℝ)

omit [NumberField f.π.F] in
/-- The receiver and source terms at any sample of a common entry,
with the two raw scales allowed to differ. -/
theorem FourData.see_pad (x : FourData w P v n j h q W₀) (e : WindowCopies N h) :
    let a := (x.four d pool ν hn).see R z (h := h) (fun _ => rfl) (fun _ => rfl) Rp Rc
    let b := ((x.pad e).four d pool ν hn).see R z (h := N) (fun _ => rfl) (fun _ => rfl) Rp Rc
    b.receiver = e.terms a.receiver ∧ b.source = e.terms a.source :=
  ⟨rfl, rfl⟩

omit [HasFullValueGroup] in
private theorem terms_eq {a b : Terms N} (hp : a.plus = b.plus) (hm : a.minus = b.minus) :
    a = b := by
  cases a
  cases b
  simp_all

omit [HasFullValueGroup] in
private theorem index_cast {l : ℕ} (hl : l = h) (e : WindowCopies N h) (i : Fin N) :
    (hl.symm ▸ e : WindowCopies N l).index i = finCongr hl.symm (e.index i) := by
  subst l
  rfl

omit [NumberField f.π.F] in
/-- At H the upper value and both marked suites are repeated
directly. The loss reading follows the transported enumeration. -/
theorem FiveData.see_pad (x : FiveData w P v R n j h q W₀) (e : WindowCopies N h) :
    let a := (x.five d pool ν hn).see z (fun _ => rfl) (fun _ => rfl) x.loss_len Rp Rc
    let b := ((x.pad e).five d pool ν hn).see z (fun _ => rfl) (fun _ => rfl)
      (x.pad e).loss_len Rp Rc
    b.receiver = e.terms a.receiver ∧ b.source = e.terms a.source ∧
      b.internal = a.internal ∘ e.index := by
  refine ⟨rfl, ?_, rfl⟩
  refine terms_eq rfl ?_
  funext i
  exact congrArg (fun l => Rc * (x.loss.readings.arc (P.atArch w d v z) l / x.loss.radius))
    (index_cast x.loss_len e i)

end MarkedCatalogue
end
end SectionConjecture.LogBound
