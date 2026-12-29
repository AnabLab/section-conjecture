import SectionConjecture.LogBound.MarkedCatalogue.CopiedReports

/-!
# Copies of the whole signed block

Proof-PrescribedRows §§7–9. The two target means are unchanged,
while both signs at both places and the additional internal
observation are repeated with the original copy order.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

namespace WindowCopies

variable {N n : ℕ} (e : WindowCopies N n)

/-- Copy the observations. Preserve both targets. -/
def block (a : Signed.Block n) : Signed.Block N where
  receiver := e.terms a.receiver
  source := e.terms a.source
  internal := a.internal ∘ e.index
  E := a.E
  F := a.F

theorem block_eq {a : Signed.Block n} {b : Signed.Block N}
    (hr : b.receiver = e.terms a.receiver) (hs : b.source = e.terms a.source)
    (hi : b.internal = a.internal ∘ e.index) (hE : b.E = a.E) (hF : b.F = a.F) :
    b = e.block a := by
  cases b
  simp_all [block]

end WindowCopies

namespace SignedSamples.MarkedRows

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open Schanuel.Presentation PriceRows FullRows CostedLists PeriodBounds.ExactCosts Arith Volume
attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number

variable {κ : ℝ} {hk : 2 ≤ κ} {b j h N : ℕ} {q : ℝ} {o : ℕ}
  (B : MarkedRows hk b j h q o) (c : WindowCopies N h)

/-- Repeating the tests does not affect the geometric score. -/
theorem target_pad (ε : Bool) (R : Roof qbar Set.univ) :
    ((B.pad c).suite ε).target R = (B.suite ε).target R :=
  c.score (fun v =>
    ((B.rows v).mark ε q).test.target R.bench B.ι B.e (units hk b j).lam B.S) (units hk b j).R

end SignedSamples.MarkedRows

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
/-- Equality of the common reports, including their targets. -/
theorem FourData.block_pad (x : FourData w P v n j h q W₀) (e : WindowCopies N h) :
    let a := (x.four d pool ν hn).see R z (h := h) (fun _ => rfl) (fun _ => rfl) Rp Rc
    let b := ((x.pad e).four d pool ν hn).see R z (h := N) (fun _ => rfl) (fun _ => rfl) Rp Rc
    b = e.block a := by
  have H := x.see_pad (R := R) pool ν hn z Rp Rc e
  apply e.block_eq
  · exact H.1
  · exact H.2
  · rfl
  · exact (x.rows z.1.1.2.1).target_pad e true R
  · exact (x.rows z.1.1.2.1).target_pad e false R

omit [NumberField f.π.F] in
/-- Equality of the arc reports, including the trace and internal observations. -/
theorem FiveData.block_pad (x : FiveData w P v R n j h q W₀) (e : WindowCopies N h) :
    let a := (x.five d pool ν hn).see z (fun _ => rfl) (fun _ => rfl) x.loss_len Rp Rc
    let b := ((x.pad e).five d pool ν hn).see z (fun _ => rfl) (fun _ => rfl)
      (x.pad e).loss_len Rp Rc
    b = e.block a := by
  have H := x.see_pad pool ν hn z Rp Rc e
  apply e.block_eq
  · exact H.1
  · exact H.2.1
  · exact H.2.2
  · exact (x.lead z.1.1.2.1).target_pad e true R
  · exact (x.internal z.1.1.2.1).target_pad e false R

end MarkedCatalogue
end
end SectionConjecture.LogBound
