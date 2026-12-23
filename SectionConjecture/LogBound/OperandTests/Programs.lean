import SectionConjecture.LogBound.OperandTests.Endpoints

/-!
# The two compiled operand families for one charge

Lemma 22.4, (22.2) and §23.8. Keep the positive and
negative programs and both arithmetic directions fixed.
-/

namespace SectionConjecture.LogBound.OperandTests

noncomputable section

open OAI.NumberTheory.Transcendence Schanuel Schanuel.Presentation Schanuel.Pairing
open PadicSchanuel.LocalWeights
open Output.Family (weight)
open JointPlan Flags Volume Hubs UnitGrid Planning Realization Construction
local instance : Presentation.Sound := Presentation.Sound.holds
local instance [HasFullValueGroup] : ValuedLatticeLaws :=
  PadicSchanuel.ValuedLatticeTheory.holds.sound

variable {l n p h d m i j : ℕ} [Fact p.Prime] {σ : ℝ} {a : Test}
  {w : Setup l} {s : ℕ → ℕ} {r : (w.T.retain s).experiment.Outcome}
  {c : Catalogue w} {b : Pair c s r m j a n σ} {C : ComplexList w.B.d}
  {L : Lists p h d r.cloud (r.ok m)} {u : ∀ i ν, Torus p (L.dim i ν)}
  {ν : Request h d} {z : Window n}

/-- The charged programs for one direction and its reversal.
Specify the arithmetic rows before describing the actual
operands and their geometric targets. -/
structure Programs [HasFullValueGroup] (b : Pair c s r m j a n σ)
    (L : Lists p h d r.cloud (r.ok m)) (u : ∀ i ν, Torus p (L.dim i ν))
    (ν : Request h d) where
  α : Type
  β : Type
  f : Term α
  g : Term α
  x : Term β
  y : Term β
  P : ℕ
  D : ℕ
  [localSize : NeZero P]
  [complexSize : NeZero D]
  recv : Fin n → Reverse.Local f g P
  src : Fin n → Reverse.Arch x y D
  many : 0 < n
  finite : 0 < b.Rp
  infinite : 0 < b.Rc
  same : weight f g P = weight x y D
  plus : ∀ q, b.forward.weight q = weight f g P
  minus : ∀ q, b.reverse.weight q = weight f g P
  direct : ∀ q : b.t.mesh.Q, Nonempty
    (ValuedWindow.Rows L j u ν a (b.forward.block q) (fun i => (recv i).forward)
      (fun i => (src i).forward) (b.Rp * q) (b.Rc * q))
  inverse : ∀ q : b.t.mesh.Q, Nonempty
    (ValuedWindow.Rows L j u ν a (b.reverse.block q) (fun i => (recv i).backward)
      (fun i => (src i).backward) (b.Rp * q) (b.Rc * q))
  tailP : ∃ i, ∀ k, WireDecay.Covered (b.tails i) b.Rp (recv k).forward
  tailC : ∃ i, ∀ k, ArchDecay.Covered (b.tails i) b.Rc (src k).forward

attribute [local instance] Programs.localSize Programs.complexSize

variable [HasFullValueGroup] (e : Programs b L u ν)

/-- Full compiled operands on the receiver list. -/
def Programs.receiver : Operands.{1} n :=
  ValuedWindow.operands (fun i => (e.recv i).forward) e.many e.finite

/-- Full compiled operands on the marked complex list. -/
def Programs.source : Operands.{1} n :=
  WindowPrice.operands (fun i => (e.src i).forward) e.many e.infinite

end
end SectionConjecture.LogBound.OperandTests
