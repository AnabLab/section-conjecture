import SectionConjecture.LogBound.OperandTests.Programs
import SectionConjecture.LogBound.ValuedWindow.CopiedRows

/-!
# Programs at the original and the common lengths

Proof-PrescribedRows §§8–9 and trchoice 407–425. Supply the two
physical programs before copying their windows. The mesh, scales,
tails and weights are those of the issued pair. No trial of the
shorter length has to appear in the catalogue.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.OperandTests

noncomputable section

open OAI.NumberTheory.Transcendence Schanuel Schanuel.Presentation Schanuel.Pairing
open PadicSchanuel.LocalWeights
open Output.Family (weight)
open JointPlan Flags Volume Hubs UnitGrid Planning Realization Construction
local instance : Presentation.Sound := Presentation.Sound.holds
local instance [HasFullValueGroup] : ValuedLatticeLaws :=
  PadicSchanuel.ValuedLatticeTheory.holds.sound

variable {l N n p h d m i j : ℕ} [Fact p.Prime] {σ : ℝ} {a : Test}
  {w : Setup l} {s : ℕ → ℕ} {r : (w.T.retain s).experiment.Outcome}
  {c : Catalogue w} {b : Pair c s r m j a N σ} {C : ComplexList w.B.d}
  {L : Lists p h d r.cloud (r.ok m)} {u : ∀ i ν, Torus p (L.dim i ν)}
  {ν : Request h d} {e : WindowCopies N n}

/-- The original local and complex programs, compared to both
signed reports of the issued pair on the successful tail. -/
structure Physical [HasFullValueGroup] (e : WindowCopies N n) (b : Pair c s r m j a N σ)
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
  finite : 0 < b.Rp
  infinite : 0 < b.Rc
  same : weight f g P = weight x y D
  plus : ∀ q, b.forward.weight q = weight f g P
  minus : ∀ q, b.reverse.weight q = weight f g P
  direct : ∀ q : b.t.mesh.Q,
    ValuedWindow.Copied e L j u ν a (b.forward.block q) (fun i => (recv i).forward)
      (fun i => (src i).forward) (b.Rp * q) (b.Rc * q)
  inverse : ∀ q : b.t.mesh.Q,
    ValuedWindow.Copied e L j u ν a (b.reverse.block q) (fun i => (recv i).backward)
      (fun i => (src i).backward) (b.Rp * q) (b.Rc * q)
  tailP : ∃ i, ∀ k, WireDecay.Covered (b.tails i) b.Rp (recv k).forward
  tailC : ∃ i, ∀ k, ArchDecay.Covered (b.tails i) b.Rc (src k).forward

namespace Physical

attribute [local instance] localSize complexSize

variable [HasFullValueGroup] (a₀ : Physical e b L u ν)

/-- Receiver operands before repeating their positions. -/
def receiver : Operands.{1} n :=
  ValuedWindow.operands (fun i => (a₀.recv i).forward)
    (Nat.zero_lt_of_lt (e.index ⟨0, e.pos⟩).isLt) a₀.finite

/-- Source operands before repeating their positions. -/
def source : Operands.{1} n :=
  WindowPrice.operands (fun i => (a₀.src i).forward)
    (Nat.zero_lt_of_lt (e.index ⟨0, e.pos⟩).isLt) a₀.infinite

/-- Read the actual charged pair with the same units and weight.
The tail proofs use the original programs. -/
def programs (hu : L.Chosen j u) : Programs b L u ν where
  α := a₀.α
  β := a₀.β
  f := a₀.f
  g := a₀.g
  x := a₀.x
  y := a₀.y
  P := a₀.P
  D := a₀.D
  localSize := a₀.localSize
  complexSize := a₀.complexSize
  recv i := a₀.recv (e.index i)
  src i := a₀.src (e.index i)
  many := e.pos
  finite := a₀.finite
  infinite := a₀.infinite
  same := a₀.same
  plus := a₀.plus
  minus := a₀.minus
  direct q := (a₀.direct q).rows hu
  inverse q := (a₀.inverse q).rows hu
  tailP := by
    obtain ⟨i, hi⟩ := a₀.tailP
    exact ⟨i, fun k => hi (e.index k)⟩
  tailC := by
    obtain ⟨i, hi⟩ := a₀.tailC
    exact ⟨i, fun k => hi (e.index k)⟩

theorem receiver_eq (hu : L.Chosen j u) :
    (a₀.programs hu).receiver = e.operands a₀.receiver := rfl

theorem source_eq (hu : L.Chosen j u) :
    (a₀.programs hu).source = e.operands a₀.source := rfl

end Physical
end
end SectionConjecture.LogBound.OperandTests
