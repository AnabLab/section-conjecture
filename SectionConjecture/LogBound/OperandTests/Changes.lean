import SectionConjecture.LogBound.OperandTests.Programs

/-!
# Assembling the comparison on its exact operands

Theorem 19.1 and §§21.4, 22 and 23.8. Allow a different
enumeration at the two places. Keep the tests attached to
the charged blocks in each order.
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

attribute [local instance] Programs.localSize Programs.complexSize
variable [HasFullValueGroup]

/-- Three physical changes in the actual endpoint families.
Only the first two are priced by approximation. The last
uses the windows on the same private phase as the programs. -/
structure Change (b : Pair c s r m j a n σ) (C : ComplexList w.B.d)
    (L : Lists p h d r.cloud (r.ok m)) (u : ∀ i ν, Torus p (L.dim i ν))
    (ν : Request h d) where
  tests : Programs b L u ν
  atP : Points tests.receiver
  atC : Points tests.source
  target : Points tests.source
  first : atP.Close (compiled tests.receiver) σ
  second : (compiled tests.source).Close atC σ
  third : atC.Targets target C (Planning.angle w s r j) σ

namespace Change

variable (e : Change b C L u ν)

/-- Define the two approximation columns by reading the
actual operands of the forward programs. Neither column
involves an independent choice of distance list. -/
def window : Window n where
  actual := e.atP.distances
  finiteApprox := e.tests.receiver.distances
  infiniteApprox := e.tests.source.distances
  infinite := e.atC.distances
  geometric := e.target.distances

/-- Build the comparison on this window and these two
programs. Both approximation equalities are definitional. -/
def comparison : Comparison b C L u ν e.window where
  α := e.tests.α
  β := e.tests.β
  f := e.tests.f
  g := e.tests.g
  x := e.tests.x
  y := e.tests.y
  P := e.tests.P
  D := e.tests.D
  recv := e.tests.recv
  src := e.tests.src
  many := e.tests.many
  finite := e.tests.finite
  infinite := e.tests.infinite
  same := e.tests.same
  plus := e.tests.plus
  minus := e.tests.minus
  direct := e.tests.direct
  inverse := e.tests.inverse
  tailP := e.tests.tailP
  tailC := e.tests.tailC
  approxP := rfl
  approxC := rfl
  first := e.atP.move (compiled e.tests.receiver)
  second := (compiled e.tests.source).move e.atC
  third := e.atC.move e.target
  atP := e.first.check b.t.positive.le
  atC := e.second.check b.t.positive.le
  geometry := e.third.check

end Change

end
end SectionConjecture.LogBound.OperandTests
