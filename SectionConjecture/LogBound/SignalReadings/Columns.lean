import SectionConjecture.LogBound.SignalReadings.Places
import SectionConjecture.LogBound.OperandTests.Readings

/-!
# The five signal readings on one charged array

Addendum Statement 9 (2) and §§21.7, 23.8. The lift
measurements are the squared raw displacements in the
corresponding chart, multiplied by the inverse square of
the scale. No choice of another successful mark is made.
-/

namespace SectionConjecture.LogBound.SignalReadings

noncomputable section
open OAI.NumberTheory.Transcendence Schanuel Schanuel.Presentation Schanuel.Pairing
open PadicSchanuel.LocalWeights
open Output.Family (weight)
open OperandTests JointPlan Flags Volume Hubs UnitGrid Planning Realization Construction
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

open MeasuredFlags
open scoped Classical


attribute [local instance] Operands.lattice Operands.book Operands.metric Operands.priced
variable {D : Lifts h d} {g : Flags.Transport} {R : ℝ}

variable {pairs : ∀ a, Pair c s r m j a g.arc.n σ}
    (hR : 0 < R) (b₀ b₁ : D.Repetition i g.arc.n)
    (v : ∀ a, Change (pairs a) C L u ν)
    (hr : ∀ a, (pairs a).Rp = R)
    (hp : ∀ a, Displays g a (v a).atP)
    (ha : ∀ a (k : Fin g.arc.n),
        let y := if a = Test.H then k else g.e k
        dist (g.arc.atlas y).cold (g.arc.reference a y) ^ 2 =
          D.x i ((if a = Test.H then b₁ else b₀).index k)
            (MeasuredFlags.Reference.probe ν a, .anchor) * R ^ 2)
    (hc : ∀ a (k : Fin g.arc.n),
        dist ((v a).target.x k) ((v a).target.y k) ^ 2 =
          D.x i ((if a = Test.H then b₁ else b₀).index k)
            (MeasuredFlags.Reference.probe ν a, .distance) * (pairs a).Rc ^ 2)

/-- Normalize the full receiver after the two corrections and
use those same signal units in both squared columns of the table. -/
def columns : OperandTests.Readings D i C L u ν (transport hR g) pairs where
  common := b₀
  arc := b₁
  change := v
  receiver a k := (hp a).value hR (hr a) k
  anchor a k :=
    (anchor hR g a (if a = Test.H then k else g.e k)).trans
      ((div_eq_iff (pow_ne_zero 2 hR.ne')).mpr (ha a k))
  geometric a k := by
    rw [OperandTests.Points.distances, div_pow]
    exact (div_eq_iff (pow_ne_zero 2 (v a).tests.infinite.ne')).mpr (hc a k)

end
end SectionConjecture.LogBound.SignalReadings
