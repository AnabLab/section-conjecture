import SectionConjecture.LogBound.SignalReadings.Columns
import SectionConjecture.LogBound.SignalReadings.Lifts

/-!
# Identification of the charged measurements with the lift population

Theorem 19.1, §21.7 and (17.3). Apply the raw formula for
the top speeds to the shared transport. Only the geometric
endpoint on the source side is supplied for each lift.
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

open OAI.NumberTheory.Transcendence.PeriodBounds
variable {Γ : ℕ → Type} [∀ i, Fintype (Γ i)]
    {P : ℕ → Flags.Presentation} {k : ℕ → ℕ} {t T : ℝ} {b' : ℕ}
    {ω : Population Γ} {G : ∀ i, Set (Γ i)}
    {x : ∀ i, Γ i → MeasuredFlags.Reference h d → ℝ}
    {pairs : ∀ a, JointPlan.Pair c s r m j a g.arc.n σ}

/-- Produce the five readings with the specified lift indices and
no separate assumption about agreement of the anchor column. -/
def packet (hk : 1 < k i) (hT : 0 < T)
    (b₀ b₁ : (lifts P k t ω G x).Repetition i g.arc.n)
    (v : ∀ a, OperandTests.Change (pairs a) C L u ν)
    (hr : ∀ a, (pairs a).Rp = uSig (k i) b' T)
    (hp : ∀ a, Displays g a (v a).atP)
    (hs : ∀ a y, dist (g.arc.atlas y).cold (g.arc.reference a y) ^ 2 =
      RaySizes.raw (k i) T t b' *
        RaySizes.energy ((P i).registers.reference a) (2 * ((P i).s + 4)))
    (hc : ∀ a (j : Fin g.arc.n), dist ((v a).target.x j) ((v a).target.y j) =
      x i ((if a = Test.H then b₁ else b₀).index j)
        (MeasuredFlags.Reference.probe ν a) * (pairs a).Rc) :
    OperandTests.Readings (lifts P k t ω G x) i C L u ν
      (transport (uSig_pos (show 1 < (k i : ℝ) by exact_mod_cast hk) b' hT) g) pairs := by
  have hk' : 1 < (k i : ℝ) := by exact_mod_cast hk
  refine columns (uSig_pos hk' b' hT) b₀ b₁ v hr hp ?_ ?_
  · intro a j
    dsimp only
    refine Eq.trans ?_ (congrArg (· * uSig (k i) b' T ^ 2)
      (recorded P k t ω G x ν a ((if a = Test.H then b₁ else b₀).index j)).symm)
    rw [hs, RaySizes.scale hk', RaySizes.cost]
    ring
  · intro a j
    rw [hc, mul_pow]
    rfl

end
end SectionConjecture.LogBound.SignalReadings
