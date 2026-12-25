import SectionConjecture.LogBound.RecoveredTables.Calibrated

/-!
# Recovering the table from inexact geometric realizations

Lemma 17.1 (`lem:table`), Theorem 19.1 and Appendix A
(`eq:realucal`). The original law of the lifts bounds all five
corrections, including the one in the order of the arc. The same
precision controls each request and all repetitions.
-/

namespace SectionConjecture.LogBound.RecoveredTables

noncomputable section
open OAI.NumberTheory.Transcendence Schanuel Schanuel.Presentation Schanuel.Pairing
open PadicSchanuel.LocalWeights
open SignalReadings
open OperandTests JointPlan Flags Volume Hubs UnitGrid Planning Realization Construction
local instance : Presentation.Sound := Presentation.Sound.holds
local instance [HasFullValueGroup] : ValuedLatticeLaws :=
  PadicSchanuel.ValuedLatticeTheory.holds.sound

variable {l n p h d m i j : ℕ} [Fact p.Prime] {σ : ℝ} {a : Test}
  {w : Setup l} {s : ℕ → ℕ} {r : (w.T.retain s).experiment.Outcome}
  {c : Catalogue w} {C : ComplexList w.B.d}
  {L : Lists p h d r.cloud (r.ok m)} {u : ∀ i ν, Torus p (L.dim i ν)}
  {ν : Request h d}

attribute [local instance] Programs.localSize Programs.complexSize
variable [HasFullValueGroup]

open MeasuredFlags
open scoped Classical


attribute [local instance] Operands.lattice Operands.book Operands.metric Operands.priced
variable {g : Flags.Transport}

open OAI.NumberTheory.Transcendence.PeriodBounds
variable {Γ : ℕ → Type} [∀ i, Fintype (Γ i)]
    {P : ℕ → Flags.Presentation} {k : ℕ → ℕ} {t T : ℝ} {b' : ℕ}
    {ω : Population Γ} {G : ∀ i, Set (Γ i)}
    {x : ∀ i, Γ i → MeasuredFlags.Reference h d → ℝ}
    {pairs : ∀ a, JointPlan.Pair c s r m j a g.arc.n σ}

variable {β B ε : ℝ}

/-- Recover all the exact readings from the full charged programs,
the five actual pairs and the finite-precision geometric estimates. -/
theorem measured (hk : 1 < k i) (hT : 0 < T)
    (hb : 0 ≤ β) (hσ : β < σ) (hn : 0 ≤ B)
    (hε : ε * (ε + 2 * B) ≤ (σ - β) ^ 2)
    (hx : ∀ b y, 0 ≤ x i b y)
    (hB : ∀ y, ω.mean (lifts P k t ω G x).x i (y, .distance) ≤ B ^ 2)
    (b₀ b₁ : (lifts P k t ω G x).Repetition i g.arc.n)
    (pr : ∀ a, OperandTests.Programs (pairs a) L u ν)
    (z : ∀ a, OperandTests.Points (pr a).receiver)
    (y z' : ∀ a, OperandTests.Points (pr a).source)
    (h₀ : ∀ a, (z a).Close (compiled _) σ)
    (h₁ : ∀ a, (compiled _).Close (y a) β)
    (h₂ : ∀ a, (y a).Targets (z' a) C (Planning.angle w s r j) σ)
    (hr : ∀ a, (pairs a).Rp = uSig (k i) b' T)
    (hp : ∀ a, Displays g a (z a))
    (hs : ∀ a y, dist (g.arc.atlas y).cold (g.arc.reference a y) ^ 2 =
      RaySizes.raw (k i) T t b' *
        RaySizes.energy ((P i).registers.reference a) (2 * ((P i).s + 4)))
    (hc : ∀ a, rms ((z' a).distances - fun j =>
      x i ((if a = Test.H then b₁ else b₀).index j) (MeasuredFlags.Reference.probe ν a)) ≤ ε) :
    Nonempty (OperandTests.Readings (lifts P k t ω G x) i C L u ν
      (transport (uSig_pos (show 1 < (k i : ℝ) by exact_mod_cast hk) b' hT) g) pairs) := by
  let rep := fun a : Test => if a = .H then b₁ else b₀
  let D := fun a j => x i ((rep a).index j) (MeasuredFlags.Reference.probe ν a)
  have hd (a : Test) : rms (D a) ≤ B := by
    refine (Real.sqrt_le_left hn).mpr ?_
    rw [(rep a).mean (D a) (MeasuredFlags.Reference.probe ν a, .distance) (fun _ => rfl)]
    exact hB _
  choose v h h' using fun a => corrected hb hσ hε (pr a) (z a) (y a) (z' a)
    (h₀ a) (h₁ a) (h₂ a) (hp a) (D a) (fun _ => hx _ _) (hd a) (hc a)
  exact ⟨packet hk hT b₀ b₁ v hr h hs h'⟩

end
end SectionConjecture.LogBound.RecoveredTables
