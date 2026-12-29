import SectionConjecture.LogBound.RecoveredTables.Native
import SectionConjecture.LogBound.PassiveWindows.MarkedSource

/-!
# The two repetitions in the native comparison

Proof-NativePanel §4 and trlist 45–94. Use the orders of the
actual source groups at a fixed request. Common markings and
arc markings may have different multiplicities and window
counts. The four common tests need only agree on the lift read
at each position. The transport and the receiver stay fixed.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.RecoveredTables

noncomputable section

open OAI.NumberTheory.Transcendence PadicSchanuel.LocalWeights PeriodBounds
open SignalReadings OperandTests JointPlan Flags Volume Hubs UnitGrid
open Planning Realization Construction
open MeasuredFlags Filter

variable {l n p h d m i j : ℕ} [Fact p.Prime] {σ : ℝ}
  {w : Setup l} {s : ℕ → ℕ} {r : (w.T.retain s).experiment.Outcome}
  {c : Catalogue w} {C : ComplexList w.B.d}
  {L : Lists p h d r.cloud (r.ok m)} {u : ∀ i ν, Torus p (L.dim i ν)}
  {ν : Request h d}

attribute [local instance] Programs.localSize Programs.complexSize
variable [HasFullValueGroup] {Γ : ℕ → Type} [∀ i, Fintype (Γ i)]
  {P : ℕ → Flags.Presentation} {k : ℕ → ℕ} {t : ℝ}
  {ω : Population Γ} {G : ∀ i, Set (Γ i)}
  {x : ∀ i, Γ i → MeasuredFlags.Reference h d → ℝ} {g : Flags.Transport}
  {pairs : ∀ a, Pair c s r m j a g.arc.n σ} {β ε ρ B : ℝ}

open ProductDisks PassiveWindows
open scoped Classical

variable {z₀ : Regime} {k₀ η : ℝ} {d₀ : ℕ}
  {Q : Request h d × Test → Grouped z₀ k₀ d₀} {phase : UnitAddTorus (Fin d₀)}

/-- One transport of the receiver and one calibrated source per test.
The two signed rows of each program use the same operands. The two
counts record the number of markings over each lift, before taking
the products with their windows. -/
def MarkedTests (P : ℕ → Flags.Presentation) (k : ℕ → ℕ) (t : ℝ)
    (G : ∀ i, Set (Γ i)) (x : ∀ i, Γ i → MeasuredFlags.Reference h d → ℝ)
    (β ε ρ B : ℝ) (i : ℕ) (L : Lists p h d r.cloud (r.ok m))
    (u : ∀ i ν, Torus p (L.dim i ν)) (ν : Request h d) (g : Flags.Transport)
    (pairs : ∀ a, Pair c s r m j a g.arc.n σ)
    (Q : Request h d × Test → Grouped z₀ k₀ d₀) (phase : UnitAddTorus (Fin d₀)) : Prop :=
  ∃ (pr : ∀ a, OperandTests.Programs (pairs a) L u ν)
    (z : ∀ a, OperandTests.Points (pr a).receiver) (X : Test → Γ i → ℝ)
    (w : ∀ a, MarkedSource (Q (ν, a)) m phase (X a) (pr a).source β ε) (c₀ c₁ : ℕ),
    (∀ a, (z a).Close (compiled _) σ) ∧
    (∀ a, SignalReadings.Displays g a (z a)) ∧
    (∀ a yy, dist (g.arc.atlas yy).cold (g.arc.reference a yy) ^ 2 =
      RaySizes.raw (k i) ((k i : ℝ) / 2) t (m + 4) *
        RaySizes.energy ((P i).registers.reference a) (2 * ((P i).s + 4))) ∧
    (∀ b, (Finset.univ.filter ((w .F).lift · = b)).card = c₀) ∧
    (∀ b, (Finset.univ.filter ((w .H).lift · = b)).card = c₁) ∧
    (∀ a, a ≠ .H → ∀ l, (w a).index l = (w .F).index l) ∧
    (∀ a b, b ∈ G i → |X a b - x i b (MeasuredFlags.Reference.probe ν a)| ≤ ρ) ∧
    (∀ a b, |X a b| ≤ B)

/-- Use the order of F for the common repetition and the order
of H for the arc repetition. Equal multiplicity on the markings
gives the exact frequencies of the two repetitions. -/
theorem MarkedTests.native (a : MarkedTests P k t G x β ε ρ B i L u ν g pairs Q phase)
    (he : 0 ≤ ε) (hu : ∀ b, ω.weight i b = (Fintype.card (Γ i) : ℝ)⁻¹)
    (hr : ∀ a, (pairs a).Rp = signal ((k i : ℝ) ^ 2) m) :
    Native P k t ω G x β ε ρ B i L u ν g pairs Q phase := by
  obtain ⟨pr, z, X, w, c₀, c₁, hz, hd, hs, hc, ha, hi, hg, hb⟩ := a
  let D := lifts P k t ω G x
  let b₀ : D.Repetition i g.arc.n :=
    Lifts.Repetition.ofMarkings (w .F).hn (w .F).order (w .F).lift hu hc
  let b₁ : D.Repetition i g.arc.n :=
    Lifts.Repetition.ofMarkings (w .H).hn (w .H).order (w .H).lift hu ha
  refine ⟨b₀, b₁, pr, z, X, hz, hr, hd, hs, fun a => ?_, hg, hb⟩
  by_cases h : a = .H
  · subst a
    rw [ite_eq_left rfl]
    exact ⟨(w .H).native he⟩
  · rw [ite_eq_right h, show b₀.index = (w a).index from funext fun l => (hi a h l).symm]
    exact ⟨(w a).native he⟩

end
end SectionConjecture.LogBound.RecoveredTables
