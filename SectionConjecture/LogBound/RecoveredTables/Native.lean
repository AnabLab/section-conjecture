import SectionConjecture.LogBound.RecoveredTables.FullPopulation
import SectionConjecture.LogBound.PassiveWindows.NativeSource

/-!
# Source operands from native passive windows on the whole lift law

Theorem 19.1 and Appendix A. Use the actual charts for the phase test,
the source operands and the geometric estimates on the two repetitions.
-/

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

variable {z₀ : Regime} {k₀ η : ℝ} {d₀ : ℕ}
  {Q : Request h d × Test → Grouped z₀ k₀ d₀} {phase : UnitAddTorus (Fin d₀)}

/-- Physical inputs for the two orders of all five tests, after choosing the receiver
units. For each request, use one transport and the two prescribed repetitions.
The full reading to which the source is calibrated need only agree with the rank
distance on the good set up to ρ. -/
def Native (P : ℕ → Flags.Presentation) (k : ℕ → ℕ) (t : ℝ) (ω : Population Γ)
    (G : ∀ i, Set (Γ i)) (x : ∀ i, Γ i → MeasuredFlags.Reference h d → ℝ)
    (β ε ρ B : ℝ) (i : ℕ) (L : Lists p h d r.cloud (r.ok m))
    (u : ∀ i ν, Torus p (L.dim i ν)) (ν : Request h d) (g : Flags.Transport)
    (pairs : ∀ a, Pair c s r m j a g.arc.n σ)
    (Q : Request h d × Test → Grouped z₀ k₀ d₀) (phase : UnitAddTorus (Fin d₀)) : Prop :=
  ∃ (b₀ b₁ : (lifts P k t ω G x).Repetition i g.arc.n)
    (pr : ∀ a, OperandTests.Programs (pairs a) L u ν)
    (z : ∀ a, OperandTests.Points (pr a).receiver) (X : Test → Γ i → ℝ),
    (∀ a, (z a).Close (compiled _) σ) ∧ (∀ a, (pairs a).Rp = signal ((k i : ℝ) ^ 2) m) ∧
    (∀ a, SignalReadings.Displays g a (z a)) ∧
    (∀ a yy, dist (g.arc.atlas yy).cold (g.arc.reference a yy) ^ 2 =
      RaySizes.raw (k i) ((k i : ℝ) / 2) t (m + 4) *
        RaySizes.energy ((P i).registers.reference a) (2 * ((P i).s + 4))) ∧
    (∀ a, Nonempty (NativeSource (Q (ν, a)) m phase
      (X a ∘ (if a = Test.H then b₁ else b₀).index) (pr a).source β ε)) ∧
    (∀ a b, b ∈ G i → |X a b - x i b (MeasuredFlags.Reference.probe ν a)| ≤ ρ) ∧
    (∀ a b, |X a b| ≤ B)

/-- Pass the book tests on these particular charts. The endpoints now come
from the arithmetic source programs with the original source divisor. -/
theorem Native.full (hn : Native P k t ω G x β ε ρ B i L u ν g pairs Q phase)
    (hη : 0 < η) (he : z₀.ε ≤ Book.accuracy (η / 2) (5 * Request.count h d))
    (hε : η ≤ ε / 4) (hz : ∀ i, rms ((Q i).read phase) < η / 2)
    (hB : 0 ≤ B) (hx : ∀ b j, x i b j ^ 2 ≤ B ^ 2) :
    FullPopulation P k t ω G x β ε ρ (2 * B) i L u ν g pairs := by
  obtain ⟨b₀, b₁, pr, z, X, hz', hr, hd, hs, ha, hg, hb⟩ := hn
  choose y hy using fun a => (ha a).some.measured (Q := Q) (i := (ν, a)) hη he hε hz
  refine ⟨b₀, b₁, pr, z, y, X, hz', fun a => (hy a).1, hr, hd, hs,
    fun a => (hy a).2, hg, fun a b _ => ?_⟩
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add (hb a b) (abs_le_of_sq_le_sq (hx _ _) hB))

end
end SectionConjecture.LogBound.RecoveredTables
