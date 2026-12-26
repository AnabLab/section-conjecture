import SectionConjecture.LogBound.RecoveredTables.Sources
import SectionConjecture.LogBound.Realization.LostLifts

/-!
# From the full complex population to the measured lifts

Theorem 19.1, §23.8, trchoice.tex 425–442 and Appendix A (eq:realucal).
The source comparison can first use a reading for every lift, with a uniform
bound for the error on discarded lifts. Use the same transport everywhere.
The two repetitions need only have the prescribed law (Proof-PrescribedRows §8).
-/

namespace SectionConjecture.LogBound.RecoveredTables

noncomputable section

open OAI.NumberTheory.Transcendence PadicSchanuel.LocalWeights PeriodBounds
open SignalReadings OperandTests JointPlan Flags Volume Hubs UnitGrid Planning Realization Construction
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
  {pairs : ∀ a, Pair c s r m j a g.arc.n σ} {β ε ρ ξ D : ℝ}

/-- The two repetitions and the physical readings at the leaf. The complex points
serve as their own targets. Compare to the full readings `X` with a uniform error
`ρ` on good lifts and any fixed bound `D` on the other lifts. -/
def FullPopulation (P : ℕ → Flags.Presentation) (k : ℕ → ℕ) (t : ℝ) (ω : Population Γ)
    (G : ∀ i, Set (Γ i)) (x : ∀ i, Γ i → MeasuredFlags.Reference h d → ℝ)
    (β ε ρ D : ℝ) (i : ℕ) (L : Lists p h d r.cloud (r.ok m))
    (u : ∀ i ν, Torus p (L.dim i ν)) (ν : Request h d) (g : Flags.Transport)
    (pairs : ∀ a, Pair c s r m j a g.arc.n σ) : Prop :=
  ∃ (b₀ b₁ : (lifts P k t ω G x).Repetition i g.arc.n)
    (pr : ∀ a, OperandTests.Programs (pairs a) L u ν)
    (z : ∀ a, OperandTests.Points (pr a).receiver)
    (y : ∀ a, OperandTests.Points (pr a).source) (X : Test → Γ i → ℝ),
    (∀ a, (z a).Close (compiled _) σ) ∧ (∀ a, (compiled _).Close (y a) β) ∧
    (∀ a, (pairs a).Rp = signal ((k i : ℝ) ^ 2) m) ∧
    (∀ a, SignalReadings.Displays g a (z a)) ∧
    (∀ a yy, dist (g.arc.atlas yy).cold (g.arc.reference a yy) ^ 2 =
      RaySizes.raw (k i) ((k i : ℝ) / 2) t (m + 4) *
        RaySizes.energy ((P i).registers.reference a) (2 * ((P i).s + 4))) ∧
    (∀ a, rms ((y a).distances - X a ∘ (if a = Test.H then b₁ else b₀).index) ≤ ε) ∧
    (∀ a b, b ∈ G i → |X a b - x i b (MeasuredFlags.Reference.probe ν a)| ≤ ρ) ∧
    (∀ a b, b ∉ G i → |X a b - x i b (MeasuredFlags.Reference.probe ν a)| ≤ D)

/-- The cost `ξ` is reserved uniformly at the scale, before choosing any replica,
phase, repetition or transport. -/
def Transfer (P : ℕ → Flags.Presentation) (k : ℕ → ℕ) (t : ℝ) (ω : Population Γ)
    (G : ∀ i, Set (Γ i)) (x : ∀ i, Γ i → MeasuredFlags.Reference h d → ℝ)
    (ρ ξ D : ℝ) (i : ℕ) : Prop :=
  ∀ (n : ℕ) (b : (lifts P k t ω G x).Repetition i n) (y : Fin n → ℝ) (u v : Γ i → ℝ),
    (∀ a ∈ G i, |v a - u a| ≤ ρ) → (∀ a ∉ G i, |v a - u a| ≤ D) →
    rms (y - u ∘ b.index) ≤ rms (y - v ∘ b.index) + ξ

/-- Compare the source endpoints to the rank distances using their respective
common and arc lift maps. The selected raw pairs remain unchanged. -/
theorem FullPopulation.measures (h : FullPopulation P k t ω G x β ε ρ D i L u ν g pairs)
    (hk : 0 < k i) (htr : Transfer P k t ω G x ρ ξ D i) :
    Measures P k t ((k i : ℝ) / 2) (m + 4) ω G x β (ε + ξ) i C L u ν g pairs := by
  obtain ⟨b₀, b₁, pr, z, y, X, hz, hy, hr, hd, hs, hc, hg, hb⟩ := h
  refine Measures.of_sources m hk rfl rfl b₀ b₁ pr z y hz hy hr hd hs fun a => ?_
  exact (htr _ (if a = Test.H then b₁ else b₀) _ _ (X a) (hg a) (hb a)).trans
    (add_le_add_left (hc a) ξ)

end
end SectionConjecture.LogBound.RecoveredTables
