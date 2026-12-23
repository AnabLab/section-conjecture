import SectionConjecture.LogBound.Volume.Pivots
import SectionConjecture.LogBound.Volume.Thresholds

/-!
# Comparison of the approximate distances in the two local metrics

Section 23.7 and addendum Lemmas 22–23. Use the same mesh
for both operands in both orders. Each directed comparison uses
its own two rows from Lemma 22.2 (`lem:pivot`). On H both
comparisons are one-sided in the same direction.
-/

open OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice
open MeasureTheory Set Filter Topology

namespace SectionConjecture.LogBound.Volume

noncomputable section

open Flags

variable {n : ℕ} {σ : ℝ}

variable {ι : Type*} {A : ι → Decay} {j : Test} {p c : Operands n}

namespace Thresholds

variable (t : Thresholds A σ)

/-- Required scored tests on the finite mesh. The signs refer to
the two pivot rows for a single ordering of the operands. -/
def Tests (p c : Operands n) (j : Test) : Prop :=
  ∀ q ∈ t.mesh.Q, ∃ (w : ℝ) (hw : 0 ≤ w) (u v : Terms n),
    u.Pivots p w q ∧ v.Pivots c w q ∧
    (j = .H → (u.pair v p c hw).Arc t.allowance) ∧
    (j ≠ .H → (u.pair v p c hw).Common t.allowance)

/-- Transfer the signed mean estimate to one directed increment. -/
theorem compared (hp : ∃ a, p.Controlled (A a)) (hc : ∃ a, c.Controlled (A a))
    (h : t.Tests p c j) :
    p.increment.Compared c.increment j (σ ^ 2 / 12) := by
  refine ⟨t.mesh, t.tail hp, t.tail hc, fun q hq => ?_⟩
  obtain ⟨w, hw, u, v, ha, hb, ha', hb'⟩ := h q hq
  exact ⟨u.pair v p c hw, ha.formula, hb.formula, ha', hb'⟩

/-- Compare a whole window. The three endpoint estimates are
needed only in root mean square. No comparison on an individual
marking at different places is required. -/
theorem rows {b : Window n} (hp : b.finiteApprox = p.distances)
    (hc : b.infiniteApprox = c.distances)
    (h₁ : Endpoints b.actual b.finiteApprox σ)
    (h₂ : Endpoints b.infiniteApprox b.infinite σ)
    (h₃ : Endpoints b.infinite b.geometric σ)
    (h₄ : ∃ a, p.Controlled (A a)) (h₅ : ∃ a, c.Controlled (A a))
    (h₆ : ∃ a, p.reverse.Controlled (A a)) (h₇ : ∃ a, c.reverse.Controlled (A a))
    (h : t.Tests p c j) (h' : t.Tests p.reverse c.reverse j) :
    b.Rows j σ := by
  refine ⟨h₁, h₂, h₃, σ ^ 2 / 12, p.increment, c.increment,
    p.reverse.increment, c.reverse.increment, by positivity, ?_, ?_, ?_,
    t.compared h₄ h₅ h, t.compared h₆ h₇ h'⟩
  · linarith
  · rw [hp, p.distance]
  · rw [hc, c.distance]

end Thresholds

end
end SectionConjecture.LogBound.Volume
