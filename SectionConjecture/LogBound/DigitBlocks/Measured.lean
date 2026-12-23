import SectionConjecture.LogBound.DigitBlocks.Readings
import SectionConjecture.LogBound.Register.Complex

/-!
# From the paired measurements to the full common lattice

Sections 15–17, including the intersection step of Theorem 17.4
(`thm:short`). The first-register measurements give one length for
every subgroup sequence, shared across all evaluation requests.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid Filter Topology
open scoped Alphabet

namespace SectionConjecture.LogBound.DigitBlocks

open Ranks

noncomputable section

variable {h d : ℕ}

open Active Active.Stage Flags

namespace Diagram

variable {u v w : ℕ → ℕ} {c : ℕ} {U : Ultrafilter (Stage u v c)}

/-- No choice of the scalar or arc calculations enters the construction
of m. The length reads the whole paired state. This gives the exact
`CommonData` field used by `Flags.ComplexData`. -/
theorem measured (p : Diagram h d) [∀ j, Alphabet (p.A j)]
    (hU : Tendsto Stage.world U.toFilter World.good)
    (D : Register.Ensemble (fun j => p.A (w j) × p.A (w j)) u v c)
    (hu : ∀ᶠ j in indices hU, u j = w j ^ 2) (hw : StrictMono w)
    {C : ℝ} (hc : ∀ᶠ j in indices hU, Register.cost u (fun i => p.A (w i) × p.A (w i)) j ≤ C) :
    ∃ m : Restrictions p.A → ℝ,
      (∀ X, Tendsto (Register.reading D (Register.both w X)) U.toFilter (𝓝 (m X))) ∧
      ∀ (n : Restrictions p.B → ℝ) (a : ℕ → Registers) (ma : Restrictions (fun k => (a k).A) → ℝ)
        (na : Restrictions (fun k => (a k).B) → ℝ),
        Nonempty (CommonData ((indices hU).map w) (p.readings m n a ma na)) ∧
        (p.readings m n a ma na).Restrictions := by
  obtain ⟨m, _, _, ⟨pair⟩, hot, lim⟩ := Register.complex hU D hu hc
  refine ⟨m, fun X => (lim X).2, ?_⟩
  intro n a ma na
  let data := p.common m n a ma na pair hot
  have hl : (indices hU).map w ≤ atTop := hw.tendsto_atTop.mono_left (large_indices hU)
  exact ⟨⟨data⟩, (data.common hl).restrictions⟩

end Diagram

end

end SectionConjecture.LogBound.DigitBlocks
