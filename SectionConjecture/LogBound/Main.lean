import SectionConjecture.Inputs.OpenAI
import SectionConjecture.LogBound.Statement
import SectionConjecture.LogBound.Obstruction

/-!
# Assembly of the logarithm bound, draft §24

The arithmetic construction of the families is work in progress. In
particular no hypothesis of OpenAIInputs asserts this construction.
-/

open SAV

namespace SectionConjecture

open AV

namespace LogBound

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
  {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}

/-- The local data of equation (10.1) (`eq:counter`), before any projection.
The uniform dimension condition holds on the original locally closed locus. -/
structure Counterexample (G : AbVar k) (U : Set G.sch.left)
    (m : ℕ) (y : G.Point (PadicAlgCl p)) where
  locallyClosed : IsLocallyClosed U
  uniform : UniformCyclicDim G U m
  odd : Odd p
  mem : image y ∈ U
  chart : Chart G
  f : chart.R →ₐ[k] PadicAlgCl p
  point : chart.point f = y
  origin : OriginChart G
  z : origin.R → PadicAlgCl p
  log : origin.HasLog y z
  small : Algebra.trdeg k (jointField f z) < (m : Cardinal)

omit [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] in
theorem Counterexample.positive (x : Counterexample G U m y) : 0 < m := by
  by_contra! hm
  have h := x.small
  simp [Nat.eq_zero_of_le_zero hm] at h

/-- **Open construction** in §§10–23 and Appendices A–C.
The projection of §11 fixes a₀ and the active fraction has a lower bound
before the orders are chosen. Lemmas 12.2, 14.3, 15.2 and 17.1–3 and
Theorem 19.1 must supply the families for these orders. The S/M/A inputs
for this theorem are still being stated. -/
theorem Counterexample.families (x : Counterexample G U m y) (oai : OpenAIInputs) :
    ∃ a₀ : ℕ, m ≤ a₀ ∧ ∃ η₀ : ℝ, 0 < η₀ ∧
      ∀ d R : ℕ, 0 < d → d < R → Families (2 * a₀) d R η₀ := by
  sorry

theorem Counterexample.impossible (x : Counterexample G U m y) (oai : OpenAIInputs) :
    False := by
  obtain ⟨a₀, ha, η₀, hη, hf⟩ := x.families oai
  exact no_families (Nat.mul_pos (by decide) (x.positive.trans_le ha)) hη hf

end LogBound

/-- Theorem 1.2 (`thm:as6`). Depends on the unfinished construction
`LogBound.Counterexample.families`. -/
theorem logBound (oai : OpenAIInputs) : LogBound := by
  intro k _ _ _ _ G U m hU hu p _ hp _ y hy C f hf O z hz
  by_contra! h
  exact LogBound.Counterexample.impossible
    ⟨hU, hu, hp, hy, C, f, hf, O, z, hz, h⟩ oai

end SectionConjecture
