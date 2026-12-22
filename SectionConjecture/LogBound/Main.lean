import SectionConjecture.Inputs.OpenAI
import SectionConjecture.LogBound.Kummer.Choices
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

namespace Counterexample

variable {x : Counterexample G U m y} (c : x.Coordinates)

/-- Proposition 11.1 (`prop:kummer2`), applied to the arithmetic image
graphs of the prepared sequence. **Open.** This includes the finite list,
the uniform bound on the index, and descent to the arithmetic field. -/
theorem Coordinates.Prepared.kummer_bounds {c : x.Coordinates}
    {n : ℕ} {u : Fin n → PadicAlgCl p} (d : c.Prepared u) : d.Bounds := by
  sorry

/-- Proposition 11.1 (`prop:kummer2`), from the three input estimates. -/
theorem Coordinates.Prepared.kummer_choices {c : x.Coordinates}
    {n : ℕ} {u : Fin n → PadicAlgCl p} (d : c.Prepared u) : d.Choices :=
  d.kummer_bounds.choices

/-- What §11 can supply once the auxiliary affine coordinates of §10
have been chosen. Projected coordinates may include at most a new
parameters independent over the original joint field. -/
def Supply : Prop :=
  ∀ (n : ℕ) (u : Fin n → PadicAlgCl p),
    ∃ (d : c.Prepared u) (f : d.Fixed), m ≤ f.π.a ∧
      ∀ (T : IntermediateField k (PadicAlgCl p)) (extra : Fin f.π.a → PadicAlgCl p),
        (∀ v ∈ T, IsAlgebraic (IntermediateField.adjoin
          (IntermediateField.adjoin k (Set.range c.tuple)) (Set.range extra)) v) →
          Algebra.trdeg k T < ((2 * f.π.a : ℕ) : Cardinal)

theorem supply (oai : OpenAIInputs) : Supply c := by
  intro n u
  obtain ⟨d⟩ := c.prepare u oai.splitSheets
  obtain ⟨f⟩ := d.kummer_choices.fix
  exact ⟨d, f, f.dimension, f.projected_small⟩

/-- **Open construction** of the universal vector lift of §10, its
projection using the supplied sequence, and §§12–23 and Appendices A–C.
Lemmas 12.2, 14.3, 15.2 and 17.1–3 and Theorem 19.1 must supply the
families. The S/M/A inputs for this theorem are still being stated. -/
theorem afterProjection (oai : OpenAIInputs) (hs : Supply c) :
    ∃ a₀ : ℕ, m ≤ a₀ ∧ ∃ η₀ : ℝ, 0 < η₀ ∧
      ∀ d R : ℕ, 0 < d → d < R → Families (2 * a₀) d R η₀ := by
  sorry

theorem families (x : Counterexample G U m y) (oai : OpenAIInputs) :
    ∃ a₀ : ℕ, m ≤ a₀ ∧ ∃ η₀ : ℝ, 0 < η₀ ∧
      ∀ d R : ℕ, 0 < d → d < R → Families (2 * a₀) d R η₀ := by
  obtain ⟨c⟩ := x.coordinates_exist
  exact afterProjection c oai (supply c oai)

end Counterexample

theorem Counterexample.impossible (x : Counterexample G U m y) (oai : OpenAIInputs) :
    False := by
  obtain ⟨a₀, ha, η₀, hη, hf⟩ := x.families oai
  exact no_families (Nat.mul_pos (by decide) (x.positive.trans_le ha)) hη hf

end LogBound

/-- Theorem 1.2 (`thm:as6`). Depends on the unfinished construction
in `Coordinates.Prepared.kummer_bounds` and `Counterexample.afterProjection`. -/
theorem logBound (oai : OpenAIInputs) : LogBound := by
  intro k _ _ _ _ G U m hU hu p _ hp _ y hy C f hf O z hz
  by_contra! h
  exact LogBound.Counterexample.impossible
    ⟨hU, hu, hp, hy, C, f, hf, O, z, hz, h⟩ oai

end SectionConjecture
