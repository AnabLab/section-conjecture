import SectionConjecture.Inputs.Classical
import SectionConjecture.Inputs.OpenAI
import SectionConjecture.LogBound.Extension.Choice
import SectionConjecture.LogBound.Fibres.Window
import SectionConjecture.LogBound.Construction.Survey

/-!
# The joint finite calculations for a fixed projected chart

The projected universal extension, the chart and the coordinates
used for approximation are fixed. The window still precedes both
jet orders, the time and the accuracy.
-/

open SAV

namespace SectionConjecture.LogBound.Counterexample

open AV

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
  {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y}

/-- Sections 12–14, Lemma 17.1 (`lem:table`), Theorem 19.1
(`thm:pair5`) and §23.8. Use the same survey in the rank and
comparison calculations. The level count and digit exponent
are fixed by the unreplicated columns before the time and
accuracy. The estimate (21.1) uses the corrected uniformity
argument in erratum A-1. -/
theorem joint (c : x.Coordinates) (oai : OpenAIInputs) (ci : ClassicalInputs)
    (o : x.Original) (b : c.Prepared o.I.u) (f : b.Fixed)
    (l : o.Charts f.π.toProjector) (ha : m ≤ f.π.a)
    (hT : ∀ (T : IntermediateField k (PadicAlgCl p)) (extra : Fin f.π.a → PadicAlgCl p),
      (∀ v ∈ T, IsAlgebraic (IntermediateField.adjoin
        (IntermediateField.adjoin k (Set.range c.tuple)) (Set.range extra)) v) →
        Algebra.trdeg k T < ((2 * f.π.a : ℕ) : Cardinal)) :
    ∃ C₁ : ℕ, ∀ r : Coordinates.Prepared.Stages f C₁, r.Affine →
      ∀ d R : ℕ, 0 < d → d < R → ∃ m₀ N : ℕ, ∀ t : ℕ, 1 ≤ t →
        ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
          Nonempty (Realization.Preparation p r.window.toBand r.round
            (2 * f.π.a) d R t m₀ N δ) := by
  obtain ⟨C, hC⟩ := survey c oai ci o b f l ha hT
  refine ⟨C, fun r hr d R hd hR => ?_⟩
  obtain ⟨F, ε, hε, h⟩ := hC r hr d R hd hR
  refine ⟨F.common.levels ε, F.exponent, fun t ht δ hδ hδ' => ?_⟩
  obtain ⟨z⟩ := h t ht δ hδ hδ'
  exact z.prepare hε

end SectionConjecture.LogBound.Counterexample
