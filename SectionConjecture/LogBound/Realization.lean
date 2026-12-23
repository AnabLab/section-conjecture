import SectionConjecture.LogBound.Realization.Joint

/-!
# From the projected calculations to a simultaneous system

Choose the original logarithms before learning the approximation
and projector. Fix the range for the exponents before the two jet
orders, and the word bounds before time and accuracy.
-/

open SAV

namespace SectionConjecture.LogBound.Counterexample

open AV

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
  {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y}

/-- Choose the lifts, logarithms and projected charts of §§10–12,
then use the finite tests for (17.3) on a single sampling band.
The constant controlling the speeds comes from the number of
levels and the word lengths at fixed orders. -/
theorem systems (c : x.Coordinates) (oai : OpenAIInputs) (ci : ClassicalInputs) :
    ∃ (n : ℕ) (u : Fin n → PadicAlgCl p),
      ∀ (b : c.Prepared u) (f : b.Fixed), m ≤ f.π.a →
        (∀ (T : IntermediateField k (PadicAlgCl p)) (extra : Fin f.π.a → PadicAlgCl p),
          (∀ v ∈ T, IsAlgebraic (IntermediateField.adjoin
            (IntermediateField.adjoin k (Set.range c.tuple)) (Set.range extra)) v) →
            Algebra.trdeg k T < ((2 * f.π.a : ℕ) : Cardinal)) →
        ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ d R : ℕ, 0 < d → d < R →
          ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ, 1 ≤ t → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
            Nonempty (Flags.System (2 * f.π.a) d R t η₀ C δ) := by
  obtain ⟨o⟩ := x.original_exists
  refine ⟨_, o.I.u, ?_⟩
  intro b f ha hT
  obtain ⟨l⟩ := o.charts_exist f.π.toProjector
  obtain ⟨C₁, hv⟩ := joint c oai ci o b f l ha hT
  obtain ⟨r, hr⟩ := Coordinates.Prepared.Stages.choose_affine f C₁ ha
  refine ⟨Active.floor r.window.toBand, Active.floor_pos _, ?_⟩
  intro d R hd hR
  obtain ⟨m₀, N, hw⟩ := hv r hr d R hd hR
  refine ⟨MeasuredFlags.cap (m₀ + 4) N, MeasuredFlags.cap_nonneg _ _, ?_⟩
  intro t ht δ hδ hδ'
  obtain ⟨w⟩ := hw t ht δ hδ hδ'
  exact w.system

end SectionConjecture.LogBound.Counterexample
