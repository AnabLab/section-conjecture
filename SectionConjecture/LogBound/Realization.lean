import SectionConjecture.Inputs.Classical
import SectionConjecture.Inputs.OpenAI
import SectionConjecture.LogBound.Kummer
import SectionConjecture.LogBound.Flags.System

/-!
# Remaining simultaneous realization problem in §§10–23

Theorem 19.1 (`thm:pair5`) needs geometric and arithmetic estimates on
the same moving system. The construction of that system remains open.
No new hypothesis about it is made in the project inputs.
-/

open SAV

namespace SectionConjecture.LogBound.Counterexample

open AV

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
  {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y}

/-- **Large, needs further decomposition.** §§10–14 and the
realization estimates for Theorem 19.1 (`thm:pair5`), §§18–23 and
Appendices A–C. Choose the coordinates u of the universal vector
lift and logarithm before approximation. For a fixed projection of
Proposition 11.1 use the projected field bound in Lemma 12.2. The
choice of the range in (12.2) (`eq:scales`) fixes a positive lower
bound on active length before the orders d,R. At fixed orders the
cap and speeds are bounded independently of recentering depth.

The conclusion asks for the data before the rank bounds for induced
flags, selection of a replica, a phase and unit tuples, and passage
to the five simultaneous comparisons. It still requires the smooth
locus, the simultaneous frames for the upper estimates and the S/M/A
inputs to the geometric and arithmetic estimates. -/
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
  sorry

end SectionConjecture.LogBound.Counterexample
