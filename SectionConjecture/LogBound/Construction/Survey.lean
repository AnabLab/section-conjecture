import SectionConjecture.Inputs.Classical
import SectionConjecture.Inputs.OpenAI
import SectionConjecture.LogBound.Extension.Choice
import SectionConjecture.LogBound.Fibres.Window
import SectionConjecture.LogBound.JointPlan.Existence

/-!
# Joint input for the arithmetic and analytic constructions

The two sets of columns are shared by the whole finite calculation.
Fix their sizes before the time and precision. The geometric
calculations only concern schedules of the chosen arithmetic plan.
-/

open SAV

namespace SectionConjecture.LogBound.Counterexample

open AV

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
  {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y}

/-- Sections 12–14, Lemma
17.1 (`lem:table`), Theorem 19.1 (`thm:pair5`), §§18–23,
Appendices A–C and erratum A-1. Construct the arithmetic plan and
its realisations on one set of choices.

* The lists of unreplicated columns are those of §§16–17 and
  23.1. Lemma 12.2 (`lem:equations`) bounds the equation list.
  Input degrees are below R and output degrees below 2R−1.
  The auxiliary slots of §21 do not enter the digit exponent.
* For (23.1)–(23.3), supply the individual row integrals on the
  original laws and the losses under the joint conditioning.
  Fix the countable preparation conditions for selecting clouds.
* On each retained schedule supply the energy fields, marked
  lifts, uncharged lengths, quotient minors, jet equations and
  probes in the two registers. Keep the weighted samples for the
  common and arc calculations on the same six means.
* On the successful replicas use those lifts for the disks,
  permutation and two signed comparisons. Give the disk witnesses
  on every retained subsequence with varying replica and label.
  The regime for recovery precedes the scales. The unit and
  private phase tests use the actual outcomes of the experiment. -/
theorem survey (c : x.Coordinates) (oai : OpenAIInputs) (ci : ClassicalInputs)
    (o : x.Original) (b : c.Prepared o.I.u) (f : b.Fixed)
    (l : o.Charts f.π.toProjector) (ha : m ≤ f.π.a)
    (hT : ∀ (T : IntermediateField k (PadicAlgCl p)) (extra : Fin f.π.a → PadicAlgCl p),
      (∀ v ∈ T, IsAlgebraic (IntermediateField.adjoin
        (IntermediateField.adjoin k (Set.range c.tuple)) (Set.range extra)) v) →
        Algebra.trdeg k T < ((2 * f.π.a : ℕ) : Cardinal)) :
    ∃ C₁ : ℕ, ∀ r : Coordinates.Prepared.Stages f C₁, r.Affine →
      ∀ d R : ℕ, 0 < d → d < R → ∃ (F : Realization.Bands) (ε : ℝ),
        0 < ε ∧ ∀ t : ℕ, 1 ≤ t → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
          Nonempty (Construction.Blueprint p r.window.toBand r.round F ε
            (2 * f.π.a) d R t δ) := by
  obtain ⟨C₁, hC⟩ := design c oai ci o b f l ha hT
  refine ⟨C₁, fun r hr d R hd hR => ?_⟩
  obtain ⟨F, ε, hε, hv⟩ := hC r hr d R hd hR
  refine ⟨F, ε, hε, fun t ht δ hδ hδ' => ?_⟩
  obtain ⟨v, hs⟩ := hv t ht δ hδ hδ'
  exact ⟨hs.blueprint⟩

end SectionConjecture.LogBound.Counterexample
