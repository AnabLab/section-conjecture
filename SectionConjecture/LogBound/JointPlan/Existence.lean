import SectionConjecture.Inputs.Classical
import SectionConjecture.Inputs.OpenAI
import SectionConjecture.LogBound.Extension.Choice
import SectionConjecture.LogBound.Fibres.Window
import SectionConjecture.LogBound.JointPlan.Assembly
import SectionConjecture.LogBound.GridInputs.Path
import SectionConjecture.LogBound.GridInputs.Extension
import SectionConjecture.LogBound.GridInputs.Resolution
import SectionConjecture.LogBound.JointInputs.Existence

/-!
# The simultaneous choices in the logarithm bound

Fix a single series of original observations and a single catalogue
of evaluations before thinning the clouds. Supply the geometric data
only over the resulting schedules, on the actual observations.
-/

open SAV

namespace SectionConjecture.LogBound.Counterexample

open AV

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
  {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y}

/-- Sections 12–14 and
17–23, Theorem 19.1 (`thm:pair5`), addendum Statement 9
(`st:191`), Appendices A–C and erratum A-1.

* Give the division labels, ordered columns of (23.1)–(23.3),
  initial laws with the specified working event, auxiliary kernels
  with the right local marginals, individual moments and rates
  before conditioning. Include the exceptional sets, sufficient
  preparation conditions and the catalogue
  indexed by cloud point, replica and block.
* For each schedule choose the fields before the amplitudes,
  then the lifts and registers. Provide the rectangular tests and
  integral marker maps, lower tests and probes of Lemma 17.1
  (`lem:table`) on the same weighted samples.
* For the short registers identify each charged block with a
  catalogue entry, realize the transfers on the same operands,
  and provide the disjoint slots and boundary estimates before
  rotation for (21.1), on a further subsequence of every
  eligible subsequence with varying replica and label.

The box count and conditioning, retractions, transfer identities,
pullbacks and comparisons are handled separately. -/
theorem design (c : x.Coordinates) (oai : OpenAIInputs) (ci : ClassicalInputs)
    (o : x.Original) (b : c.Prepared o.I.u) (f : b.Fixed)
    (l : o.Charts f.π.toProjector) (ha : m ≤ f.π.a)
    (hT : ∀ (T : IntermediateField k (PadicAlgCl p)) (extra : Fin f.π.a → PadicAlgCl p),
      (∀ v ∈ T, IsAlgebraic (IntermediateField.adjoin
        (IntermediateField.adjoin k (Set.range c.tuple)) (Set.range extra)) v) →
        Algebra.trdeg k T < ((2 * f.π.a : ℕ) : Cardinal)) :
    ∃ C₁ : ℕ, ∀ r : Coordinates.Prepared.Stages f C₁, r.Affine →
      ∀ d R : ℕ, 0 < d → d < R → ∃ (F : Realization.Bands) (ε : ℝ),
        0 < ε ∧ ∀ t : ℕ, 1 ≤ t → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
          ∃ v : JointPlan.Design p r.window.toBand r.round (2 * f.π.a),
            v.Scheduled F ε d R t δ := by
  have supply := GridInputs.supply GridInputs.paths GridInputs.extend GridInputs.resolve
  obtain ⟨C₁, hC⟩ := jointInputs c oai ci o b f l ha hT
  refine ⟨C₁, fun r hr d R hd hR => ?_⟩
  obtain ⟨F, ε, hε, h⟩ := hC r hr d R hd hR
  exact ⟨F, ε, hε, fun t ht δ hδ hδ' => (h t ht δ hδ hδ').design supply⟩

end SectionConjecture.LogBound.Counterexample
