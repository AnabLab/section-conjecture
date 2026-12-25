import SectionConjecture.Inputs.Classical
import SectionConjecture.Inputs.OpenAI
import SectionConjecture.LogBound.Extension.Choice
import SectionConjecture.LogBound.Fibres.Window
import SectionConjecture.LogBound.JointInputs.Assembly
import SectionConjecture.LogBound.RowAssembly.Arrival
import SectionConjecture.LogBound.TorusSelection.Covered

/-!
# The marked lists and their simultaneous geometric realization

The choices here are on actual arithmetic packets. The grid
construction itself is independent of these choices.
-/

open SAV

namespace SectionConjecture.LogBound.Counterexample

open AV

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
  {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y}

/-- **Large, needs further decomposition.** Sections 12–14,
17–23, Theorem 19.1 (`thm:pair5`), addendum Statement 9
(`st:191`), Propositions 15–16, Appendices A–C and errata A-1 and A-3.

* Specify the lists of §23.8 on marked points as in
  `RowAssembly.arrival`. Supply the individual row tests and
  their caps for (23.1)–(23.3) before thinning the clouds.
* For each resulting schedule, specify the thermal sequence,
  scalar tests and field locations on the supplied marked grid.
  Only after the common amplitude is given, construct the
  registers, lifts and tables of Lemma 17.1 (`lem:table`).
* For the short registers, realize the two factors at the
  charged addresses on each eligible replica. On every sequence
  with converging centres and the uniform leakage bound, supply
  the two estimates for those same charts. Pay the sum of the
  two boundary errors. The lift, window and marking can vary.

The grid construction, conditioning, field estimates, choice
of a subsequence and assembly of the product bound in (21.1)
are separate. -/
theorem jointInputs (c : x.Coordinates) (oai : OpenAIInputs) (ci : ClassicalInputs)
    (o : x.Original) (b : c.Prepared o.I.u) (f : b.Fixed)
    (l : o.Charts f.π.toProjector) (ha : m ≤ f.π.a)
    (hT : ∀ (T : IntermediateField k (PadicAlgCl p)) (extra : Fin f.π.a → PadicAlgCl p),
      (∀ v ∈ T, IsAlgebraic (IntermediateField.adjoin
        (IntermediateField.adjoin k (Set.range c.tuple)) (Set.range extra)) v) →
        Algebra.trdeg k T < ((2 * f.π.a : ℕ) : Cardinal)) :
    ∃ C₁ : ℕ, ∀ r : Coordinates.Prepared.Stages f C₁, ∀ hr : r.Affine,
      ∀ d R : ℕ, 0 < d → d < R → ∃ (F : Realization.Bands) (ε : ℝ),
        0 < ε ∧ ∀ t : ℕ, 1 ≤ t → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
          JointInputs.Inputs l hr F ε d R t δ := by
  obtain ⟨e⟩ := TorusSelection.setup l
  exact TorusSelection.inputs_of_covered e ha

end SectionConjecture.LogBound.Counterexample
