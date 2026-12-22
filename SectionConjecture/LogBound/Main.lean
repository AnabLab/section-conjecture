import SectionConjecture.Inputs.OpenAI
import SectionConjecture.LogBound.Height.Estimates
import SectionConjecture.LogBound.Projection.Spread
import SectionConjecture.LogBound.Realization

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

/-- Proposition 11.1 (`prop:kummer2`), combining the finite projection
selection, fixed-field theorems, and the two terms of (11.2). -/
theorem Coordinates.Prepared.kummer_candidates {c : x.Coordinates}
    {n : ℕ} {u : Fin n → PadicAlgCl p} (d : c.Prepared u) (ci : ClassicalInputs) :
    d.Candidates :=
  d.candidates_of_heights ci.logarithm.integral ci.logarithm.semisimple
    ci.logarithm.commutant ci.logarithm.scalar
    (LogBound.Projection.forms ci.logarithm.integral p) (d.heights ci)

/-- Proposition 11.1 (`prop:kummer2`), from the three input estimates. -/
theorem Coordinates.Prepared.kummer_choices {c : x.Coordinates}
    {n : ℕ} {u : Fin n → PadicAlgCl p} (d : c.Prepared u) (ci : ClassicalInputs) :
    d.Choices :=
  (d.kummer_candidates ci).bounds.choices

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

theorem supply (ci : ClassicalInputs) : Supply c := by
  intro n u
  obtain ⟨d⟩ := c.prepare u
  obtain ⟨f⟩ := (d.kummer_choices ci).fix
  exact ⟨d, f, f.dimension, f.projected_small⟩

/-- Use the §11 supply on the initial coordinates of §10. The
remaining realization problem is `systems`. The passage from
this data to (17.3) uses one law per request and the same common
geometric calculation for all requests. -/
theorem construction (oai : OpenAIInputs) (ci : ClassicalInputs) (hs : Supply c) :
    ∃ a₀ : ℕ, m ≤ a₀ ∧ ∃ η₀ : ℝ, 0 < η₀ ∧
      ∀ d R : ℕ, 0 < d → d < R → Flags.Construction (2 * a₀) d R η₀ := by
  obtain ⟨n, u, ready⟩ := systems c oai ci
  obtain ⟨b, f, hm, small⟩ := hs n u
  obtain ⟨η₀, hη, h⟩ := ready b f hm small
  refine ⟨f.π.a, hm, η₀, hη, fun d R hd hR => ?_⟩
  obtain ⟨C, hc, build⟩ := h d R hd hR
  exact Flags.construction_of_systems hη hc build

/-- From the construction before reading the flags to the hypotheses
of Theorem 17.4 (`thm:short`). In particular the positive lower
bound for active length precedes the choices of d and R. -/
theorem afterProjection (oai : OpenAIInputs) (ci : ClassicalInputs) (hs : Supply c) :
    ∃ a₀ : ℕ, m ≤ a₀ ∧ ∃ η₀ : ℝ, 0 < η₀ ∧
      ∀ d R : ℕ, 0 < d → d < R → Families (2 * a₀) d R η₀ := by
  obtain ⟨a₀, ha, η₀, hη, hc⟩ := construction c oai ci hs
  have hh : 0 < 2 * a₀ := Nat.mul_pos (by decide) (x.positive.trans_le ha)
  exact ⟨a₀, ha, η₀, hη, fun d R hd hdR => (hc d R hd hdR).families hh⟩

theorem families (x : Counterexample G U m y) (oai : OpenAIInputs) (ci : ClassicalInputs) :
    ∃ a₀ : ℕ, m ≤ a₀ ∧ ∃ η₀ : ℝ, 0 < η₀ ∧
      ∀ d R : ℕ, 0 < d → d < R → Families (2 * a₀) d R η₀ := by
  obtain ⟨c⟩ := x.coordinates_exist
  exact afterProjection c oai ci (supply c ci)

end Counterexample

theorem Counterexample.impossible (x : Counterexample G U m y) (oai : OpenAIInputs) (ci : ClassicalInputs) :
    False := by
  obtain ⟨a₀, ha, η₀, hη, hf⟩ := x.families oai ci
  exact no_families (Nat.mul_pos (by decide) (x.positive.trans_le ha)) hη hf

end LogBound

/-- Theorem 1.2 (`thm:as6`). Depends on the unfinished construction
of projections, the estimates (11.2), and `Counterexample.construction`. -/
theorem logBound (oai : OpenAIInputs) (ci : ClassicalInputs) : LogBound := by
  intro k _ _ _ _ G U m hU hu p _ hp _ y hy C f hf O z hz
  by_contra! h
  exact LogBound.Counterexample.impossible
    ⟨hU, hu, hp, hy, C, f, hf, O, z, hz, h⟩ oai ci

end SectionConjecture
