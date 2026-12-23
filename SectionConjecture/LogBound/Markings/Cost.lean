import SectionConjecture.LogBound.Markings.Full
import SectionConjecture.LogBound.Markings.Geometric
import SectionConjecture.LogBound.Kummer.GraphIndex

/-!
# The degree factor in (12.3)

The loss from the arithmetic ground field and the unmarked model is
subpower in the rounded scale. The field of constants of the marked
model can grow faster. Its degree is accounted for exactly.
-/

open SAV IntermediateField Filter Module

namespace SectionConjecture.LogBound.Counterexample.Coordinates.Prepared.Stages

open AV Marking

noncomputable section

attribute [local instance] completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {n : ℕ} {u : Fin n → PadicAlgCl p}
  {b : c.Prepared u} {f : b.Fixed} {C₁ : ℕ} (r : Stages f C₁)
  (E : IntermediateField f.π.F ℂ_[p])

/-- E₀, with the coefficients of the fixed projection included. -/
abbrev fixedField (f : b.Fixed) (E : IntermediateField f.π.F ℂ_[p]) := E ⊔ f.π.constants

/-- Parameter field before passing to the marked field. -/
def parameters (f : b.Fixed) (E : IntermediateField f.π.F ℂ_[p]) :=
  fixedField f E ⊔ adjoin f.π.F (Set.range b.model.centres.base)

theorem ground_eq (i : ℕ) : r.ground E i =
    parameters f E ⊔ adjoin f.π.F (Set.range (b.model.centres.point (r.round.index i))) := by
  rw [ground, arithmetic, restrictScalars_adjoin_eq_sup, parameters, fixedField,
    sup_assoc, sup_assoc]

theorem le_ground (i : ℕ) : parameters f E ≤ r.ground E i := by
  rw [r.ground_eq]
  exact le_sup_left

/-- The factor d in `Marking.Component`. -/
def degreeFactor (i : ℕ) : ℕ :=
  finrank ℚ (fixedField f E) * (parameters f E).relfinrank (r.ground E i)

theorem graph_degree (i : ℕ) :
    0 < (parameters f E).relfinrank (r.ground E i) ∧
      (parameters f E).relfinrank (r.ground E i) ≤ 2 ^ b.graphCost (r.round.index i) := by
  let s := b.model.centres
  rw [r.ground_eq, Constants.degree_adjoin, parameters,
    ← restrictScalars_adjoin_eq_sup]
  have := s.graph_finite (fixedField f E) (r.round.index i)
  let T := adjoin (fixedField f E) (Set.range s.base)
  let U := adjoin T (Set.range (s.point (r.round.index i)))
  refine ⟨Module.finrank_pos (R := T) (M := U), ?_⟩
  rw [graphCost, pow_mul]
  exact (s.graph_degree (fixedField f E) (r.round.index i)).trans
    (Nat.pow_le_pow_left (Nat.lt_log2_self (n := s.family.H (r.round.index i))).le _)

/-- The hypothesis on d in `Stages.marked` holds for each positive loss,
at all sufficiently late positions, on the rounded scales. -/
theorem degreeFactor_small (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, (r.degreeFactor E i : ℝ) ≤ r.c₀ * (r.round.k i : ℝ) ^ ε := by
  let D : ℝ := finrank ℚ (fixedField f E)
  have hk := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp r.round.increasing.tendsto_atTop
  have hf := ((tendsto_rpow_atTop (half_pos hε)).comp hk).eventually_ge_atTop (D / r.c₀)
  have hg := r.round.subpower b.model.centres.scales r.window.alpha_pos
    (v := fun j => (2 : ℝ) ^ b.graphCost j) b.small_graphCost _ (half_pos hε)
  filter_upwards [hf, hg] with i hi hj
  have h₁ : D ≤ r.c₀ * (r.round.k i : ℝ) ^ (ε / 2) := by
    rw [mul_comm, ← div_le_iff₀ r.pos]
    exact hi
  have h₂ : ((parameters f E).relfinrank (r.ground E i) : ℝ) ≤
      (r.round.k i : ℝ) ^ (ε / 2) := le_trans (by exact_mod_cast (r.graph_degree E i).2) hj
  have h := mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (mul_nonneg r.pos.le (by positivity))
  rw [mul_assoc, ← Real.rpow_add_of_nonneg (by positivity) (half_pos hε).le
    (half_pos hε).le, add_halves] at h
  rw [degreeFactor, Nat.cast_mul]
  exact h

variable [FiniteDimensional f.π.F E]

/-- Actual denominator identity for every marking at index i. -/
theorem marking_degree (i : ℕ) {h N : ℕ} [NeZero N]
    {D : Generic f.π.A (r.ground E i) h N} (B : D.Charts) :
    NumberField B.constants ∧ 0 < B.geometricDegree b.model.centres.base ∧
      finrank ℚ B.constants * B.geometricDegree b.model.centres.base =
        r.degreeFactor E i * Nat.card D.H := by
  have : FiniteDimensional f.π.F (fixedField f E) := finiteDimensional_sup _ _
  have hh := b.model.centres.independent f.π.F
  have hl : fixedField f E ⊔ adjoin f.π.F (Set.range b.model.centres.base) ≤
      r.ground E i := r.le_ground E i
  obtain ⟨hf, hp⟩ := B.finite_geometric hh hl (r.graph_degree E i).1
  let : NumberField f.π.F := NumberField.of_module_finite ℚ _
  exact ⟨NumberField.of_module_finite f.π.F _, hp, B.geometric_degree hh hl⟩

end
end SectionConjecture.LogBound.Counterexample.Coordinates.Prepared.Stages
