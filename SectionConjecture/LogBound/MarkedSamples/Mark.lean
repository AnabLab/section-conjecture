import SectionConjecture.LogBound.MarkedSamples.Choice
import SectionConjecture.LogBound.MarkedSamples.Events

/-!
# A marking and the loss before choosing the comparison roots

Proposition 12.1 (`prop:two`). After the fixed field extension and
choice of the multiple, the same subsequence gives all the data up
to the choice of the auxiliary ring and closed point.
-/

open SAV IntermediateField Filter
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

namespace SectionConjecture.LogBound.Counterexample.Coordinates.Prepared.Stages

open AV Marking AffinePackets Fibres

noncomputable section

attribute [local instance] completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {n : ℕ} {u : Fin n → PadicAlgCl p}
  {b : c.Prepared u} {f : b.Fixed} {C₁ : ℕ} (r : Stages f C₁)
  (E : IntermediateField f.π.F ℂ_[p])

/-- Main conditioning exponent in (12.3). The chosen two level
exponents in (12.2) agree. -/
def expense : ℝ := ((2 * f.π.a : ℕ) : ℝ) * (r.window.lambda₀ + r.window.lambda₀)

/-- The marking, its charts and group action at one level. -/
structure Mark (i M : ℕ) (T : Tower) [NeZero T.n] where
  D : Generic f.π.A (r.ground E i) (2 * f.π.a) T.n
  projected : T.n • D.r = M • b.projected f.π (r.round.index i)
  translations : ∀ z : Records (2 * f.π.a) T.n, ∃ g : D.H, ∀ y, g • y = y + T.M • z
  B : D.Charts
  points : Graph.Points (r.affineGraph E i) B
  positive : 0 < (r.round.k i : ℝ)
  size : (Nat.card (Records (2 * f.π.a) T.n) : ℝ) ≤ (r.round.k i : ℝ) ^ r.expense

variable {r} [FiniteDimensional f.π.F E]

/-- This works for every sufficiently late index of the same
subsequence, without imposing any extra restriction on its packets. -/
theorem Affine.marks (ha : r.Affine)
    {M d : ℕ} (hM : 0 < M) (hd : Module.finrank f.π.F E * M ≤ 2 ^ d) :
    ∀ᶠ i in atTop, ∃ hi : (r.increase d).feasible i,
      let T := (r.increase d).tower i hi
      let _ : NeZero T.n := ⟨T.full.ne'⟩
      ∃ ρ, r.Available i ρ ∧ Nonempty (r.Mark E i M T) := by
  filter_upwards [(r.increase d).feasible_eventually, ha.available,
    r.round.increasing.tendsto_atTop.eventually_ge_atTop 1] with i hi h hk
  obtain ⟨ρ,hρ⟩ := h
  refine ⟨hi, ?_⟩
  intro T inst
  obtain ⟨D, hp, tr⟩ := r.marking E hM hd i hi
  obtain ⟨B⟩ := D.charts
  obtain ⟨P⟩ := Graph.Points.exists_for (r.affineGraph E i) B
  have hk' : (0 : ℝ) < r.round.k i := by exact_mod_cast (show 0 < r.round.k i by omega)
  exact ⟨ρ, hρ, ⟨D, hp, tr, B, P, hk', (r.increase d).records i hi hk⟩⟩

omit [FiniteDimensional f.π.F E] in
/-- The residual loss in the receiver estimate is subpower. -/
theorem Affine.loss (ha : r.Affine) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, (r.degreeFactor E i : ℝ) ≤ (r.round.k i : ℝ) ^ ε := by
  simpa only [ha.1, one_mul] using r.degreeFactor_small E ε hε

end
end SectionConjecture.LogBound.Counterexample.Coordinates.Prepared.Stages
