import SectionConjecture.LogBound.Kummer.Choices
import SectionConjecture.LogBound.Kummer.FieldIndex

/-!
# Subpower index on the prepared sequence in Proposition 11.1

All projections use the same bound on the degree of the full graph,
computed before the projection is chosen. Torsion is computed over
the fixed field of definition of the target.
-/

open SAV Filter TauCeti

namespace SectionConjecture.LogBound.Counterexample.Coordinates.Prepared

open Kummer Kummer.Two Approximation

attribute [local instance] completedAlgebra

noncomputable section

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {w : Counterexample G U m y} {c : w.Coordinates} {n : ℕ} {u : Fin n → PadicAlgCl p}
  (d : c.Prepared u)

/-- Exponent covering the full degree over the independent parameters. -/
def graphCost (j : ℕ) : ℕ :=
  ((d.model.centres.family.H j).log2 + 1) * Fintype.card (((c.s ⊕ c.t) ⊕ Fin n) ⊕ d.model.params)

theorem small_graphCost : d.SmallIndex d.graphCost := by
  let s := d.model.centres
  suffices h : d.SmallIndex (fun j => (s.family.H j).log2) from
    (h.add (d.smallIndex_const 1)).mul_const _
  intro ε hε
  filter_upwards [s.family.subpower (ε / 2) (half_pos hε),
    s.scales.eventually (eventually_ge_atTop 2)] with j hj hs
  have hk : (s.family.k j : ℝ) ≤ (s.scale j : ℝ) ^ 2 := by
    have h : s.family.k j ≤ s.scale j ^ 2 := by
      rw [sq]
      exact (lt_twice_dyadic _).le.trans (Nat.mul_le_mul_right _ hs)
    exact_mod_cast h
  have hb : (2 : ℝ) ^ (s.family.H j).log2 ≤ (s.family.H j : ℝ) := by
    exact_mod_cast Nat.log2_self_le (Nat.ne_of_gt (s.family.hH j))
  refine (hb.trans hj).trans ?_
  apply (Real.rpow_le_rpow (by positivity) hk (half_pos hε).le).trans
  rw [← Real.rpow_natCast_mul (by positivity), Nat.cast_ofNat, mul_div_cancel₀ _ (by norm_num)]

def projectionCost (π : Projection G p) (j : ℕ) : ℕ :=
  d.graphCost j + (Module.finrank π.F π.constants).log2 + 1

theorem small_projectionCost (π : Projection G p) : d.SmallIndex (d.projectionCost π) :=
  (d.small_graphCost.add (d.smallIndex_const _)).add (d.smallIndex_const 1)

theorem powerIndex (π : Projection G p) (j : ℕ) :
    PowerIndex (rep (absolute (K := ℂ_[p]) π.A))
      (rep (action π.A (d.arithmetic π j))) (d.projectionCost π j) := by
  let s := d.model.centres
  have := s.graph_finite π.F j
  refine PowerIndex.withConstants π.A (graph_index π.A (s.independent π.F)
    (IntermediateField.adjoin (IntermediateField.adjoin π.F (Set.range s.base))
      (Set.range (s.point j))) (t := d.graphCost j) ?_) π.constants
  unfold graphCost
  rw [pow_mul]
  exact (s.graph_degree π.F j).trans (Nat.pow_le_pow_left (Nat.lt_log2_self (n := s.family.H j)).le _)

end
end SectionConjecture.LogBound.Counterexample.Coordinates.Prepared
