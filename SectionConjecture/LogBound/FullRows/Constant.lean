import SectionConjecture.LogBound.FullRows.Combine

/-!
# Permutations and window projections in the full rows

In the full rows (22.3) the gates also contain fixed combinatorial matrices: the permutation
`b_{e,γ}` to the nominated coordinates in the last gates (trmean.tex l.22–31), the template
permutations absorbed in the leaf gates, and the permutation `Q` identifying the present
registers (flagpivot.tex l.55–58). The windows `I_i` enter only through the projections `Q Π₂`,
`Π_{1,>}` and `Π₂ + Π_{2,>}` (trwindow.tex, trmean.tex), which are `0/1` diagonal matrices.

* `Stored.perm`: a permutation of the ports is stored over every number field for every budget.
* `proj`, `opNorm_proj`, `full_proj`: the `0/1` diagonal matrix of a set of ports has operator
  norm at most one at every place, so it has every budget.
-/

namespace SectionConjecture.LogBound.FullRows

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux Arith
open scoped Matrix.Norms.L2Operator

variable {J K X : Type} [Field K] [NumberField K] [Fintype J] [Fintype X] [DecidableEq X]
  {e : J → ℕ+} {φ : K →+* qbar} {s : GrowthBudget K e}

omit [NumberField K] [Fintype J] in
/-- Carrying along `φ` fixes permutation matrices. -/
theorem upU_glPerm (d : Equiv.Perm X) :
    upU φ (glPerm (Puiseux J K) d) = glPerm (Puiseux J qbar) d :=
  Units.ext (by rw [upU_val, glPerm_val, glPerm_val]; exact d.pmat_map (up φ))

/-- A permutation of the ports is stored for every budget. -/
theorem Stored.perm (d : Equiv.Perm X) : Stored φ s (glPerm (Puiseux J qbar) d) := by
  rw [← upU_glPerm (φ := φ)]
  exact Stored.of_carries (s.carries_glPerm d)

/-- The `0/1` diagonal matrix of a set `S` of ports. -/
def proj (R : Type*) [Zero R] [One R] (S : Set X) [DecidablePred (· ∈ S)] : Matrix X X R :=
  Matrix.diagonal fun x => if x ∈ S then 1 else 0

omit [Fintype X] in
theorem proj_map {R R' : Type*} [Semiring R] [Semiring R'] (f : R →+* R') (S : Set X)
    [DecidablePred (· ∈ S)] : (proj R S).map f = proj R' S := by
  ext x y
  simp only [proj, Matrix.map_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

/-- A `0/1` diagonal matrix has operator norm at most one at every place. -/
theorem opNorm_proj (v : Option Nat.Primes) (S : Set X) [DecidablePred (· ∈ S)] :
    opNorm v (proj (completedAt v) S) ≤ 1 := by
  cases v with
  | none =>
    rw [opNorm_none]
    unfold proj
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun x => ?_
    split_ifs <;> simp
  | some p =>
    refine opNorm_some_le _ _ (by simp) zero_le_one fun x y => ?_
    simp only [proj, Matrix.diagonal_apply]
    split_ifs <;> simp

/-- A `0/1` diagonal matrix has every budget. -/
theorem full_proj (S : Set X) [DecidablePred (· ∈ S)] : s.Full (proj (Puiseux J K) S) := by
  rw [← proj_map HahnSeries.C]
  refine GrowthBudget.full_C (s := s) fun v σ => ?_
  rw [proj_map]
  exact (opNorm_proj v S).trans (Real.one_le_exp (s.b_nonneg v σ))

end
end SectionConjecture.LogBound.FullRows
