import SectionConjecture.LogBound.FullRows.Suite
import SectionConjecture.LogBound.FullRows.Constant
import SectionConjecture.LogBound.FullRows.ColumnScores
import SectionConjecture.LogBound.FullRows.Scalar

/-!
# The marked full row

trmean.tex §`sec:compile5` and `eq:sign5`; flagpivot.tex l.55–58. For one comparison fix a
marking `γ` and a window `i`. The instruction of `lem:compile5` is a finite expression in joins,
meets and shifts of gated copies of one product `G_b` of identity wires. It is the same
instruction on the entire family of markings. Its atoms are

* `point`: the copy gated by the leaf gate of the marking (the Fourier conjugate of the sampled
  operator, `leafGate`);
* `ref`: the reference, gated by the template permutation;
* `base`: the product `G_b` itself, with gate `1`.

The last gates are `L_e = D_e J_e b_{e,γ}` (`lastGate`). Both operands use the same layout and
the same window, so `Q` is the identity on the present. Then `Q Π₂`, `Π_{1,>}` and
`Π₂ + Π_{2,>}` are the `0/1` projections of the present ports, of the future ports and of both
(`proj_union`). The column scores are `canonicalScore q C`.

The layout `M` is a parameter. In the reduction it is the pre-flag modem
`(F.wire i).gen.portLayout` of the readings' wire product, the same unreindexed product on both
sides. The leaf gates act on its ports through an identification of `Pump.Hub n d X × A` with
`M.port`, and the permutations stay in the gates (trmean.tex l.74–87).

* `Atom`, `atomGate`: the atoms and their gates.
* `marked`: the mark.
* `marked_bounded`: the mark is bounded for every budget `s` carrying the point gate and the two
  last gates, with the scalar budget of the instruction, given the numerical conditions at the
  level. The reference permutation and the projections have every budget.
-/

namespace SectionConjecture.LogBound.FullRows

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open Schanuel.Presentation Schanuel.Pairing Pivot
open scoped Classical

/-- The atoms of the instruction of `lem:compile5`. -/
inductive Atom
  /-- The copy gated by the leaf gate of the marking. -/
  | point
  /-- The reference, gated by the template permutation. -/
  | ref
  /-- The product of identity wires, ungated. -/
  | base

variable {L : Type} [Fintype L] {K : Type} [Field K] [NumberField K] {e : L → ℕ+}
  {M : PortLayout}

/-- The gates of the atoms. -/
def atomGate (point ref : (Block M L K)ˣ) : Atom → (Block M L K)ˣ
  | .point => point
  | .ref => ref
  | .base => 1

omit [Fintype L] [NumberField K] in
/-- The projections of two disjoint sets of ports add up to the projection of their union:
`Π₂ + Π_{2,>}`. -/
theorem proj_union {S T : Set M.port} (h : Disjoint S T) :
    proj (Puiseux L K) (S ∪ T) = proj (Puiseux L K) S + proj (Puiseux L K) T := by
  ext x y
  simp only [proj, Matrix.add_apply, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    by_cases hS : x ∈ S
    · simp [hS, Set.disjoint_left.mp h hS]
    · by_cases hT : x ∈ T <;> simp [hS, hT]
  · simp [hxy]

variable (M) in
/-- **The marked full row** for the instruction `u, v`, the point gate of the marking, the
template permutation `τ`, the last gates, the present and future ports of the window, the sign,
the flags, the threshold `q` and the upper bound `C`. -/
def marked (u v : Term Atom) (point : (Block M L K)ˣ) (τ : Equiv.Perm M.port)
    (L₁ L₂ : (Block M L K)ˣ) (present future : Set M.port) (ε : Bool) (Y : Finset ℝ)
    (hY : Y.Nonempty) (q C : ℝ) : Mark L K where
  M := M
  α := Atom
  u := u
  v := v
  gate := atomGate point (glPerm (Puiseux L K) τ)
  L₁ := L₁
  L₂ := L₂
  qProj := proj (Puiseux L K) present
  fill₁ := proj (Puiseux L K) future
  fill₂ := proj (Puiseux L K) (present ∪ future)
  ε := ε
  Y := Y
  hY := hY
  score := canonicalScore u v q C

/-- The scalar budget has no pole, so its `pit` is zero. -/
theorem pit_scalarBudget (S : Finset K) (D : L → ℝ) : (scalarBudget e S).pit D = 0 :=
  depth_zero_right _ _

/-- **The marked full row is bounded.** For a budget `s` carrying the point gate and the two
last gates, with the scalar budget of the instruction, the mark satisfies the hypotheses of
`row_testBound` at the level `d` with size `N`, given the numerical conditions there. -/
theorem marked_bounded {d : Level} {N : ℝ} {S : L → ℝ} {s : GrowthBudget K e} {R : ℕ}
    {u v : Term Atom} {point : (Block M L K)ˣ} {τ : Equiv.Perm M.port} {L₁ L₂ : (Block M L K)ˣ}
    {present future : Set M.port} {ε : Bool} {Y : Finset ℝ} {hY : Y.Nonempty} {q C : ℝ}
    (hpoint : s.Carries point) (hL₁ : s.Carries L₁) (hL₂ : s.Carries L₂)
    (one : 1 ≤ N) (cols : (Fintype.card (Cols u v) : ℝ) + 2 ≤ N) (flags : (Y.card : ℝ) ≤ N)
    (rad : M.rad ≤ (d.lam * d.k) * N) (flag_rad : ∀ y ∈ Y, |y| ≤ (d.lam * d.k) * N)
    (dim : d.lam ^ 2 * Real.log (Fintype.card M.port) ≤ (d.R / d.k) ^ 2 * N)
    (scores : ∀ c, |canonicalScore u v q C c| ≤ d.R * N) (depth : ∀ j, 0 < S j)
    (pit : d.lam * (5 * s.pit S) ≤ d.R * N) (rows : Fintype.card (Rows u v) ≤ R) :
    (marked M u v point τ L₁ L₂ present future ε Y hY q C).Bounded d N S s
      (rowScalarBudget K e u v) R where
  gate a := by
    cases a
    exacts [hpoint, s.carries_glPerm τ, s.carries_one]
  L₁ := hL₁
  L₂ := hL₂
  qProj := full_proj present
  fill₁ := full_proj future
  fill₂ := full_proj (present ∪ future)
  rat := rat_rowScalarBudget e u v
  one := one
  cols := cols
  flags := flags
  rad := rad
  flag_rad := flag_rad
  dim := dim
  scores := scores
  depth := depth
  pit := by
    rw [rowScalarBudget, pit_scalarBudget, mul_zero, zero_add]
    exact pit
  rows := rows

end

end SectionConjecture.LogBound.FullRows
