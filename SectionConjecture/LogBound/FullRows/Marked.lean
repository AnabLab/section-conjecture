import SectionConjecture.LogBound.FullRows.Suite
import SectionConjecture.LogBound.FullRows.Constant
import SectionConjecture.LogBound.FullRows.ColumnScores
import SectionConjecture.LogBound.FullRows.Scalar

/-!
# The marked full row

trmean.tex §`sec:compile5` and `eq:sign5`; flagpivot.tex l.55–58. For one comparison fix a
marking `γ` and a window `i`. The instruction of `lem:compile5` is a finite expression in joins,
meets and shifts of gated copies of one product `G_b` of identity wires. It is the same
instruction on the entire family of markings. Its atoms carry fixed finite placement and tree
addresses, with no frequency, marking or window in them (oai-miner, from PlacementMean/Double.lean
and addendum l.1213–1221):

* `point i`: a copy gated by the leaf gate of the marking after the preparation permutation of
  the address `i` (`V P_i`; `Stored.mul_perm`);
* `ref j`: the reference, gated by its own preparation permutation at the address `j`;
* `base`: the product `G_b` itself, with gate `1`.

The last gates are `L_e = D_e J_e b_{e,γ}` (`lastGate`). The present permutation `Q` is
absorbed into a frequency-independent last permutation, the same over all windows of the program
(flagpivot.tex l.56–99, trmean.tex l.77–88), so in the row `Q` is the identity on the present. Then `Q Π₂`, `Π_{1,>}` and
`Π₂ + Π_{2,>}` are the `0/1` projections of the present ports, of the future ports and of both
(`proj_union`). The column scores are `canonicalScore q C₁ C₂`.

The layout `M` is a parameter. In the reduction it is the pre-flag modem
`(F.wire i).gen.portLayout` of the readings' wire product, the same unreindexed product on both
sides. The leaf gates act on its ports through an identification of `Pump.Hub n d X × A` with
`M.port`, and the permutations stay in the gates (trmean.tex l.74–87).

* `Atom`, `atomGate`: the atoms and their gates; `Stored.mul_perm`: a preparation permutation
  on the right keeps the budget.
* `marked`: the mark.
* `marked_bounded`: the mark is bounded for every budget `s` carrying the point gates and the two
  last gates, with the scalar budget of the instruction, given the numerical conditions at the
  level. The reference permutation and the projections have every budget.
* `absoluteM_proj`, `absoluteM_pmat`, `absoluteM_atomGate`: the projections, the references and
  the base converge everywhere, so the atom gates and their inverses converge wherever the point
  gates do (the convergence hypotheses of `minus_eq_limit_of_absolute` at a receiver).
-/

namespace SectionConjecture.LogBound.FullRows

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open Schanuel.Presentation Schanuel.Pairing Pivot
open scoped Classical

/-- The atoms of the instruction of `lem:compile5`, with the placement and tree addresses `I`
of the gated copies and `J` of the references. -/
inductive Atom (I J : Type)
  /-- A copy gated by the leaf gate of the marking, after a preparation permutation. -/
  | point (i : I)
  /-- The reference, gated by its preparation permutation. -/
  | ref (j : J)
  /-- The product of identity wires, ungated. -/
  | base

variable {L : Type} [Fintype L] {K : Type} [Field K] [NumberField K] {e : L → ℕ+}
  {M : PortLayout}

variable {I J : Type}

/-- The gates of the atoms. -/
def atomGate (point : I → (Block M L K)ˣ) (ref : J → (Block M L K)ˣ) : Atom I J → (Block M L K)ˣ
  | .point i => point i
  | .ref j => ref j
  | .base => 1

/-- **A preparation permutation acting before a stored gate keeps its budget**: `V P` is stored
for the budget of `V`. -/
theorem Stored.mul_perm {J' X : Type} [Fintype J'] [Fintype X] [DecidableEq X] {e' : J' → ℕ+}
    {φ : K →+* qbar} {s : GrowthBudget K e'} {g : Air J' qbar X} (h : Stored φ s g)
    (P : Equiv.Perm X) : Stored φ s (g * glPerm (Puiseux J' qbar) P) := by
  have := h.mul (Stored.perm (s := 0) P)
  rwa [GrowthBudget.merge_zero] at this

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
/-- **The marked full row** for the instruction `u, v`, the point gates of the marking at the
placement addresses, the preparation permutations `τ` of the references, the last gates, the present and future ports of the window, the sign,
the flags, the threshold `q` and the upper bounds `C₁`, `C₂` of the two fills. -/
def marked (u v : Term (Atom I J)) (point : I → (Block M L K)ˣ) (τ : J → Equiv.Perm M.port)
    (L₁ L₂ : (Block M L K)ˣ) (present future : Set M.port) (ε : Bool) (Y : Finset ℝ)
    (hY : Y.Nonempty) (q C₁ C₂ : ℝ) : Mark L K where
  M := M
  α := Atom I J
  u := u
  v := v
  gate := atomGate point fun j => glPerm (Puiseux L K) (τ j)
  L₁ := L₁
  L₂ := L₂
  qProj := proj (Puiseux L K) present
  fill₁ := proj (Puiseux L K) future
  fill₂ := proj (Puiseux L K) (present ∪ future)
  ε := ε
  Y := Y
  hY := hY
  score := canonicalScore u v q C₁ C₂

/-- The scalar budget has no pole, so its `pit` is zero. -/
theorem pit_scalarBudget (S : Finset K) (D : L → ℝ) : (scalarBudget e S).pit D = 0 :=
  depth_zero_right _ _

/-- **The marked full row is bounded.** For a budget `s` carrying the point gates and the two
last gates, with the scalar budget of the instruction, the mark satisfies the hypotheses of
`row_testBound` at the level `d` with size `N`, given the numerical conditions there. -/
theorem marked_bounded {d : Level} {N : ℝ} {S : L → ℝ} {s : GrowthBudget K e} {R : ℕ}
    {u v : Term (Atom I J)} {point : I → (Block M L K)ˣ} {τ : J → Equiv.Perm M.port}
    {L₁ L₂ : (Block M L K)ˣ}
    {present future : Set M.port} {ε : Bool} {Y : Finset ℝ} {hY : Y.Nonempty} {q C₁ C₂ : ℝ}
    (hpoint : ∀ i, s.Carries (point i)) (hL₁ : s.Carries L₁) (hL₂ : s.Carries L₂)
    (one : 1 ≤ N) (cols : (Fintype.card (Cols u v) : ℝ) + 2 ≤ N) (flags : (Y.card : ℝ) ≤ N)
    (rad : M.rad ≤ (d.lam * d.k) * N) (flag_rad : ∀ y ∈ Y, |y| ≤ (d.lam * d.k) * N)
    (dim : d.lam ^ 2 * Real.log (Fintype.card M.port) ≤ (d.R / d.k) ^ 2 * N)
    (scores : ∀ c, |canonicalScore u v q C₁ C₂ c| ≤ d.R * N) (depth : ∀ j, 0 < S j)
    (pit : d.lam * (5 * s.pit S) ≤ d.R * N) (rows : Fintype.card (Rows u v) ≤ R) :
    (marked M u v point τ L₁ L₂ present future ε Y hY q C₁ C₂).Bounded d N S s
      (rowScalarBudget K e u v) R where
  gate
    | .point i => hpoint i
    | .ref j => s.carries_glPerm (τ j)
    | .base => s.carries_one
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

section Absolute

variable {W : Type} [NormedField W] (σ : K →+* W) (z : L → W)

omit [NumberField K] in
/-- Constant series converge everywhere. -/
theorem absoluteM_map_C {X Y : Type} (N : Matrix X Y K) : AbsoluteM σ z (N.map HahnSeries.C) :=
  fun _ _ => absolute_C _

omit [NumberField K] in
/-- The `0/1` projections converge everywhere. -/
theorem absoluteM_proj (S : Set M.port) : AbsoluteM σ z (proj (Puiseux L K) S) := by
  rw [← proj_map HahnSeries.C]
  exact absoluteM_map_C σ z _

omit [NumberField K] in
/-- Permutation matrices converge everywhere. -/
theorem absoluteM_pmat (d : Equiv.Perm M.port) : AbsoluteM σ z (d.pmat (Puiseux L K)) := by
  rw [← d.pmat_map (R := K) HahnSeries.C]
  exact absoluteM_map_C σ z _

omit [NumberField K] in
/-- **The atom gates of a marked row converge wherever the point gates do**, with their inverses:
the references are permutations and the base is the identity. -/
theorem absoluteM_atomGate {point : I → (Block M L K)ˣ} (τ : J → Equiv.Perm M.port)
    (hp : ∀ i, AbsoluteM σ z (point i).val) (hp' : ∀ i, AbsoluteM σ z (point i).inv)
    (b : Atom I J) :
    AbsoluteM σ z (atomGate point (fun j => glPerm (Puiseux L K) (τ j)) b).val ∧
      AbsoluteM σ z (atomGate point (fun j => glPerm (Puiseux L K) (τ j)) b).inv := by
  cases b with
  | point i => exact ⟨hp i, hp' i⟩
  | ref j => exact ⟨absoluteM_pmat σ z (τ j), absoluteM_pmat σ z (τ j).symm⟩
  | base =>
    refine ⟨?_, ?_⟩ <;>
    · change AbsoluteM σ z (1 : Matrix M.port M.port (Puiseux L K))
      rw [← Matrix.map_one HahnSeries.C (map_zero _) (map_one _)]
      exact absoluteM_map_C σ z _

end Absolute

end

end SectionConjecture.LogBound.FullRows
