import SectionConjecture.LogBound.FullRows.Bound
import SectionConjecture.LogBound.PriceRows.Block

/-!
# A block of full rows as one `PriceRows.Suite`

trchoice.tex §23.1, item 4, and the Addendum (l.262): each full row (22.3) at a mark is one [S]
test. The marks of one block share the number field, the embedding, the variables with their
root orders, the budget, the depths, the size `N` and the normalisation `Z`
(`PriceRows.Suite`). Each mark has its own programs, port layout, flags, gates, projections,
sign and column scores (`Mark`).

The row budget `rowBudget u v s t` of one mark depends on the mark through the offset
`2 log #Rows` at the infinite place. The block budget `blockBudget s t R` uses one bound `R` on
the number of stacked row blocks of all the marks, and has the same `pit`.

* `Mark.Bounded`: the hypotheses of `row_testBound` for one mark, and `#Rows ≤ R`.
* `Mark.Bounded.testBound`: the test of the mark satisfies `TestBound` for the block budget.
* `suite`: the `PriceRows.Suite` of a block of bounded marks.
-/

namespace SectionConjecture.LogBound.FullRows

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open Schanuel.Presentation Schanuel.Pairing Pivot Matrix
open scoped Classical

variable {L : Type} [Fintype L] {K : Type} [Field K] [NumberField K] {e : L → ℕ+}

/-- The budget of a block of full rows: the row budget, with one bound `R` on the number of
stacked row blocks. -/
abbrev blockBudget (s t : GrowthBudget K e) (R : ℕ) : GrowthBudget K e :=
  ((t.dilate 2).merge (s.dilate 5)).puff (2 * Real.log R)

/-- The `pit` of the block budget. -/
theorem pit_blockBudget (s t : GrowthBudget K e) (R : ℕ) (S : L → ℝ) :
    (blockBudget s t R).pit S = 2 * t.pit S + 5 * s.pit S := by
  simp [blockBudget]

omit [Fintype L] in
/-- A row with at most `R` stacked row blocks has a smaller budget than the block. -/
theorem rowBudget_le_blockBudget {α : Type} {u v : Term α} (s t : GrowthBudget K e) {R : ℕ}
    (hR : Fintype.card (Rows u v) ≤ R) : rowBudget u v s t ≤ blockBudget s t R := by
  refine GrowthBudget.puff_mono le_rfl (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  exact Real.log_le_log (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_le.mpr hR)

variable (L K) in
/-- One mark of a block: the full row (22.3) of two programs, with its port layout, flags,
leaf gates, last gates, projections, sign and column scores. -/
structure Mark where
  /-- The port layout of the modem. -/
  M : PortLayout
  /-- The atoms of the two programs. -/
  α : Type
  /-- The first program. -/
  u : Term α
  /-- The second program. -/
  v : Term α
  /-- The leaf gate of each atom. -/
  gate : α → (Block M L K)ˣ
  /-- The last gate on the first output. -/
  L₁ : (Block M L K)ˣ
  /-- The last gate on the second output. -/
  L₂ : (Block M L K)ˣ
  /-- The projection `Q Π₂` of the shear. -/
  qProj : Block M L K
  /-- The first fill `Π_{1,>}`. -/
  fill₁ : Block M L K
  /-- The second fill `Π₂ + Π_{2,>}`. -/
  fill₂ : Block M L K
  /-- The sign. -/
  ε : Bool
  /-- The flags. -/
  Y : Finset ℝ
  hY : Y.Nonempty
  /-- The column scores: the leaf shifts and the two fills. -/
  score : Cols u v ⊕ Fills → ℝ

namespace Mark

variable (m : Mark L K)

/-- The test of the full row of the mark. -/
def test : VolumeComparison.Test m.M m.Y (Rows m.u m.v) (Cols m.u m.v ⊕ Fills) L K :=
  row m.u m.v m.gate m.L₁ m.L₂ m.qProj m.fill₁ m.fill₂ m.ε m.hY m.score

/-- The hypotheses of `row_testBound` for the mark at the level `d` with size `N`, and the
bound `R` on its number of stacked row blocks. -/
structure Bounded (d : Level) (N : ℝ) (S : L → ℝ) (s t : GrowthBudget K e) (R : ℕ) : Prop where
  gate : ∀ a, s.Carries (m.gate a)
  L₁ : s.Carries m.L₁
  L₂ : s.Carries m.L₂
  qProj : s.Full m.qProj
  fill₁ : s.Full m.fill₁
  fill₂ : s.Full m.fill₂
  rat : ∀ x ∈ ratEntries m.u m.v, ∀ w (σ : K →+* Arith.completedAt w),
    ‖σ (algebraMap ℚ K x)‖ ≤ Real.exp (t.b w σ)
  one : 1 ≤ N
  cols : (Fintype.card (Cols m.u m.v) : ℝ) + 2 ≤ N
  flags : (m.Y.card : ℝ) ≤ N
  rad : m.M.rad ≤ (d.lam * d.k) * N
  flag_rad : ∀ y ∈ m.Y, |y| ≤ (d.lam * d.k) * N
  dim : d.lam ^ 2 * Real.log (Fintype.card m.M.port) ≤ (d.R / d.k) ^ 2 * N
  scores : ∀ c, |m.score c| ≤ d.R * N
  depth : ∀ j, 0 < S j
  pit : d.lam * (2 * t.pit S + 5 * s.pit S) ≤ d.R * N
  rows : Fintype.card (Rows m.u m.v) ≤ R

variable {m} {d : Level} {N : ℝ} {S : L → ℝ} {s t : GrowthBudget K e} {R : ℕ}

/-- **The test of a bounded mark in the [S] format, for the block budget.** -/
theorem Bounded.testBound (h : m.Bounded d N S s t R) :
    m.test.TestBound d N S (blockBudget s t R) :=
  have H := row_testBound d N s t m.gate m.L₁ m.L₂ m.qProj m.fill₁ m.fill₂ m.ε m.hY m.score
    h.gate h.L₁ h.L₂ h.qProj h.fill₁ h.fill₂ h.rat h.one h.cols h.flags h.rad h.flag_rad h.dim
    h.scores h.depth h.pit
  { H with
    pit := by rw [pit_blockBudget]; exact h.pit
    full := fun i c => (H.full i c).up (rowBudget_le_blockBudget s t h.rows) }

end Mark

/-- **A block of full rows as one `PriceRows.Suite`.** The marks share the number field `K`
with its embedding `ι`, the variables `L` with root orders `e`, the depths `S`, the size `N`,
the normalisation `Z` and the block budget; each mark is bounded at the level of the block. -/
def suite {k : ℝ} (hk : 2 ≤ k) (b j : ℕ) (ι : K →+* qbar) (S : L → ℝ) (N Z : ℝ) (one : 1 ≤ Z)
    (s t : GrowthBudget K e) (R : ℕ) {n : ℕ} (pos : 0 < n) (m : Fin n → Mark L K)
    (hm : ∀ a, (m a).Bounded (PriceRows.units hk b j) N S s t R) : PriceRows.Suite hk b j where
  K := K
  ι := ι
  J := L
  e := e
  s := blockBudget s t R
  S := S
  N := N
  Z := Z
  one := one
  n := n
  pos := pos
  M a := (m a).M
  Y a := (m a).Y
  Q a := Rows (m a).u (m a).v
  C a := Cols (m a).u (m a).v ⊕ Fills
  T a := (m a).test
  bounded a := (hm a).testBound

end

end SectionConjecture.LogBound.FullRows
