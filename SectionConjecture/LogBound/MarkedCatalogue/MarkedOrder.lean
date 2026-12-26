import SectionConjecture.LogBound.MarkedCatalogue.WindowCopies
import SectionConjecture.LogBound.BoundaryCosts.Charts

/-!
# Matching copied chart groups with copied arithmetic lists

Proof-PrescribedRows §§8–9 and Proof-NativePanel §4. The chart
order is fixed before the rotation. It can use its own numbering
of the copies. At a chosen phase the matching of the two original
lists then induces a matching of the longer lists, preserving both
the marking and the window within it.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open Volume Flags

namespace WindowCopies

variable {N n m : ℕ} (c : WindowCopies N n) (b : WindowCopies N m)

theorem count_eq (e : Fin n ≃ Fin m) : c.count = b.count := by
  have h := Fintype.card_congr c.order
  have g := Fintype.card_congr b.order
  have he : n = m := by simpa using Fintype.card_congr e
  simp only [Fintype.card_prod, Fintype.card_fin, ← he] at h g
  have hn := Nat.zero_lt_of_lt (c.order ⟨0, c.pos⟩).1.isLt
  exact Nat.eq_of_mul_eq_mul_left hn (h.symm.trans g)

/-- Match the two copy numbers after matching the original positions. -/
def matching (e : Fin n ≃ Fin m) : Equiv.Perm (Fin N) :=
  (c.order.trans (e.prodCongr (finCongr (c.count_eq b e)))).trans b.order.symm

@[simp] theorem index_matching (e : Fin n ≃ Fin m) (i : Fin N) :
    b.index (c.matching b e i) = e (c.index i) := by
  simp [index, matching]

/-- Repeat the original local spaces, endpoints and divisor at
the arithmetic positions, without changing any price. -/
def operands (op : Operands n) : Operands N where
  pos := c.pos
  R := op.R
  positive := op.positive
  X i := op.X (c.index i)
  lattice i := op.lattice (c.index i)
  book i := op.book (c.index i)
  metric i := op.metric (c.index i)
  priced i := op.priced (c.index i)
  x i := op.x (c.index i)
  y i := op.y (c.index i)

end WindowCopies

namespace ProductDisks.Grouped

open OAI.NumberTheory.Transcendence PeriodBounds

local instance : InterpolationSystem := Construction.recovery.sky

variable {r : Construction.Regime} {k : ℝ} {d N n : ℕ} (q : Grouped r k d) (b : WindowCopies N q.n)

/-- Forget the copy number in the longer group of markings. -/
def original (j : Fin (q.pad b).m) : Fin q.m := (finProdFinEquiv.symm j).2

/-- The analytic choice of copy order can be made before the
bijection e to the arithmetic programs is known. -/
theorem matching_order (c : WindowCopies N n) (e : Fin n ≃ Fin q.n) (i : Fin N) :
    (q.original b ((q.pad b).order (c.matching b e i)).1,
      ((q.pad b).order (c.matching b e i)).2) = q.order (e (c.index i)) := by
  rw [← c.index_matching b e i]
  generalize c.matching b e i = l
  have h := finProdFinEquiv.symm_apply_apply ((b.order l).2, (q.order (b.index l)).1)
  exact Prod.ext (congrArg Prod.snd h) rfl

/-- The sum of a cost on markings grows by exactly the number
of copies, as does the number of markings. -/
theorem sum_original (f : Fin q.m → ℝ) :
    ∑ j, f (q.original b j) = (b.count : ℝ) * ∑ j, f j := by
  let v : Fin (q.pad b).m ≃ Fin b.count × Fin q.m := finProdFinEquiv.symm
  refine (Equiv.sum_comp v (fun z => f z.2)).trans ?_
  rw [Fintype.sum_prod_type]
  simp

theorem sum_original_le (f : Fin q.m → ℝ) {C : ℝ} (h : ∑ j, f j ≤ q.m * C) :
    ∑ j, f (q.original b j) ≤ (q.pad b).m * C := by
  rw [q.sum_original, show (q.pad b).m = b.count * q.m from rfl, Nat.cast_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by positivity)

open scoped Classical in
/-- Every lift acquires exactly the same number of copies of each
of its markings, independently of the number of windows. -/
theorem card_original {Γ : Type} (lift : Fin q.m → Γ) (γ : Γ) :
    (Finset.univ.filter (fun j => lift (q.original b j) = γ)).card =
      b.count * (Finset.univ.filter (lift · = γ)).card := by
  let v : Fin (q.pad b).m ≃ Fin b.count × Fin q.m := finProdFinEquiv.symm
  calc
    _ = ((Finset.univ : Finset (Fin b.count)) ×ˢ (Finset.univ.filter (lift · = γ))).card :=
      Finset.card_equiv v
        fun j => by
          rw [Finset.mem_filter, Finset.mem_product, Finset.mem_filter]
          simp only [Finset.mem_univ, true_and]
          rfl
    _ = _ := by simp

/-- The same chart payment serves each of its copies. -/
theorem paid_pad {ε : ℝ} (h : ∀ j, BoundaryCosts.Cost.Paid (q.v j) ε) :
    ∀ j, BoundaryCosts.Cost.Paid ((q.pad b).v j) ε :=
  fun j => h (q.original b j)

end ProductDisks.Grouped
end
end SectionConjecture.LogBound
