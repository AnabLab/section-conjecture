import SectionConjecture.LogBound.SeedEstimates.VerticalPath

/-!
# Column shears along a retraced reference path

Trcal 238–246, 289–312. Use a common Betti basis for the lifted path.
An interior vertex can be on any sheet of the marked cover. Changing
to the actual sheet cancels across each edge, leaving just the inserted
columns in their original order.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.Letters

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds Transport PeriodCalibration MarkedCharts
open MovingGates.Vertical Matrix
open scoped Grid Alphabet

variable {b : TensorBand} {n : ℕ}

private theorem telescope (q : Fin (n + 1) → Token b) (r : Fin n → Token b)
    (M : Fin n → Matrix b.n b.n ℤ)
    (step : ∀ j, q j.succ * r j = leaf b (M j) * q j.castSucc) :
    q (Fin.last n) * ((List.finRange n).map r).reverse.prod =
      leaf b (∑ j, M j) * q 0 := by
  induction n with
  | zero => simp [leaf_zero, Fin.last_zero]
  | succ n ih =>
    have h := ih (fun i => q i.castSucc) (fun i => r i.castSucc)
      (fun i => M i.castSucc) (fun i => by
        simpa only [Fin.castSucc_succ] using step i.castSucc)
    simp only [List.finRange_succ_last (n := n), List.map_append, List.map_map,
      List.map_singleton, List.reverse_append, List.reverse_singleton, List.prod_append,
      List.prod_singleton, Function.comp_def, Fin.sum_univ_castSucc]
    rw [← mul_assoc, ← Fin.succ_last, step, mul_assoc, h,
      add_comm _ (M (Fin.last n)), leaf_add, mul_assoc, Fin.castSucc_zero]

/-- The columns inserted on arrival at an edge's target. -/
def columns (A : Matrix b.n b.n ℤ) (pos : b.n → Fin n) (j : Fin n) : Matrix b.n b.n ℤ :=
  ∑ i, if pos i = j then pluck false i (A.col i) else 0

theorem columns_sum (A : Matrix b.n b.n ℤ) (pos : b.n → Fin n) :
    ∑ j, columns (b := b) A pos j = A := by
  unfold columns
  rw [Finset.sum_comm]
  simp [sum_pluck]

theorem columns_at (A : Matrix b.n b.n ℤ) {pos : b.n → Fin n}
    (h : Function.Injective pos) (i : b.n) :
    columns (b := b) A pos (pos i) = pluck false i (A.col i) := by
  simp [columns, h.eq_iff]

theorem columns_skip (A : Matrix b.n b.n ℤ) {pos : b.n → Fin n}
    {j : Fin n} (h : j ∉ Set.range pos) : columns (b := b) A pos j = 0 := by
  simp [columns, show ∀ i, pos i ≠ j from fun i e => h ⟨i, e⟩]

/-- Read each row in the Betti basis at that vertex. The edge from the
sheet labelled by α to the one labelled by β acts by β α⁻¹. -/
theorem transport_columns {G : Type} [Group G] (main : G →* Equiv.Perm b.X)
    (s : Equiv.Perm b.X) (sheet : Fin (n + 1) → G) (row : Fin (n + 1) → Token b)
    (A : Matrix b.n b.n ℤ) (pos : b.n → Fin n)
    (closed : sheet (Fin.last n) = sheet 0) (first : row 0 = 1)
    (hit : ∀ j : Fin n, left b (s * (main (sheet j.succ))⁻¹) * (row j.succ)⁻¹ =
      leaf b (columns (b := b) A pos j) * left b (s * (main (sheet j.succ))⁻¹)) :
    transport row (fun j => left b (main (sheet j.succ * (sheet j.castSucc)⁻¹))) =
      placedIdeal b A (s * (main (sheet 0))⁻¹) false := by
  let q := fun i => left b (s * (main (sheet i))⁻¹)
  let r := fun j : Fin n => (row j.succ)⁻¹ *
    left b (main (sheet j.succ * (sheet j.castSucc)⁻¹))
  have h := telescope (b := b) q r (columns (b := b) A pos) (by
    intro j
    dsimp only [q, r]
    rw [← mul_assoc, hit, mul_assoc, ← map_mul, map_mul main, map_inv,
      mul_assoc s, inv_mul_cancel_left])
  have hq : q (Fin.last n) = q 0 := by simp only [q, closed]
  rw [hq, columns_sum] at h
  rw [transport, first, inv_one, mul_one, placedIdeal, mul_assoc, eq_inv_mul_iff_mul_eq]
  exact h

end

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.Letters
