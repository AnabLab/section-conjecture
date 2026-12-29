import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Fin

/-!
# Numbering the edges and vertices of a subdivided path

A path with vertices `p 0, …, p n` is subdivided by replacing its edge `i` with a block of
`m i` edges, whose vertices `v i 0, …, v i (m i)` start at `p i.castSucc` and end at `p i.succ`.
We number all edges consecutively, block after block, and glue the vertex lists of the blocks
to one list of vertices of the subdivided path, also when some blocks are empty.

An empty block has equal endpoints. So two vertices of the path with the same number of edges
before them agree, and all vertices that receive the same number agree.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Clock

namespace ArcNumbering

variable {n : ℕ} (m : Fin n → ℕ)

/-- The number of edges in the first `a` blocks, where blocks from `n` on are empty. -/
private def edgesBefore (a : ℕ) : ℕ :=
  ∑ k ∈ Finset.range a, if h : k < n then m ⟨k, h⟩ else 0

/-- There are no edges before the first block. -/
private lemma edgesBefore_zero : edgesBefore m 0 = 0 :=
  Finset.sum_range_zero _

/-- More blocks contain more edges. -/
private lemma edgesBefore_mono : Monotone (edgesBefore m) :=
  monotone_nat_of_le_succ fun a => by rw [edgesBefore, edgesBefore, Finset.sum_range_succ]; omega

/-- Block `i` adds `m i` edges. -/
private lemma edgesBefore_succ (i : Fin n) : edgesBefore m (i + 1) = edgesBefore m i + m i := by
  rw [edgesBefore, edgesBefore, Finset.sum_range_succ, dite_eq_left i.isLt]

/-- All blocks together contain all edges. -/
private lemma edgesBefore_eq_sum : edgesBefore m n = ∑ i, m i :=
  (Finset.sum_fin_eq_sum_range m).symm

/-- The edges before block `i` are those of the blocks `k < i`. -/
private lemma edgesBefore_eq_sum_Iio (i : Fin n) :
    edgesBefore m i = ∑ k ∈ Finset.Iio i, m k := by
  rw [edgesBefore, ← Nat.Iio_eq_range, ← Fin.map_valEmbedding_Iio, Finset.sum_map]
  exact Finset.sum_congr rfl fun k _ => dite_eq_left k.isLt

/-- `finSigmaFinEquiv` numbers the edges of a block after those of the earlier blocks. -/
private lemma val_finSigmaFinEquiv (i : Fin n) (j : Fin (m i)) :
    (finSigmaFinEquiv ⟨i, j⟩ : Fin (∑ i, m i)).val = edgesBefore m i + j := by
  rw [finSigmaFinEquiv_apply, edgesBefore, ← Fin.sum_univ_eq_sum_range]
  exact congrArg (· + _) (Finset.sum_congr rfl fun k _ => dite_eq_left (k.isLt.trans i.isLt)).symm

variable {m} {X : Type} {p : Fin (n + 1) → X} {v : ∀ i, Fin (m i + 1) → X}
  (hv0 : ∀ i, v i 0 = p i.castSucc) (hvlast : ∀ i, v i (Fin.last (m i)) = p i.succ)
include hv0 hvlast

/-- Vertices of the path with the same number of edges before them agree: the blocks between
them are empty. -/
private lemma vertex_eq_vertex {a b : Fin (n + 1)} (h : edgesBefore m a = edgesBefore m b) :
    p a = p b := by
  wlog hab : a ≤ b generalizing a b
  · exact (this h.symm (le_of_not_ge hab)).symm
  obtain ⟨k, hk⟩ : ∃ k, b.val = a.val + k := ⟨b - a, by omega⟩
  induction k generalizing b with
  | zero => rw [Fin.ext (by omega : a.val = b.val)]
  | succ k ih =>
    obtain ⟨i, hi⟩ : ∃ i : Fin n, i.val = a.val + k := ⟨⟨a + k, by omega⟩, rfl⟩
    obtain rfl : b = i.succ := Fin.ext (by rw [Fin.val_succ]; omega)
    have := edgesBefore_succ m i
    have := edgesBefore_mono m (show a.val ≤ i.val by omega)
    rw [Fin.val_succ] at h
    have hi0 : m i = 0 := by omega
    rw [ih (b := i.castSucc) (by rw [Fin.val_castSucc]; omega)
      (Fin.le_iff_val_le_val.2 (by rw [Fin.val_castSucc]; omega)) (by rw [Fin.val_castSucc, hi]),
      ← hv0, ← hvlast]
    congr 1
    ext
    rw [Fin.val_zero, Fin.val_last, hi0]

/-- A vertex of the path and a vertex of a block with the same number agree. -/
private lemma vertex_eq_block {a : Fin (n + 1)} {i : Fin n} {j : Fin (m i + 1)}
    (h : edgesBefore m a = edgesBefore m i + j) : p a = v i j := by
  have := j.isLt
  rcases le_or_gt a.val i.val with ha | ha
  · have := edgesBefore_mono m ha
    rw [show j = 0 from Fin.ext (by rw [Fin.val_zero]; omega), hv0]
    exact vertex_eq_vertex hv0 hvlast (by rw [Fin.val_castSucc]; omega)
  · have := edgesBefore_mono m (show i.val + 1 ≤ a.val from ha)
    have := edgesBefore_succ m i
    rw [show j = Fin.last _ from Fin.ext (by rw [Fin.val_last]; omega), hvlast]
    exact vertex_eq_vertex hv0 hvlast (by rw [Fin.val_succ]; omega)

/-- Vertices of two blocks with the same number agree. -/
private lemma block_eq_block {i i' : Fin n} {j : Fin (m i + 1)} {j' : Fin (m i' + 1)}
    (h : edgesBefore m i + j = edgesBefore m i' + j') : v i j = v i' j' := by
  wlog hi : i ≤ i' generalizing i i' j j'
  · exact (this h.symm (le_of_not_ge hi)).symm
  rcases hi.lt_or_eq with hi | rfl
  · have := edgesBefore_mono m (show i.val + 1 ≤ i'.val from hi)
    have := edgesBefore_succ m i
    have := j.isLt
    rw [show j' = 0 from Fin.ext (by rw [Fin.val_zero]; omega), hv0]
    exact (vertex_eq_block hv0 hvlast (by rw [Fin.val_castSucc]; omega)).symm
  · exact congrArg (v i) (Fin.ext (by omega))

end ArcNumbering

open ArcNumbering

/-- Number a family of consecutive subdivisions in order. The same
numbering transports the vertices in every fibre, even for empty blocks. -/
theorem arc_numbering {n : ℕ} (m : Fin n → ℕ) :
    ∃ e : (Σ i, Fin (m i)) ≃ Fin (∑ i, m i),
      (∀ i j, (e ⟨i, j⟩).val = (∑ k ∈ Finset.Iio i, m k) + j.val) ∧
      ∀ (X : Type) (p : Fin (n+1) → X) (v : ∀ i, Fin (m i + 1) → X),
        (∀ i, v i 0 = p i.castSucc) → (∀ i, v i (Fin.last (m i)) = p i.succ) →
        ∃ w : Fin ((∑ i, m i) + 1) → X,
          w 0 = p 0 ∧ w (Fin.last _) = p (Fin.last n) ∧
          ∀ i j, w (e ⟨i, j⟩).castSucc = v i j.castSucc ∧
            w (e ⟨i, j⟩).succ = v i j.succ := by
  obtain ⟨e, he⟩ : ∃ e : (Σ i, Fin (m i)) ≃ Fin (∑ i, m i),
      ∀ i j, (e ⟨i, j⟩).val = edgesBefore m i + j := ⟨_, val_finSigmaFinEquiv m⟩
  refine ⟨e, fun i j => by rw [he, edgesBefore_eq_sum_Iio], ?_⟩
  intro X p v hv0 hvlast
  -- The vertex numbered `s` is the start of the edge numbered `s`, or the end of the path.
  refine ⟨fun s => if h : s = Fin.last _ then p (Fin.last n) else
    v (e.symm (s.castPred h)).1 (e.symm (s.castPred h)).2.castSucc, ?_, dite_eq_left rfl,
    fun i j => ⟨?_, ?_⟩⟩
  · dsimp only
    split_ifs with h0
    · have := congrArg Fin.val h0
      rw [Fin.val_zero, Fin.val_last, ← edgesBefore_eq_sum] at this
      exact vertex_eq_vertex hv0 hvlast
        (by rw [Fin.val_last, Fin.val_zero, edgesBefore_zero]; omega)
    · obtain ⟨⟨i, j⟩, hx⟩ : ∃ x, e.symm (Fin.castPred 0 h0) = x := ⟨_, rfl⟩
      have := congrArg Fin.val ((Equiv.symm_apply_eq e).1 hx)
      rw [Fin.coe_castPred, Fin.val_zero, he] at this
      rw [hx]
      exact (vertex_eq_block hv0 hvlast (i := i) (j := j.castSucc)
        (by rw [Fin.val_zero, Fin.val_castSucc, edgesBefore_zero]; omega)).symm
  · dsimp only
    rw [dite_eq_right (Fin.castSucc_ne_last _), Fin.castPred_castSucc, Equiv.symm_apply_apply]
  · dsimp only
    split_ifs with hl
    · have := congrArg Fin.val hl
      rw [Fin.val_succ, he, Fin.val_last, ← edgesBefore_eq_sum] at this
      exact vertex_eq_block hv0 hvlast (by rw [Fin.val_last, Fin.val_succ]; omega)
    · obtain ⟨⟨i', j'⟩, hx⟩ : ∃ x, e.symm ((e ⟨i, j⟩).succ.castPred hl) = x := ⟨_, rfl⟩
      have := congrArg Fin.val ((Equiv.symm_apply_eq e).1 hx)
      rw [Fin.coe_castPred, Fin.val_succ, he, he] at this
      rw [hx]
      exact block_eq_block hv0 hvlast (i := i') (j := j'.castSucc)
        (by rw [Fin.val_castSucc, Fin.val_succ]; omega)

end SectionConjecture.LogBound.PlaneAnchor.Clock
