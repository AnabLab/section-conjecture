import SectionConjecture.LogBound.MarkedCatalogue.MarkedOrder
import SectionConjecture.LogBound.OperandTests.Endpoints
import SectionConjecture.LogBound.ValuedWindow.RowsCongr

/-!
# The two comparisons on repeated rows

Proof-PrescribedRows §§8–9, 12. The terms observed at the
registered trial agree with the original signed rows in copy
order on the successful tail. Read the same tuple at each
occurrence, preserving the one-sided inequality at H.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open OAI.NumberTheory.Transcendence Volume OperandTests

namespace WindowCopies

variable {n N : ℕ} (d : WindowCopies N n)

/-- Copy the two signs in the same order. -/
def terms (a : Terms n) : Terms N :=
  ⟨a.plus ∘ d.index, a.minus ∘ d.index⟩

variable {P : Operands.{1} n}

/-- The two physical operands on all the repeated windows. -/
def points (v : Points P) : Points (d.operands P) :=
  ⟨fun i => v.x (d.index i), fun i => v.y (d.index i)⟩

theorem sum_le (f : Fin n → ℝ) {C : ℝ} (h : ∑ i, f i ≤ n * C) :
    ∑ i, f (d.index i) ≤ N * C := by
  have hp : (0 : ℝ) < N := by exact_mod_cast d.pos
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (d.index ⟨0, d.pos⟩).isLt)
  rw [← inv_mul_le_iff₀ hp, Finset.mul_sum, d.mean, ← Finset.mul_sum, inv_mul_le_iff₀ hn]
  exact h

attribute [local instance] Operands.lattice Operands.book Operands.metric Operands.priced

/-- The same two receiver compilation estimates work at the new
length. Neither divisor changes. -/
theorem close {u v : Points P} {σ : ℝ} (h : u.Close v σ) :
    (d.points u).Close (d.points v) σ :=
  ⟨d.sum_le (fun i => dist (u.x i) (v.x i) ^ 2) h.1,
   d.sum_le (fun i => dist (u.y i) (v.y i) ^ 2) h.2⟩

end WindowCopies

namespace ValuedWindow
open Schanuel Schanuel.Presentation Schanuel.Pairing PadicSchanuel.LocalWeights Filter

variable {α : Type} {u v : Term α} {n : ℕ} {p : ℝ}
  {l h d j : ℕ} [Fact l.Prime] {U : Ultrafilter ℕ} {ok : ℕ → ℕ → Prop}
  {L : Hubs.Lists l h d U ok} {w : ∀ i ν, UnitGrid.Torus l (L.dim i ν)}
  {ν : Request h d} {k : Test}

variable [HasFullValueGroup] [ValuedLatticeLaws] [Presentation.Sound]
  {β : Type} {x y : Term β} {m : ℝ}
  {a : Fin n → Reading u v p} {c : Fin n → WindowPrice.Reading x y m} {t z : ℝ}

variable {N : ℕ} {e : WindowCopies N n} {b' : ℕ → Signed.Block N}

/-- A match of the physical rows to a registered block. The
suprema and the prices at infinity must have the correct values
at every position, in the original order with copies. -/
def Copied (e : WindowCopies N n) (L : Hubs.Lists l h d U ok) (j : ℕ)
    (w : ∀ i ν, UnitGrid.Torus l (L.dim i ν)) (ν : Request h d) (k : Test)
    (b' : ℕ → Signed.Block N) (a : Fin n → Reading u v p)
    (c : Fin n → WindowPrice.Reading x y m) (t z : ℝ) : Prop :=
  ∃ b : ℕ → Signed.Block n, Nonempty (Rows L j w ν k b a c t z) ∧
    ∀ᶠ i in U, ok i j →
      (b' i).receiver = e.terms (b i).receiver ∧ (b' i).source = e.terms (b i).source

/-- Keep both sample maps and the tuple of units. Even at H the
actual positive row is copied from the physical program and only
bounded above by the reported row. -/
theorem Copied.rows (h : Copied e L j w ν k b' a c t z) (hw : L.Chosen j w) :
    Nonempty (Rows L j w ν k b' (a ∘ e.index) (c ∘ e.index) t z) := by
  obtain ⟨b, ⟨R⟩, hb⟩ := h
  let b₀ := fun i => { b' i with
    receiver := e.terms (b i).receiver, source := e.terms (b i).source }
  have he : ∀ᶠ i in U, ok i j → b₀ i = b' i := by
    filter_upwards [hb] with i hi ho
    unfold b₀
    rw [← (hi ho).1, ← (hi ho).2]
  refine (Rows.nonempty_congr hw he).mp ⟨{
    actual := fun i => e.terms (R.actual i)
    receiver := fun f => R.receiver (e.index f)
    source := fun f => R.source (e.index f)
    ordinary := fun hk f => R.ordinary hk (e.index f)
    upper := fun hk => (R.upper hk).mono fun _ hi ho f => hi ho (e.index f)
    negative := fun f => R.negative (e.index f)
    finite := fun f => R.finite (e.index f)
    infinite := fun f => R.infinite (e.index f) }⟩

end ValuedWindow

end
end SectionConjecture.LogBound
