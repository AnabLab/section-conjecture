import SectionConjecture.LogBound.DigitBlocks.Common
import SectionConjecture.LogBound.DigitBlocks.Layout

/-!
# The common data of the five readings

Sections 16 and 17. The common and arc registers may differ. The
inputs are functions on subgroup sequences. The common measurements
and all their weights are shared by all requests.
-/

namespace SectionConjecture.LogBound.DigitBlocks

open Ranks

noncomputable section

variable {h d b l w : ℕ}

open Flags

/-- Common raw registers with the same number of digit intervals.
The different levels may have different widths across k. -/
structure Diagram (h d : ℕ) where
  r : ℕ → Registers
  s : ℕ
  count : ∀ k, (r k).s = s
  layout : ∀ k, Layout (r k) h d

namespace Diagram
variable (p : Diagram h d)

abbrev A (k : ℕ) := (p.r k).A
abbrev B (k : ℕ) := (p.r k).B

def display (k : ℕ) : Display (p.A k) h d p.s :=
  let q := (p.layout k).display
  ⟨q.bits, q.PI, q.poly, q.C, q.apart, q.pc, q.inside, q.cut, q.start, q.up, by
    rw [← p.count k]
    exact q.last⟩

variable (m : Restrictions p.A → ℝ) (n : Restrictions p.B → ℝ)
variable (a : ℕ → Registers) (ma : Restrictions (fun k => (a k).A) → ℝ)
  (na : Restrictions (fun k => (a k).B) → ℝ)

/-- In the common calculation only the D groups of V use ν.
The terms of H are taken on the unchanged arc family. -/
def readings : Readings h d (Restrictions p.A) where
  m := m
  s := p.s
  U j k := (p.r k).U j
  D j ν k := ((p.layout k).atRequest ν).D j
  plus k := (p.r k).plus
  pc k := (p.r k).present (p.layout k).pc ⊥
  pcC k := (p.r k).present (p.layout k).pc (p.r k).c
  allA := m ⊤
  allB := n ⊤
  topA := m fun k => (p.r k).full
  cx := n fun k => (p.r k).cx
  c := n fun k => (p.r k).c
  cxo := n fun k => (p.r k).cxo
  arcG := ma fun k => (a k).G
  arcCN := na fun k => (a k).cn

def presents : Presents (p.readings m n a ma na) where
  p := p.display
  U j k := ((p.layout k).U j).symm
  D j ν k := ((p.layout k).D_at j ν).symm
  pc k := (p.layout k).pc_eq.symm
  pcC k := (p.layout k).pcC.symm
  plus k := (p.layout k).plus.symm

/-- Whole common lattice for the ordinary evaluation losses of
Theorem 17.4 (`thm:short`), given only the two length properties. -/
def common {l : Filter ℕ} (pair : Pair m) (hot : Hot l m) :
    CommonData l (p.readings m n a ma na) :=
  (p.presents m n a ma na).common pair hot

end Diagram

end

end SectionConjecture.LogBound.DigitBlocks
