import SectionConjecture.LogBound.PlaneAnchor.PeriodBlocks
import SectionConjecture.LogBound.PlaneAnchor.FrameStrip

/-!
# The reference matrix in the actual order of the cycles

Use the cut values of a single primitive on the regular locus in each
exact column. At a joining edge the two occurrences of the tree cuts
cancel separately. The residual value is the difference of two jumps.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open Smoothing Necks

variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {x : X} {w : X → ℂ} {q : Z} {G B : Type} {join : G → Prop}

/-- The three types of periods of the marked basis. The tree and the
other edges use the forward orientation for every crossing. -/
structure CycleBlocks (B : Type) (join : G → Prop) (x : X) (w : X → ℂ) (q : Z) where
  waist : G → PeriodBlock (G ⊕ B ⊕ G) x w q
  component : B → PeriodBlock (G ⊕ B ⊕ G) x w q
  crossing : Option G → PeriodBlock (G ⊕ B ⊕ G) x w q
  curve : G → PeriodBlock (G ⊕ B ⊕ G) x w q
  line : ∀ i, join i → PeriodBlock (G ⊕ B ⊕ G) x w q

namespace CycleBlocks

variable [DecidablePred join] (D : CycleBlocks B join x w q)

/-- A graph row starts at the lower cut of the non-tree edge. -/
def graph (i : G) : PeriodBlock (G ⊕ B ⊕ G) x w q :=
  if h : join i then
    PeriodBlock.pack ![D.crossing (some i), D.curve i, (D.crossing none).reverse, D.line i h]
  else
    PeriodBlock.pack ![D.crossing (some i), D.curve i]

/-- Rows ordered as in Loops.based. -/
def row : G ⊕ B ⊕ G → PeriodBlock (G ⊕ B ⊕ G) x w q :=
  Sum.elim D.waist (Sum.elim D.component D.graph)

/-- The reference matrix with all blocks concatenated in the same order. -/
def matrix : Matrix (G ⊕ B ⊕ G) (G ⊕ B ⊕ G) ℂ :=
  assemble (k := fun i => (D.row i).size) (fun i => (D.row i).reference) q

theorem matrix_apply (i j : G ⊕ B ⊕ G) : D.matrix i j = (D.row i).total j q := rfl

/-- The data for an exact column. At the two ends of an edge the values
are those on the regular locus, while the jump uses the two values at
the node. The primitive need not take the same value on both branches. -/
structure Exact (D : CycleBlocks B join x w q) (j : G ⊕ B ⊕ G)
    (δ : Option G → ℂ) where
  lower : Option G → ℂ
  upper : Option G → ℂ
  crossings : ∀ e, (D.crossing e).total j q = δ e - lower e + upper e
  self : ∀ i, ¬join i → (D.curve i).total j q = lower (some i) - upper (some i)
  joining : ∀ i, join i → (D.curve i).total j q = upper none - upper (some i)
  returns : ∀ i h, (D.line i h).total j q = lower (some i) - lower none
  closed : ∀ b, (D.component b).total j q = 0

/-- The entry used to test the corrected jumps modulo component constants. -/
theorem graph_entry {j : G ⊕ B ⊕ G} {δ : Option G → ℂ} (a : D.Exact j δ) (i : G) :
    D.matrix (.inr (.inr i)) j = δ (some i) - (Loops.incidence join i : ℂ) * δ none := by
  change (D.graph i).total j q = _
  by_cases h : join i
  · rw [graph, dite_eq_left h, PeriodBlock.total_joining, a.crossings, a.joining i h, a.crossings,
      a.returns, Loops.incidence, ite_eq_left h, Int.cast_one]
    ring
  · rw [graph, dite_eq_right h, PeriodBlock.total_self, a.crossings, a.self i h, Loops.incidence,
      ite_eq_right h, Int.cast_zero]
    ring

end CycleBlocks
end SectionConjecture.LogBound.PlaneAnchor
