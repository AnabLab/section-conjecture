import SectionConjecture.LogBound.PlaneAnchor.CycleBlocks

/-!
# Matching the central readings of two subdivisions

In trperiod, Lemma `lem:gen`, C2.12–15, the two subdivisions can have
different lengths, but share the labelled decomposition of the central
curve. Keep the tree crossing separate until the graph rows are assembled.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.CycleBlocks

variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {x y : X} {w : X → ℂ} {q : Z} {G B : Type} {join : G → Prop}

/-- Agreement of the finite parts at the common face. The crossing of
the tree edge is oriented forward here, just as in the local model. -/
structure SamePieces (A : CycleBlocks B join x w q) (D : CycleBlocks B join y w q) : Prop where
  waist : ∀ i j, (A.waist i).total j q = (D.waist i).total j q
  component : ∀ i j, (A.component i).total j q = (D.component i).total j q
  crossing : ∀ i j, (A.crossing i).total j q = (D.crossing i).total j q
  curve : ∀ i j, (A.curve i).total j q = (D.curve i).total j q
  line : ∀ i h j, (A.line i h).total j q = (D.line i h).total j q

/-- C2.12–15 of #2721, trperiod Lemma `lem:gen`. Match every entry, including
the graph rows. Expand `CycleBlocks.row` by cases on the index. In the graph
case use `PeriodBlock.total_self` or `PeriodBlock.total_joining` to compare
the two sums, with a minus sign on the reversed crossing of the tree. -/
theorem SamePieces.rows [DecidablePred join]
    {A : CycleBlocks B join x w q} {D : CycleBlocks B join y w q} (h : A.SamePieces D) :
    ∀ i j, (A.row i).total j q = (D.row i).total j q := by
  rintro (i | (i | i)) j
  · exact h.waist i j
  · exact h.component i j
  · change (A.graph i).total j q = (D.graph i).total j q
    by_cases hi : join i
    · rw [graph, graph, dite_eq_left hi, dite_eq_left hi, PeriodBlock.total_joining,
        PeriodBlock.total_joining, h.crossing, h.curve, h.crossing, h.line]
    · rw [graph, graph, dite_eq_right hi, dite_eq_right hi, PeriodBlock.total_self,
        PeriodBlock.total_self, h.crossing, h.curve]

end SectionConjecture.LogBound.PlaneAnchor.CycleBlocks
