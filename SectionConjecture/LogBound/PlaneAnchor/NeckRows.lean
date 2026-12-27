import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import SectionConjecture.LogBound.PlaneAnchor.NeckLifts
import SectionConjecture.LogBound.PlaneAnchor.PushedCycles

/-!
# Row sums on the marked smooth fibre

After summing the pieces of each exterior arc, a graph row has two
blocks at a self-edge and four at a joining edge. Only the latter has
a reversed crossing of the tree. This calculation uses cochains on
the complete fibre, so basing paths do not have to lie in the affine chart.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks

open OAI.NumberTheory.Transcendence Betti
open scoped unitInterval

variable {G B Y O OC OJ A : Type} [TopologicalSpace (Option G)] [TopologicalSpace Y]
    [TopologicalSpace O] [TopologicalSpace OC] [TopologicalSpace OJ] [AddCommGroup A]
    {near : C(O, Y)} {neck : C(Option G × I × Circle, Y)} {t : I}
    {c : C(OC, O)} {j : C(OJ, O)} {join : G → Prop} {x : Y}

namespace ReturnLegs

variable {i : G} {u v a b : Circle} (D : ReturnLegs near neck c j join i u v a b)

/-- The exterior blocks are the sums for the original legs. Both crossing
arguments are presented in their forward orientations. -/
def rowSum (w : (cochain A Y).E 1) (forward tree : A) : A :=
  match D with
  | .self _ l => ∑ s : Fin 2, ![forward, pathEval l.path w] s
  | .joining _ l k =>
    ∑ s : Fin 4, ![forward, pathEval l.path w, -tree, pathEval k.path w] s

/-- Express the graph formula as the sum in the order of the flattened row. -/
theorem rowSum_reading (p : Path ((0 : I), u) ((1 : I), v))
    (r : Path ((0 : I), a) ((1 : I), b))
    {w : (cochain A Y).E 1} (hw : (cochain A Y).Cycle w)
    {forward tree : A}
    (hp : forward = pathEval (p.map (collar neck (some i)).continuous) w)
    (hr : tree = pathEval (r.map (collar neck none).continuous) w) :
    D.rowSum w forward tree = pathEval (D.graph p r) w := by
  rw [hp, hr, ← loopValue_cl (D.graph p r) hw, D.graph_formula p r hw]
  cases D <;>
    simp only [rowSum, Fin.sum_univ_two, Fin.sum_univ_four, sub_eq_add_neg, add_assoc] <;> rfl

end ReturnLegs

namespace Loops

variable {S H : Type} {F : Node.Pencil S H} {y : S × H × ℂ}
    {C : Option G → Node.Chart S H} {u v ell : Option G → ℂ}

/-- The cocycle comparison for a row of the subdivision. Use the given
complete-fibre projection for k. The row hypotheses are the readings after
flattening the chain and evaluating the individual exterior arcs. -/
theorem row_reading (L : Loops B near neck t c j join x)
    (m : ∀ e, (C e).Cylinder F y (u e) (v e) (Node.neck (u e) (v e) (ell e)))
    (k : C(F.fibre y, Y)) (hk : ∀ e s, k ((m e).lift s) = neck (e, s))
    (hz : ∀ e s, L.z e s = 1)
    {w : (cochain A Y).E 1} (hw : (cochain A Y).Cycle w)
    (row : G ⊕ B ⊕ G → A)
    (rim : ∀ i, row (.inl i) = pathEval ((m (some i)).rimLoop.map k.continuous) w)
    (arc : ∀ b, row (.inr (.inl b)) = pathEval (L.component b) w)
    (graph : ∀ i, row (.inr (.inr i)) = (L.legs i).rowSum w
      (pathEval ((m (some i)).through.map k.continuous) w)
      (pathEval ((m none).through.map k.continuous) w)) :
    ∀ i, row i = pathEval (L.based i) w := by
  have base {z : Y} (a : Path x z) (p : Path z z) :
      pathEval p w = pathEval ((a.trans p).trans a.symm) w := by
    rw [← loopValue_cl p hw, ← loopValue_cl ((a.trans p).trans a.symm) hw, loopValue_conj]
  have cross (e : Option G) :=
    (m e).through_read (N := neck) e k (hk e) (L.z e) (hz e) w
  rintro (i | (b | i))
  · exact (rim i).trans (((m (some i)).rimLoop_cocycle (N := neck)
      (some i) k (hk (some i)) t (L.d (some i)) hw).trans
        (base (L.aw i) (L.waist (some i))))
  · exact (arc b).trans (base (L.ac b) (L.component b))
  · exact (graph i).trans (((L.legs i).rowSum_reading (crossing (L.z (some i)))
      (crossing (L.z none)) hw (cross (some i)) (cross none)).trans
        (base (L.ag i) (L.graph i)))

end Loops

end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks
