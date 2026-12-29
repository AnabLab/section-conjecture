import SectionConjecture.LogBound.PlaneAnchor.ChainBlocks
import SectionConjecture.LogBound.PlaneAnchor.NeckPieces
import SectionConjecture.LogBound.PlaneAnchor.NeckRows

/-!
# Waist and graph rows in the affine fibre

Use the actual single pieces of the reading, with the same seam points
as the supplied exterior chains. The two graph readings below reduce to
ReturnLegs.rowSum in its two cases.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open AlgebraicGeometry
open OAI.NumberTheory.Transcendence Betti
open scoped unitInterval

variable {Y : SchFT ℂ} {J T : Type} [TopologicalSpace T]
    {X Y' P Q : Γ(Y.X, ⊤)} {A : J → Γ(Y.X, ⊤)}
    {f : C(Y.pt (Sp.pt (RingHom.id ℂ)), T)}

namespace Node.NeckPiece

variable {a b : Y.pt (Sp.pt (RingHom.id ℂ))} {q : Path a b}
    {z : ℝ → ℂ × ℂ} {g : J → ℝ → ℂ}
    (H : NeckPiece (Y := Y) X Y' P Q A q z g)

/-- A crossing in the forward direction. -/
def forward : Clock.Block (Y := Y) X Y' P Q A :=
  ⟨1, fun j _ => g j, Clock.Chain.single (Y := Y) q H.coords H.analytic H.read⟩

/-- The same crossing traversed backwards on the tree. -/
def backward : Clock.Block (Y := Y) X Y' P Q A :=
  ⟨1, fun j _ t => -g j (1 - t), Clock.Chain.back (Y := Y) q H.coords H.analytic H.read⟩

/-- Apply to the positive initial seam given by Reading.Realization.rim_piece. -/
theorem waist_row {p : Path a a}
    (R : NeckPiece (Y := Y) X Y' P Q A p z g)
    (f : C(Y.pt (Sp.pt (RingHom.id ℂ)), T)) :
    Clock.RealizesRow (Y := Y) X Y' P Q A f (n := 1) (fun j _ => g j)
      (fun w => pathEval (p.map f.continuous) w) :=
  ⟨Nat.zero_lt_one, Clock.Chain.single (Y := Y) p R.coords R.analytic R.read, rfl,
    fun w _ => Clock.Chain.reading_single (Y := Y) p R.coords R.analytic R.read f (c := w)⟩

variable {s t : T}

/-- A self-edge crosses once, then returns on the original curve. -/
theorem self_row (E : Clock.Block (Y := Y) X Y' P Q A)
    (hs : E.start = b) (ht : E.stop = a) (l : Path s t)
    (hl : ∀ w : (cochain ℚ T).E 1, (cochain ℚ T).Cycle w →
      E.chain.reading f w = pathEval l w) :
    Clock.RealizesRow (Y := Y) X Y' P Q A f (Clock.Block.forms ![H.forward, E])
      (fun w => ∑ i : Fin 2, ![pathEval (q.map f.continuous) w, pathEval l w] i) := by
  refine Clock.Block.close ![H.forward, E] ![a, b, a] 0 Nat.zero_lt_one ?_ ?_ rfl f _ ?_
  · intro i
    fin_cases i
    · rfl
    · exact hs
  · intro i
    fin_cases i
    · rfl
    · exact ht
  · intro w hw
    apply Finset.sum_congr rfl
    intro i _
    fin_cases i
    · exact Clock.Chain.reading_single (Y := Y) q H.coords H.analytic H.read f (c := w)
    · exact hl w hw

/-- A joining edge returns by the curve, the reverse tree, and the line.
The vertex of the reverse tree at time zero is the end of its forward path. -/
theorem joining_row {c d : Y.pt (Sp.pt (RingHom.id ℂ))} {r : Path c d}
    {z' : ℝ → ℂ × ℂ} {g' : J → ℝ → ℂ}
    (R : NeckPiece (Y := Y) X Y' P Q A r z' g')
    (E U : Clock.Block (Y := Y) X Y' P Q A)
    (hs : E.start = b) (ht : E.stop = d) (hu : U.start = c) (hv : U.stop = a)
    {s' t' : T} (l : Path s t) (k : Path s' t')
    (hl : ∀ w : (cochain ℚ T).E 1, (cochain ℚ T).Cycle w →
      E.chain.reading f w = pathEval l w)
    (hk : ∀ w : (cochain ℚ T).E 1, (cochain ℚ T).Cycle w →
      U.chain.reading f w = pathEval k w) :
    Clock.RealizesRow (Y := Y) X Y' P Q A f
      (Clock.Block.forms ![H.forward, E, R.backward, U])
      (fun w => ∑ i : Fin 4, ![pathEval (q.map f.continuous) w, pathEval l w,
        -pathEval (r.map f.continuous) w, pathEval k w] i) := by
  refine Clock.Block.close ![H.forward, E, R.backward, U] ![a, b, d, c, a] 0
    Nat.zero_lt_one ?_ ?_ rfl f _ ?_
  · intro i
    fin_cases i
    · rfl
    · exact hs
    · rfl
    · exact hu
  · intro i
    fin_cases i
    · rfl
    · exact ht
    · rfl
    · exact hv
  · intro w hw
    apply Finset.sum_congr rfl
    intro i _
    fin_cases i
    · exact Clock.Chain.reading_single (Y := Y) q H.coords H.analytic H.read f (c := w)
    · exact hl w hw
    · exact Clock.Chain.reading_back (Y := Y) r R.coords R.analytic R.read f hw
    · exact hk w hw

end Node.NeckPiece

namespace Smoothing.Necks.Loops

variable {G B O OC OJ : Type} [TopologicalSpace (Option G)]
    [TopologicalSpace O] [TopologicalSpace OC] [TopologicalSpace OJ]
    {near : C(O, T)} {neck : C(Option G × I × Circle, T)} {t : I}
    {c : C(OC, O)} {j : C(OJ, O)} {join : G → Prop} {x : T}
    {S H : Type} {F : Node.Pencil S H} {y : S × H × ℂ}
    {C : Option G → Node.Chart S H} {u v ell : Option G → ℂ}

/-- Select all rows before the cocycle is given. The last equality is the
comparison needed by MarkedPlane.subdivides_of_loops. -/
theorem closed_rows (L : Loops B near neck t c j join x)
    (m : ∀ e, (C e).Cylinder F y (u e) (v e) (Node.neck (u e) (v e) (ell e)))
    (k : C(F.fibre y, T)) (hk : ∀ e s, k ((m e).lift s) = neck (e, s))
    (hz : ∀ e s, L.z e s = 1)
    {n : G ⊕ B ⊕ G → ℕ} (forms : ∀ i, J → Fin (n i) → ℝ → ℂ)
    (rim : ∀ i, Clock.RealizesRow (Y := Y) X Y' P Q A f (forms (.inl i))
      (fun w => pathEval ((m (some i)).rimLoop.map k.continuous) w))
    (arc : ∀ b, Clock.RealizesRow (Y := Y) X Y' P Q A f (forms (.inr (.inl b)))
      (fun w => pathEval (L.component b) w))
    (graph : ∀ i, Clock.RealizesRow (Y := Y) X Y' P Q A f (forms (.inr (.inr i)))
      (fun w => (L.legs i).rowSum w (pathEval ((m (some i)).through.map k.continuous) w)
        (pathEval ((m none).through.map k.continuous) w))) :
    (∀ i, 0 < n i) ∧
    ∃ R : ∀ i, Clock.Chain (Y := Y) X Y' P Q A (forms i),
      (∀ i, (R i).vertex 0 = (R i).vertex (Fin.last (n i))) ∧
      ∀ i (w : (cochain ℚ T).E 1), (cochain ℚ T).Cycle w →
        (R i).reading f w = pathEval (L.based i) w := by
  let value : G ⊕ B ⊕ G → (cochain ℚ T).E 1 → ℚ :=
    Sum.elim (fun i w => pathEval ((m (some i)).rimLoop.map k.continuous) w)
      (Sum.elim (fun b w => pathEval (L.component b) w)
        (fun i w => (L.legs i).rowSum w (pathEval ((m (some i)).through.map k.continuous) w)
          (pathEval ((m none).through.map k.continuous) w)))
  have allRows : ∀ i, Clock.RealizesRow (Y := Y) X Y' P Q A f (forms i) (value i) := by
    rintro (i | (b | i))
    · exact rim i
    · exact arc b
    · exact graph i
  choose R closed read using fun i => (allRows i).2
  refine ⟨fun i => (allRows i).1, R, closed, ?_⟩
  intro i w hw
  exact L.row_reading m k hk hz hw (fun d => (R d).reading f w)
    (fun e => read (.inl e) w hw) (fun b => read (.inr (.inl b)) w hw)
    (fun e => read (.inr (.inr e)) w hw) i

end Smoothing.Necks.Loops

end SectionConjecture.LogBound.PlaneAnchor
