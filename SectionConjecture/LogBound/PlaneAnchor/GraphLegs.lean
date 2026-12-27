import SectionConjecture.LogBound.PlaneAnchor.CycleBlocks
import SectionConjecture.LogBound.PlaneAnchor.PeriodLegs

/-!
# The graph rows attached to the chosen return legs

A self-edge uses just the curve leg. For a joining edge, use the curve
and line legs of the marking, with the reverse tree between them. Their
endpoints in the affine chart are specified before the cocycle is given.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.CycleBlocks

open AlgebraicGeometry Smoothing Necks
open OAI.NumberTheory.Transcendence Betti
open scoped unitInterval

variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {x : X} {w : X → ℂ} {x₀ : Z} {G B : Type} {join : G → Prop}
    {T O OC OJ : Type} [TopologicalSpace T] [TopologicalSpace (Option G)]
    [TopologicalSpace O] [TopologicalSpace OC] [TopologicalSpace OJ]
    {near : C(O, T)} {neck : C(Option G × I × Circle, T)}
    {c : C(OC, O)} {j : C(OJ, O)}
    {Y : SchFT ℂ} {U V P Q : Γ(Y.X, ⊤)} {A : G ⊕ B ⊕ G → Γ(Y.X, ⊤)}
    {f : C(Y.pt (Sp.pt (RingHom.id ℂ)), T)}
    (D : CycleBlocks B join x w x₀)

/-- The four affine points are the lower and upper cuts of the given edge
and then the lower and upper cuts of the tree. The paths in the complete
fibre are the actual legs selected by the marking. -/
def GraphLegs (y : X) (τ : ℂ) (U V P Q : Γ(Y.X, ⊤)) (A : G ⊕ B ⊕ G → Γ(Y.X, ⊤))
    (f : C(Y.pt (Sp.pt (RingHom.id ℂ)), T)) (a b a₀ b₀ : Y.pt (Sp.pt (RingHom.id ℂ)))
    {i : G} {u v r s : Circle} (L : ReturnLegs near neck c j join i u v r s) : Type :=
  match L with
  | .self _ l => (D.curve i).Leg (Y := Y) y τ U V P Q A f b a l.path
  | .joining h l k =>
    (D.curve i).Leg (Y := Y) y τ U V P Q A f b b₀ l.path ×
      (D.line i h).Leg (Y := Y) y τ U V P Q A f a₀ a k.path

variable [DecidablePred join] {y : X} {τ : ℂ}

/-- Use the same decision for the list of densities and the two or four
terms of the cocycle sum. -/
theorem graph_realizes {i : G} {u v r s : Circle}
    (L : ReturnLegs near neck c j join i u v r s)
    {a b a₀ b₀ : Y.pt (Sp.pt (RingHom.id ℂ))} {p : Path a b} {q : Path a₀ b₀}
    {z z' : ℝ → ℂ × ℂ} {g g' : G ⊕ B ⊕ G → ℝ → ℂ}
    (H : Node.NeckPiece (Y := Y) U V P Q A p z g)
    (N : Node.NeckPiece (Y := Y) U V P Q A q z' g')
    (hf : (D.crossing (some i)).Matches y τ H.forward)
    (ht : (D.crossing none).reverse.Matches y τ N.backward)
    (legs : D.GraphLegs (Y := Y) y τ U V P Q A f a b a₀ b₀ L) :
    Clock.RealizesRow (Y := Y) U V P Q A f ((D.graph i).forms y τ)
      (fun h => L.rowSum h (pathEval (p.map f.continuous) h)
        (pathEval (q.map f.continuous) h)) := by
  cases L with
  | self hj l =>
    simp only [GraphLegs] at legs
    rw [graph, dite_eq_right hj]
    exact PeriodBlock.Leg.self_row legs H hf
  | joining hj l k =>
    simp only [GraphLegs] at legs
    rw [graph, dite_eq_left hj]
    exact PeriodBlock.Leg.joining_row legs.1 legs.2 H N hf ht

private theorem path_comp {S : Type} [TopologicalSpace S] {a b : S}
    (p : Path a b) (k : C(S, Y.pt (Sp.pt (RingHom.id ℂ)))) (f : C(Y.pt (Sp.pt (RingHom.id ℂ)), T)) :
    pathEval (A := ℚ) (p.map (f.comp k).continuous) =
      pathEval ((p.map k.continuous).map f.continuous) :=
  pathEval_congr (fun _ => rfl)

/-- The graph premise of MarkedPlane.subdivides_and_turn for the actual
neck paths. The complete-fibre map is the composite of the affine chart
k and the projection f. The two tests are supplied by crossing_matches. -/
theorem graph_rows {t : I} {o : T} (L : Loops B near neck t c j join o)
    {S R : Type} {F : Node.Pencil S R} {b : S × R × ℂ}
    {C : Option G → Node.Chart S R} {u v ell : Option G → ℂ}
    (m : ∀ e, (C e).Cylinder F b (u e) (v e) (Node.neck (u e) (v e) (ell e)))
    (k : C(F.fibre b, Y.pt (Sp.pt (RingHom.id ℂ))))
    {z : Option G → ℝ → ℂ × ℂ} {g : Option G → G ⊕ B ⊕ G → ℝ → ℂ}
    (H : ∀ e, Node.NeckPiece (Y := Y) U V P Q A
      ((m e).through.map k.continuous) (z e) (g e))
    (hf : ∀ i, (D.crossing (some i)).Matches y τ (H (some i)).forward)
    (ht : (D.crossing none).reverse.Matches y τ (H none).backward)
    (legs : ∀ i, D.GraphLegs (Y := Y) y τ U V P Q A f
      (k ((m (some i)).lift (0, 1))) (k ((m (some i)).lift (1, 1)))
      (k ((m none).lift (0, 1))) (k ((m none).lift (1, 1))) (L.legs i)) :
    ∀ i, Clock.RealizesRow (Y := Y) U V P Q A f ((D.graph i).forms y τ)
      (fun h => (L.legs i).rowSum h
        (pathEval ((m (some i)).through.map (f.comp k).continuous) h)
        (pathEval ((m none).through.map (f.comp k).continuous) h)) := by
  intro i
  simp only [path_comp (Y := Y)]
  exact D.graph_realizes (Y := Y) (f := f) (y := y) (τ := τ)
    (L.legs i) (H (some i)) (H none) (hf i) ht (legs i)

end SectionConjecture.LogBound.PlaneAnchor.CycleBlocks
