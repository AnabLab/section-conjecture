import SectionConjecture.LogBound.PlaneAnchor.ChainReading
import SectionConjecture.LogBound.PlaneAnchor.SweptRow

/-!
# Reading a swept return on consecutive sheets

For trperiod, Lemma `lem:gen`, C2.14–16 of #2721. At positive radius
the radial loop and the initial edge of the turn can run at different
speeds. Compare them on closed cochains. Sweep the second loop around
the turn using the marked path, allowing its basepoint to move. This
determines the rational row on both sheets before period comparison.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneTest.MarkedPlane

open AlgebraicGeometry Filter PlaneAnchor
open OAI.NumberTheory.Transcendence Geo Betti PeriodBounds MarkedSystems GeometricFamilies
open scoped Topology unitInterval

variable {H : Hall} {n : Type} [Fintype n] [DecidableEq n] (P : MarkedPlane H n)
    {X Z : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {x : X} {w : X → ℂ} {q : Z}

/-- A closed chain whose projected reading agrees with the specified loop. -/
def ReadsLoop (s : H.Mark) (D : PeriodBlock n x w q) (y : X) (z : ℂ)
    {b : P.X.pt (Sp.pt (H.eval s))} (α : Path b b) : Prop :=
  let r := (P.cart s).hom.appTop.hom
  Clock.RealizesRow (Y := (P.loops s).Y) (r P.x) (r P.y) (r P.p) (r P.q)
    (fun j => r (P.A j)) (P.toFull s) (D.forms y z) (fun c => pathEval α c)

/-- A turn in the original total space, with the actual end fibres.
The closing track may vary with the turn parameter. -/
def TurnsLoop {s t : H.Mark} (γ : Path s t)
    {b : P.X.pt (Sp.pt (H.eval s))} (α : Path b b)
    {d : P.X.pt (Sp.pt (H.eval t))} (β : Path d d) : Prop :=
  ∃ F : C(I × I, P.X.X.pt ℂ),
    (∀ r j, P.X.π.pt (F (r, j)) = H.seat (H.loc (γ r))) ∧
    (∀ j, F (0, j) = (α j).val) ∧ (∀ j, F (1, j) = (β j).val) ∧
    ∀ r, F (r, 1) = F (r, 0)

/-- The marking is flat along the chosen turn. Its endpoint evaluation
agrees also with a radial representative having the same cocycle readings
as the initial edge of the square. -/
theorem turnsLoop_row {s t : H.Mark} (γ : Path s t)
    {a b : P.X.pt (Sp.pt (H.eval s))} (δ : Path a a) (α : Path b b)
    {d : P.X.pt (Sp.pt (H.eval t))} (β : Path d d)
    (same : ∀ c : (cochain ℚ (P.X.pt (Sp.pt (H.eval s)))).E 1, (cochain ℚ _).Cycle c →
      pathEval δ c = pathEval α c)
    (turn : P.TurnsLoop γ α β) (i : n) :
    loopValue β (Cell.singleB _ ℚ 1 P.X (P.m.b t i)) =
      loopValue δ (Cell.singleB _ ℚ 1 P.X (P.m.b s i)) := by
  obtain ⟨F, hπ, start, finish, closed⟩ := turn
  have swept := Smoothing.swept_mark P.m γ.toContinuousMap γ.source γ.target
    α β F hπ start finish closed i
  refine swept.symm.trans ?_
  let v := Cell.singleB (Sp.pt (H.eval s)) ℚ 1 P.X (P.m.b s i)
  change loopValue α v = loopValue δ v
  obtain ⟨c, hc, he⟩ := Cx.cl_surj v
  rw [← he, loopValue_cl α hc, loopValue_cl δ hc, same c hc]

variable (a : I → H.Mark) (D : PeriodBlock n x w q) (y : I → X) (z : I → ℂ)
    (allowed : ∀ i, ∀ t : H.Mark, Path (a i) t → Prop)

/-- The two sheet tests use the same marked row, independently of
which lift of the turn is supplied. -/
def TurnSheets (i : I) (row : n → ℚ) : Prop :=
  P.RealizesLoop (a i) D (y i) (z i) row ∧
    ∀ t, ∀ γ : Path (a i) t, allowed i t γ → P.RealizesLoop t D (y i) (z i + 1) row

/-- Positive-radius geometric data. The two edge loops carry actual
chain readings. No marking comparison is required here. -/
def PairedTrace (i : I) (g : I → P.X.X.pt ℂ) : Prop :=
  ∃ (b : P.X.pt (Sp.pt (H.eval (a i)))) (δ : Path b b)
    (b' : P.X.pt (Sp.pt (H.eval (a i)))) (α : Path b' b'),
    (∀ j, (δ j).val = g j) ∧
    (∀ c : (cochain ℚ (P.X.pt (Sp.pt (H.eval (a i))))).E 1, (cochain ℚ _).Cycle c →
      pathEval δ c = pathEval α c) ∧
    P.ReadsLoop (a i) D (y i) (z i) α ∧
    ∀ t, ∀ γ : Path (a i) t, allowed i t γ →
      ∃ (d : P.X.pt (Sp.pt (H.eval t))) (β : Path d d),
        P.TurnsLoop γ α β ∧ P.ReadsLoop t D (y i) (z i + 1) β

/-- The closed radial projection supplies the central representative.
At each positive radius, use the initial chain for the actual radial
loop and the swept chain for any allowed continuation. -/
theorem sweepsTo_turn {T : Type} [TopologicalSpace T]
    (view : P.X.X.pt ℂ → T) (f₀ : I → T) {ε : I} (hε : 0 < ε)
    (g : C(↥(Set.Ioi (0 : I)) × I, P.X.X.pt ℂ)) (f : C(I × I, T))
    (covers : ∀ t j, P.X.π.pt (g (t, j)) = H.seat (H.loc (a (ε * t.val))))
    (closed : ∀ t, g (t, 1) = g (t, 0))
    (proj : ∀ (t : ↥(Set.Ioi (0 : I))) j, f (t.val, j) = view (g (t, j)))
    (init : ∀ j, f (0, j) = f₀ j)
    (tests : ∀ᶠ t in 𝓝[>] (0 : I), ∀ ht : 0 < t,
      P.PairedTrace a D y z allowed (ε * t) (fun j => g (⟨t, ht⟩, j))) :
    Smoothing.SweepsTo P.X P.m a view f₀ (P.TurnSheets a D y z allowed) := by
  refine ⟨ε, hε, g, f, covers, closed, proj, init, ?_⟩
  filter_upwards [tests] with t test
  intro ht
  obtain ⟨b, δ, b', α, hδ, same, hα, hturn⟩ := test ht
  refine ⟨b, δ, hδ, ⟨b, δ, fun _ => rfl, ?_⟩, ?_⟩
  · obtain ⟨pos, chain, seam, read⟩ := hα
    exact ⟨pos, chain, seam, fun c hc => (read c hc).trans (same c hc).symm⟩
  · intro u γ hγ
    obtain ⟨d, β, turn, last⟩ := hturn u γ hγ
    exact ⟨d, β, P.turnsLoop_row γ δ α β same turn, last⟩

end SectionConjecture.LogBound.PlaneTest.MarkedPlane
