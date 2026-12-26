import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.BettiCoordinates
import OAI.NumberTheory.Transcendence.PeriodRelations.Tame.Operations
import SectionConjecture.LogBound.PlaneAnchor.LoopSquare

/-!
# Swept loops in a marked family

C2 step 5. A marked Betti class restricts from a single class on the
family pulled back to an interval. Sweeping a loop along that interval
does not change its reading on the marked class. The basepoint of the
loop may move, since its two tracks cancel in the boundary of the square.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open AlgebraicGeometry
open OAI.NumberTheory.Transcendence Betti PeriodBounds MarkedSystems GeometricFamilies
open PeriodRelations
open scoped unitInterval

variable {H : Hall} {n : Type} {X : SchFT H.A} (m : Marking H n (Cell.single X) 1)
    {s t : H.Mark} {x : X.pt (H.seat (H.loc s))} {y : X.pt (H.seat (H.loc t))}

/-- It suffices to exhibit a continuous square in the original total
space over the projected path. No choice of trivialization is needed. -/
theorem swept_mark (a : C(I, H.Mark)) (hs : a 0 = s) (ht : a 1 = t)
    (p : Path x x) (q : Path y y) (F : C(I × I, X.X.pt ℂ))
    (hπ : ∀ r u, X.π.pt (F (r, u)) = H.seat (H.loc (a r)))
    (hp : ∀ u, F (0, u) = (p u).val) (hq : ∀ u, F (1, u) = (q u).val)
    (closed : ∀ r, F (r, 1) = F (r, 0)) (j : n) :
    loopValue p (Cell.singleB _ ℚ 1 X (m.b s j)) =
      loopValue q (Cell.singleB _ ℚ 1 X (m.b t j)) := by
  subst s
  subst t
  let γ := (H.seat.comp H.loc).comp a
  let G : C(I × I, Tame.Total X γ) :=
    ⟨fun u => ⟨(F u, u.1), hπ u.1 u.2⟩, (F.continuous.prodMk continuous_fst).subtype_mk _⟩
  obtain ⟨z, hz⟩ := m.flat a j
  let v : cohom ℚ (Tame.Total X γ) 1 := Cell.singleS (SFT.anProbe γ) ℚ 1 X z
  have ev (r : I) : Cell.singleB _ ℚ 1 X (m.b (a r) j) =
      (pull ℚ (Tame.includeFiber X γ r)).H 1 v := by
    rw [← hz r]
    exact Tame.single_ev (R := ℚ) (i := 1) X γ r z
  rw [ev 0, ev 1, loopValue_pull, loopValue_pull]
  refine loopValue_swept _ _ G ?_ ?_ ?_ v
  · intro u
    exact Subtype.ext (Prod.ext (hp u) rfl)
  · intro u
    exact Subtype.ext (Prod.ext (hq u) rfl)
  · intro r
    exact Subtype.ext (Prod.ext (closed r) rfl)

variable [Fintype n] [DecidableEq n]

/-- Reading any rational class on an initially dual loop. -/
theorem repr_of_dual (p : Path x x) (i : n)
    (dual : ∀ j, loopValue p (Cell.singleB _ ℚ 1 X (m.b s j)) = if j = i then 1 else 0)
    (v : (Cell.single X).HB (H.seat (H.loc s)) ℚ 1) :
    loopValue p (Cell.singleB _ ℚ 1 X v) = (m.b s).repr v i := by
  conv_lhs => rw [← (m.b s).sum_repr v]
  simp only [map_sum, map_smul, loopValue_smul, dual]
  simp

/-- A loop initially dual to row `i` stays dual at the second mark,
so it reads coordinate `i` on every rational class there. -/
theorem swept_repr (a : Path s t) (p : Path x x) (q : Path y y)
    (F : C(I × I, X.X.pt ℂ))
    (hπ : ∀ r u, X.π.pt (F (r, u)) = H.seat (H.loc (a r)))
    (hp : ∀ u, F (0, u) = (p u).val) (hq : ∀ u, F (1, u) = (q u).val)
    (closed : ∀ r, F (r, 1) = F (r, 0)) (i : n)
    (dual : ∀ j, loopValue p (Cell.singleB _ ℚ 1 X (m.b s j)) = if j = i then 1 else 0)
    (v : (Cell.single X).HB (H.seat (H.loc t)) ℚ 1) :
    loopValue q (Cell.singleB _ ℚ 1 X v) = (m.b t).repr v i := by
  refine repr_of_dual m (s := t) q i ?_ v
  intro j
  exact (swept_mark m a.toContinuousMap a.source a.target p q F hπ hp hq closed j).symm.trans
    (dual j)

private theorem same_fibre {u v : H.Pt} (e : u = v) {z : X.pt (H.seat u)} (q : Path z z) :
    ∃ z' : X.pt (H.seat v), ∃ q' : Path z' z',
      (∀ i, (q' i).val = (q i).val) ∧
      ∀ w : (Cell.single X).HB (H.seat u) ℚ 1,
        loopValue q' (Cell.singleB _ ℚ 1 X (Marking.remark e w)) =
          loopValue q (Cell.singleB _ ℚ 1 X w) := by
  subst v
  exact ⟨z, q, fun _ => rfl, fun _ => rfl⟩

/-- For a turn the final geometric loop can be given on the original
fibre. Its reading there is the new coordinate of the old class,
identified only by the equality of locations. -/
theorem swept_turn_repr (a : Path s t) (e : H.loc s = H.loc t)
    {x' : X.pt (H.seat (H.loc s))} (p : Path x x) (q : Path x' x')
    (F : C(I × I, X.X.pt ℂ))
    (hπ : ∀ r u, X.π.pt (F (r, u)) = H.seat (H.loc (a r)))
    (hp : ∀ u, F (0, u) = (p u).val) (hq : ∀ u, F (1, u) = (q u).val)
    (closed : ∀ r, F (r, 1) = F (r, 0)) (i : n)
    (dual : ∀ j, loopValue p (Cell.singleB _ ℚ 1 X (m.b s j)) = if j = i then 1 else 0)
    (w : (Cell.single X).HB (H.seat (H.loc s)) ℚ 1) :
    (m.b t).repr (Marking.remark e w) i = loopValue q (Cell.singleB _ ℚ 1 X w) := by
  obtain ⟨z, q', hq', he⟩ := same_fibre (X := X) e q
  exact (swept_repr m a p q' F hπ hp (fun u => (hq u).trans (hq' u).symm)
    closed i dual (Marking.remark e w)).symm.trans (he w)

end SectionConjecture.LogBound.PlaneAnchor.Smoothing
