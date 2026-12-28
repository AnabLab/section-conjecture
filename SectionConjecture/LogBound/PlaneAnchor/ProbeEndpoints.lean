import SectionConjecture.LogBound.PlaneAnchor.IntoProbe
import SectionConjecture.LogBound.PlaneAnchor.ProbeValues

/-!
# Endpoint models for the radial probe

The family over the segment is the ambient one. The two endpoint
models can be different Cartesian pullbacks of it. Work with the
actual comparison maps, keeping the ends at one and zero in that order.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks

open AlgebraicGeometry
open OAI.NumberTheory.Transcendence Betti PeriodRelations
open scoped unitInterval

variable {S : Scheme.{0}} {A : SFT S} {γ : C(I, S.pt ℂ)}
    {E O X Y T R : Type} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace T] [TopologicalSpace O] [Ring R]
    {t : I} {old : C(O, X)} {near : C(O, Y)} {cone : C(E × I × Circle, X)}
    {neck : C(E × I × Circle, Y)} {node : C(E, X)}

/-- One diagram for all choices of coefficients and total classes.
The space T may be the pullback of the local model to the segment. -/
structure Probe (P : Pinch old near cone neck node t) (A : SFT S) (γ : C(I, S.pt ℂ))
    (s : C(Y, A.pt (γ 1))) (r : C(X, A.pt (γ 0))) (T : Type) [TopologicalSpace T] where
  p : C(Y, T)
  q : C(X, T)
  map : C(T, Tame.Total A γ)
  motion : p.Homotopic (q.comp P.f)
  smooth : map.comp p = (Tame.includeFiber A γ 1).comp s
  central : map.comp q = (Tame.includeFiber A γ 0).comp r

namespace Probe

variable {P : Pinch old near cone neck node t}
    {s : C(Y, A.pt (γ 1))} {r : C(X, A.pt (γ 0))} (D : Probe P A γ s r T)

include D

/-- The two restrictions of one class, in the actual models of the
smooth and central fibres. -/
theorem restrict (z : cohom R (Tame.Total A γ) 1) :
    pullH R s 1 (pullH R (Tame.includeFiber A γ 1) 1 z) =
      pullH R P.f 1 (pullH R r 1 (pullH R (Tame.includeFiber A γ 0) 1 z)) := by
  rw [← pullH_comp_apply, ← pullH_comp_apply R (Tame.includeFiber A γ 0),
    ← D.smooth, ← D.central, pullH_comp_apply, pullH_comp_apply R D.map D.q]
  exact P.restrictions D.motion (pullH R D.map 1 z)

/-- Apply the restriction result using the endpoint equalities of a
chart class. Its lift to the interval need not be unique. -/
theorem endpoints {u : cohom R (A.pt (γ 1)) 1} {v : cohom R (A.pt (γ 0)) 1}
    (z : cohom R (Tame.Total A γ) 1)
    (hu : pullH R (Tame.includeFiber A γ 1) 1 z = u)
    (hv : pullH R (Tame.includeFiber A γ 0) 1 z = v) :
    pullH R s 1 u = pullH R P.f 1 (pullH R r 1 v) := by
  rw [← hu, ← hv]
  exact D.restrict z

end Probe
end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks
