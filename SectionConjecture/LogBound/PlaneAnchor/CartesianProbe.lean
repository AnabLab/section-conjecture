import SectionConjecture.LogBound.PlaneAnchor.ProbeEndpoints
import OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.Comparison

/-!
# Cartesian endpoint comparison for a fixed chart class

Read the ambient class first, then pull it to the actual model of each
endpoint. The resulting identity is in finite cohomology with the
chosen legs, before passage to any tower.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks.Probe

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence Betti PeriodRelations IteratedPeriods.Etale
open scoped unitInterval

variable {S V W : Scheme.{0}} {A : SFT S} {γ : C(I, S.pt ℂ)}
    {X : SFT V} {Y : SFT W} {x : V.pt ℂ} {y : W.pt ℂ}
    {f : V ⟶ S} {g : W ⟶ S} {a : SFT.Cart f X A} {b : SFT.Cart g Y A}
    {h₀ : f.pt x = γ 0} {h₁ : g.pt y = γ 1}
    {E O T : Type} [TopologicalSpace E] [TopologicalSpace T] [TopologicalSpace O]
    {t : I} {old : C(O, X.pt x)} {near : C(O, Y.pt y)}
    {cone : C(E × I × Circle, X.pt x)} {neck : C(E × I × Circle, Y.pt y)}
    {node : C(E, X.pt x)} {P : Pinch old near cone neck node t}
    (D : Probe P A γ (b.an h₁) (a.an h₀) T)

include D

/-- Restrict the common total class to both Cartesian endpoint models.
The last two hypotheses are the comparison identities for the chart legs. -/
theorem cartesian {R : Type} [Ring R]
    {v : (Cell.single A).HB (γ 0) R 1} {u : (Cell.single A).HB (γ 1) R 1}
    (z : cohom R (Tame.Total A γ) 1)
    (hv : pullH R (Tame.includeFiber A γ 0) 1 z = Cell.singleB _ R 1 A v)
    (hu : pullH R (Tame.includeFiber A γ 1) 1 z = Cell.singleB _ R 1 A u)
    {v' : (Cell.single X).HB x R 1} {u' : (Cell.single Y).HB y R 1}
    (ev : v' = (Cell.Along.singleCart a).pullB R 1 h₀ v)
    (eu : u' = (Cell.Along.singleCart b).pullB R 1 h₁ u) :
    Cell.singleB _ R 1 Y u' = pullH R P.f 1 (Cell.singleB _ R 1 X v') := by
  rw [ev, eu, Cell.Along.singleB_pullB_cart, Cell.Along.singleB_pullB_cart]
  exact D.endpoints z hu hv

/-- At a fixed level identify the class on the chosen smooth leg
with the image of the class on the central leg. The map c can be the
corresponding level of the collapse tower. -/
theorem leg [ArtinKit] (m : ℕ) [NeZero m]
    (l : (Cell.single X).Leg (Arch.toGeomPt x))
    (r : (Cell.single Y).Leg (Arch.toGeomPt y))
    (c : l.cell.Het (ZMod m) 1 → r.cell.Het (ZMod m) 1)
    (hc : ∀ d, Cell.singleB y (ZMod m) 1 Y
        ((Cell.single Y).relEB (ZMod m) 1 y (r.stalk _ _ (c d))) =
      pullH (ZMod m) P.f 1 (Cell.singleB x (ZMod m) 1 X
        ((Cell.single X).relEB (ZMod m) 1 x (l.stalk _ _ d))))
    {v : (Cell.single A).HB (γ 0) (ZMod m) 1} {u : (Cell.single A).HB (γ 1) (ZMod m) 1}
    (z : cohom (ZMod m) (Tame.Total A γ) 1)
    (hv : pullH _ (Tame.includeFiber A γ 0) 1 z = Cell.singleB _ _ 1 A v)
    (hu : pullH _ (Tame.includeFiber A γ 1) 1 z = Cell.singleB _ _ 1 A u)
    (d : l.cell.Het (ZMod m) 1) (e : r.cell.Het (ZMod m) 1)
    (ev : (Cell.single X).relEB (ZMod m) 1 x (l.stalk _ _ d) =
      (Cell.Along.singleCart a).pullB _ 1 h₀ v)
    (eu : (Cell.single Y).relEB (ZMod m) 1 y (r.stalk _ _ e) =
      (Cell.Along.singleCart b).pullB _ 1 h₁ u) :
    e = c d := by
  apply (r.stalk (ZMod m) 1).injective
  apply (bijective_relEB (A := Cell.single Y) 1 m y).injective
  apply (Cell.singleB y (ZMod m) 1 Y).injective
  exact (D.cartesian z hv hu ev eu).trans (hc d).symm

end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks.Probe
