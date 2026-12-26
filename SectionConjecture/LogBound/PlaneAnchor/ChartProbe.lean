import SectionConjecture.LogBound.PlaneAnchor.CartesianProbe
import SectionConjecture.LogBound.PlaneAnchor.ProbeRestriction

/-!
# Finite collapse on one lifted chart

The endpoint restrictions can use arbitrary legs on either Cartesian
model. The interval and the chart can depend on the input class.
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

/-- At an arbitrary nonzero level, the two restrictions of a single
ambient chart class are related by the finite collapse map. The two
equalities of Betti classes are the comparisons supplied by chart_leg. -/
theorem chart [ArtinKit]
    (U : S.EtChart) (q : U.left ⟶ Sp ℚ) [IsSFT q]
    (lift : ∀ t, (Arch.toGeomPt (γ t)).Lift U.hom)
    (hl : Continuous (fun t => (⟨(lift t).hom⟩ : U.left.pt ℂ)))
    (m : ℕ) [NeZero m] (z : ((Cell.single A).bch U.hom).Het (ZMod m) 1)
    (l : (Cell.single X).Leg (Arch.toGeomPt x))
    (r : (Cell.single Y).Leg (Arch.toGeomPt y))
    (c : l.cell.Het (ZMod m) 1 → r.cell.Het (ZMod m) 1)
    (hc : ∀ d, Cell.singleB y (ZMod m) 1 Y
        ((Cell.single Y).relEB (ZMod m) 1 y (r.stalk _ _ (c d))) =
      pullH (ZMod m) P.f 1 (Cell.singleB x (ZMod m) 1 X
        ((Cell.single X).relEB (ZMod m) 1 x (l.stalk _ _ d))))
    (d : l.cell.Het (ZMod m) 1) (e : r.cell.Het (ZMod m) 1)
    (ev : (Cell.single X).relEB (ZMod m) 1 x (l.stalk _ _ d) =
      (Cell.Along.singleCart a).pullB _ 1 h₀
        ((Cell.single A).relEB (ZMod m) 1 (γ 0)
          (Cell.chartHet (A := Cell.single A) U z (Arch.toGeomPt (γ 0)) (lift 0))))
    (eu : (Cell.single Y).relEB (ZMod m) 1 y (r.stalk _ _ e) =
      (Cell.Along.singleCart b).pullB _ 1 h₁
        ((Cell.single A).relEB (ZMod m) 1 (γ 1)
          (Cell.chartHet (A := Cell.single A) U z (Arch.toGeomPt (γ 1)) (lift 1)))) :
    e = c d := by
  obtain ⟨total, ht, -⟩ := probe_restriction A U q γ lift hl m z
  exact D.leg m l r c hc total (ht 0) (ht 1) d e ev eu

end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks.Probe
