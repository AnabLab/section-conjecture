import SectionConjecture.LogBound.PlaneAnchor.CollapseTower
import SectionConjecture.LogBound.PlaneAnchor.CompareMarking
import SectionConjecture.LogBound.PlaneAnchor.FiniteCollapse

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.SectionFrame

open AlgebraicGeometry
open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open OAI.NumberTheory.Transcendence.IteratedPeriods.Etale Smoothing.CollapseTower

/-- Use the same marked collapse for its rational matrix and for every finite square.
The domain marking on the singular fibre carries the transport of the contracted cone. -/
theorem collapse_of_marks [Tangent.Current] [ArtinKit] [BettiMarkingLaws]
    {S J : Hall} {E : Tangent.Edge S.A J.A}
    {n c y : Type} [DecidableEq n] [Fintype n] [DecidableEq c] [Fintype c]
    (F : SectionFrame E n c y) (C₀ : Panel 2 S c) (D : ArithmeticSystem 2 J n)
    {Z : SchFT S.A} {V : SchFT J.A}
    (m : Marking S c (Cell.single Z) 1) (d : Marking J n (Cell.single V) 1)
    (hm : m.DefinesArithmeticTransport C₀.toArithmeticSystem)
    (hd : d.DefinesArithmeticTransport D)
    (l : ∀ s, (Cell.single Z).Leg (S.port (S.loc s)))
    (k : ∀ s, (Cell.single V).Leg (J.port (J.loc ((F.ray s).lift 1))))
    (pinch : ∀ s, C(V.pt (J.seat (J.loc ((F.ray s).lift 1))), Z.pt (S.seat (S.loc s))))
    (matrix : ∀ s, Expresses (F.collapse s) (pullCell (pinch s) 1 ℚ ∘ m.b s)
      (d.b ((F.ray s).lift 1)))
    (finite : ∀ s t (r : S.Route (S.loc s) (S.loc t)) b x,
      (hd.ready.transportTower 2 1 (k s) (k t) ((F.ray s).up (F.ray t) r)).f b
        ((towerHom (l s) (k s) (pinch s) 2 1).f b x) =
      (towerHom (l t) (k t) (pinch t) 2 1).f b
        ((hm.ready.transportTower 2 1 (l s) (l t) r).f b x)) :
    F.CollapseLaw C₀ D := by
  have columns (s : S.Mark) : Expresses ((F.collapse s).map (algebraMap ℚ ℚ_[2]))
      ((towerHom (l s) (k s) (pinch s) 2 1).rat ∘ m.et 2 s (l s))
      (d.et 2 ((F.ray s).lift 1) (k s)) :=
    ((matrix s).mapₛₗ ((k s).arrow.etLift 2 1
      (Cell.pt_idC (J.seat (J.loc ((F.ray s).lift 1)))))).congr_left
        fun j => (towerHom_rat (l s) (k s) (pinch s) 2 1 (m.b s j)).symm
  exact F.collapse_law C₀ D
    (fun s => (l s).cell.etTower 2 1)
    (fun s => (k s).cell.etTower 2 1)
    (fun s => towerHom (l s) (k s) (pinch s) 2 1)
    (fun s t r => hm.ready.transportTower 2 1 (l s) (l t) r)
    (fun s t r => hd.ready.transportTower 2 1 (k s) (k t) ((F.ray s).up (F.ray t) r))
    finite (fun s => m.et 2 s (l s)) (fun s => d.et 2 ((F.ray s).lift 1) (k s))
    (fun s => Relative.CompareMarking.et_independent (p := 2) d ((F.ray s).lift 1) (k s))
    columns
    (fun s t r => Relative.CompareMarking.tr_expresses hm s t r (l s) (l t))
    (fun s t r => Relative.CompareMarking.tr_expresses hd
      ((F.ray s).lift 1) ((F.ray t).lift 1) ((F.ray s).up (F.ray t) r) (k s) (k t))

end SectionConjecture.LogBound.PlaneAnchor.SectionFrame
