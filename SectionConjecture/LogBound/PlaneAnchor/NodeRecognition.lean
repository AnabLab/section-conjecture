import SectionConjecture.LogBound.PlaneAnchor.IncidencePlane
import SectionConjecture.LogBound.PlaneAnchor.MarkedLabels

/-!
# Recognizing a labelled point on the joined curve

For trperiod, Lemma `lem:gen`, C2 of #2721. The projective view is
injective on the joined curve, even where two branches meet.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source

open AlgebraicGeometry CategoryTheory PlaneEquation
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

/-- A point on the joined curve is the labelled node if and only if
its image has the prescribed projective representative. -/
theorem CutLabels.point_iff {H J : Hall} {s₀ : H.Mark}
    {S : PlaneSpread H.A (H.loc s₀).toRingHom} {d : ℕ} {W : S.Source d}
    (r : W.Restriction J) (x : J.Pt) (F : CutLabels r x)
    (z : r.I.Z.pt (J.seat x)) (i : Option ((S.o ⊕ S.a) ⊕ Unit)) :
    PSpace.Rep ((model W.a).incl ((W.m.hom.an _) (r.z.pt z)))
      ![x (r.p.ψ (W.ν (treeIndex _ i) 0)), 1, x (r.p.ψ (W.ν (treeIndex _ i) 2))] ↔
      z = r.I.i.an (J.seat x) (F.nodes i) := by
  constructor
  · intro h
    exact r.planeView_injective x (h.unique (F.reps i))
  · rintro rfl
    exact F.reps i

end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source
