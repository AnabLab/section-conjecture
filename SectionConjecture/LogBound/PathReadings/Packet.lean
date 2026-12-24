import SectionConjecture.LogBound.PathReadings.Observed

/-!
# The algebraic graph at the nominated alternative

Proposition 12.1 and (12.5). The marked short root must be over
the projection of the selected ordinary list.
-/

namespace SectionConjecture.LogBound.PathReadings

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {σ ρ : Type} {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {α : Rate T.forms} {K : IntermediateField ℚ k} {e : ℕ}
  {H : D.ListOnOpen z α K e}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t i : ℕ}
  {q : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open MarkedCentres
variable {P : Packet r E D B W t i q} {a : P.Label} (C : Centre P a H)

open Marking PathCoordinates
open AffinePackets.Graph.Extensions
attribute [local instance] PathReadings.base

/-- The value of the section at the ordinary intermediate
division, before adding the torsion translate. -/
def sectionValue : l.φ.W.family.B k :=
  l.φ.W.family.map (C.g.q (r.level i)) l.sectionAtZero.val

/-- The actual marked short root on the closed sample. -/
def alternative (P : Packet r E D B W t i q) (a : P.Label) :
    f.π.A.Point P.point.C.sample.s.L :=
  P.point.Z.points.alternative P.point.C.sample.s P.readings.shift a

/-- The full tuple of cycles in the closed sample field. -/
def cycles (P : Packet r E D B W t i q) (v : Records (2 * f.π.a) P.point.T.n) :
    f.π.A.Point P.point.C.sample.s.L :=
  f.π.A.map (specialization P.point.C.sample.s) (P.point.Z.points.b v)

omit [IsAlgClosed k] in
/-- The marked alternative is a division of the projection of
the very section value used for the ordinary equations. -/
theorem root_eq :
    f.π.A.map (source f.π.toProjector C.ext) (P.point.T.N • alternative P a) =
      proj f.π.toProjector l.φ.W.family (sectionValue C) := by
  have hp := (l.T.toChart.map_point (Algebra.ofId k ℂ_[p]) (C.g.q (r.level i))).trans
    (congrArg l.T.toChart.point (C.g.chosen (r.level i)))
  have he := at_centre f.π.toProjector C.ext
    (P.point.Z.points.divisionList P.point.C.sample.s P.readings.shift a)
    (l.T.toChart.point (C.g.q (r.level i)))
    (C.agrees.2.2.trans (congrArg (down f.π.toProjector) hp.symm))
  exact he.trans (congrArg (arithmetic f.π.toProjector)
    (l.sectionAtZero.toSection.at_point (C.g.q (r.level i))).symm)

end
end SectionConjecture.LogBound.PathReadings
