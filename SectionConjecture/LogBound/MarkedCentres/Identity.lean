import SectionConjecture.LogBound.MarkedCentres.Centre
import SectionConjecture.LogBound.MarkedCentres.Geometric

/-!
# The two exact marked identities

Use the reference branch at (12.4) and its original marked
field. The algebraic point in (12.5) and the closed tuple have
one embedding in common.
-/

namespace SectionConjecture.LogBound.MarkedCentres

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

variable {P : Packet r E D B W t i q} {a : P.Label} (C : Centre P a H)

omit [IsAlgClosed k] in
/-- The coordinates of the closed sample computed in k are the
ones used to define the ordinary centre. -/
theorem Centre.input (b : (c.s ⊕ c.t) ⊕ Fin (model G).dim) :
    C.ext.toK (r.closedTuple E i P.point.Z.B P.point.C.sample.s b) =
      C.v.g (D.inputSlot b) := by
  apply (algebraMap k ℂ_[p]).injective
  refine (DFunLike.congr_fun C.ext.local_eq _).trans ((C.agrees.2.1 b).trans ?_)
  exact DFunLike.congr_fun C.v.completion.symm _

omit [IsAlgClosed k] in
/-- Evaluating at the ordinary embedding recovers the original
closed tuple exactly. -/
theorem Centre.ordinary_input (b : (c.s ⊕ c.t) ⊕ Fin (model G).dim) :
    C.ext.toQ (C.v.g (D.inputSlot b)) =
      subq P.point.C.sample.s.L (r.closedTuple E i P.point.Z.B P.point.C.sample.s b) := by
  exact (congrArg C.ext.toQ (Centre.input C b).symm).trans
    (DFunLike.congr_fun C.ext.marked _)

open CategoryTheory AlgebraicGeometry Limits

omit [IsAlgClosed k] in
/-- The intermediate division point retained in (12.5) maps
to the division list at the specified alternative. The identity
is already true over the ordinary algebraic closure. -/
theorem Centre.ordinary_point :
    Spec.map (CommRingCat.ofHom (subq P.point.C.sample.s.L)) ≫
        (Additive.toMul (P.point.Z.points.divisionList P.point.C.sample.s
          P.readings.shift a)).left =
      Spec.map (CommRingCat.ofHom C.ext.toQ) ≫
        (Additive.toMul (l.T.toChart.point (C.g.q (r.level i)))).left ≫
          pullback.fst f.π.A.sch.hom (ground f.π.toProjector) := by
  have hp := (l.T.toChart.map_point (Algebra.ofId k ℂ_[p]) (C.g.q (r.level i))).trans
    (congrArg l.T.toChart.point (C.g.chosen (r.level i)))
  exact ordinary (P := f.π.toProjector) C.ext _ _ C.φ rfl
    (C.agrees.2.2.trans (congrArg (down f.π.toProjector) hp.symm))

end
end SectionConjecture.LogBound.MarkedCentres
