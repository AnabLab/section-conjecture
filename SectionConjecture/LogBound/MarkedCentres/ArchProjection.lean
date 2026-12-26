import SectionConjecture.LogBound.MarkedCentres.Identity


/-!
# The moving division point at the selected infinite place

Trmark 119–141 and trchoice 46–60. The complex location on the
shrinking boxes is precisely the projection of the ordinary
algebraic division point at the selected embedding.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open SAV Filter Topology
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {σ ρ : Type} {a : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero a}
  {α : Rate T.forms} {K : IntermediateField ℚ k} {n : ℕ}
  {H : D.ListOnOpen z α K n}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t i q : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws Marking AGp.Mark
attribute [local instance] Packet.ground Packet.tower

variable [Algebra f.π.F ℂ]

open AffinePackets.Graph.Extensions CategoryTheory AlgebraicGeometry Limits

namespace MarkedCentres

omit [CharZero k] in
private theorem project {P : Projector G p} [Algebra P.F ℂ]
    {L : Type} [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L] [Algebra P.F L]
    (ι : k →+* qbar) (τ : qbar →+* ℂ) (φ : L →ₐ[P.F] ℂ)
    (q : P.A.Point L) (Q : (target P).Point k)
    (h : Spec.map (CommRingCat.ofHom (subq L)) ≫ (Additive.toMul q).left =
      Spec.map (CommRingCat.ofHom ι) ≫ (Additive.toMul Q).left ≫
        pullback.fst P.A.sch.hom (ground P))
    (he : φ.toRingHom = τ.comp (subq L)) :
    Spec.map (CommRingCat.ofHom (τ.comp ι)) ≫ (Additive.toMul Q).left ≫
        pullback.fst P.A.sch.hom (ground P) =
      (Additive.toMul ((points P.A ℂ).symm (points P.A ℂ (P.A.map φ q)))).left := by
  rw [← spec_map_comp_eq (f := ι) (g := τ) rfl, Category.assoc, ← h,
    ← Category.assoc, spec_map_comp_eq he.symm, AddEquiv.symm_apply_apply]
  rfl

variable {P : Packet r E D B W t i q} {a : P.Label} (C : Centre P a H)

/-- Apply this with the restriction `MarkedLimits.arch_eq` to obtain
the complex projection on the original sample field. -/
theorem Centre.arch_projection (τ : qbar →+* ℂ) (φ : P.point.C.sample.s.L →ₐ[f.π.F] ℂ)
    (he : φ.toRingHom = τ.comp (subq P.point.C.sample.s.L)) :
    Spec.map (CommRingCat.ofHom (τ.comp C.ext.toQ)) ≫
      (Additive.toMul (l.T.toChart.point (C.g.q (r.level i)))).left ≫
        pullback.fst f.π.A.sch.hom (ground f.π.toProjector) =
      (Additive.toMul ((points f.π.A ℂ).symm (points f.π.A ℂ (f.π.A.map φ
        (P.point.Z.points.divisionList P.point.C.sample.s P.readings.shift a))))).left :=
  project (P := f.π.toProjector) C.ext.toQ τ φ _ _ C.ordinary_point he

end MarkedCentres
end
end SectionConjecture.LogBound
