import SectionConjecture.LogBound.MarkedCentres.ArchProjection
import SectionConjecture.LogBound.MarkedCentres.Conjugate
import SectionConjecture.LogBound.TraceCharts.ProjectionTests

/-!
# The projected point of a rebased centre

Trmark 119–141, 437–462. Use the embedding of any one label for the
whole sample. Keep the original projection at the correct division
point for every infinite place extending the active restriction.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.MarkedCentres

open IntermediateField OAI.NumberTheory.Transcendence PeriodBounds.ExactCosts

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

variable {P : Packet r E D B W t i q} (C : ∀ a : P.Label, Centre P a H)

open CategoryTheory AlgebraicGeometry Limits TraceCharts

omit [IsAlgClosed k] in
/-- The two embeddings agree on the number field defining the target. -/
theorem common_incl (a a₀ : P.Label) :
    (C a).ext.toQ.comp f.π.incl = (C a₀).ext.toQ.comp f.π.incl := by
  refine RingHom.ext fun z => ?_
  have hz : algebraMap k ℂ_[p] (f.π.incl z) ∈ Stages.fixedField f E := by
    rw [f.π.compatible]
    exact (Stages.fixedField f E).algebraMap_mem z
  exact ((C a).ext.common (C a).agrees.1 _ hz).trans
    ((C a₀).ext.common (C a₀).agrees.1 _ hz).symm

variable [Algebra f.π.F ℂ]

local notation "π₀" => pullback.fst f.π.A.sch.hom (ground f.π.toProjector)

omit [IsAlgClosed k] in
/-- Use the ordinary point at the original label and the transported
point at the reference label, without changing the chosen embedding. -/
theorem transported_projection (a a₀ : P.Label) {t₀ : Finset l.T.R}
    (ht : ∀ (u v : l.T.R →+* ℂ),
      (u.comp (algebraMap k l.T.R)).comp f.π.incl =
        (v.comp (algebraMap k l.T.R)).comp f.π.incl →
      (∀ z ∈ t₀, u z = v z) →
      Spec.map (CommRingCat.ofHom u) ≫ l.T.emb ≫ π₀ =
        Spec.map (CommRingCat.ofHom v) ≫ l.T.emb ≫ π₀)
    (v : l.T.R →ₐ[k] k) (hv : ∀ z ∈ t₀,
      (C a).ext.toQ ((C a).g.q (r.level i) z) = (C a₀).ext.toQ (v z))
    (τ : qbar →+* ℂ) (φ : P.point.C.sample.s.L →ₐ[f.π.F] ℂ)
    (he : φ.toRingHom = τ.comp (subq P.point.C.sample.s.L)) :
    Spec.map (CommRingCat.ofHom (τ.comp (C a₀).ext.toQ)) ≫
        (Additive.toMul (l.T.toChart.point v)).left ≫ π₀ =
      (Additive.toMul ((points f.π.A ℂ).symm (points f.π.A ℂ (f.π.A.map φ
        (P.point.Z.points.divisionList P.point.C.sample.s P.readings.shift a))))).left := by
  refine Eq.trans ?_ ((C a).arch_projection τ φ he)
  exact (projection_eq f.π.toProjector l.T (χ := τ.comp (C a).ext.toQ)
    (ψ := τ.comp (C a₀).ext.toQ)
    (congrArg (fun j => τ.comp j) (common_incl C a a₀))
    (x := (C a).g.q (r.level i)) (y := v) ht (fun z hz => congrArg τ (hv z hz))).symm

end SectionConjecture.LogBound.MarkedCentres
