import SectionConjecture.LogBound.MarkedCentres.ArchProjection
import SectionConjecture.LogBound.TraceCharts.PointOver
import SectionConjecture.LogBound.TraceCharts.TargetEvaluation

/-!
# The fixed argument on the common chart

Trperiod 982–1013 and trmean 316–323. At the chosen infinite
embedding, the fixed argument is the target point at the lifted
division representative, before adding the displacement.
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

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws Marking AGp.Mark
attribute [local instance] Packet.ground Packet.tower

open AffinePackets.Graph.Extensions CategoryTheory AlgebraicGeometry Limits

namespace MarkedCentres

open TraceCharts Trace

section Pair

variable {k : Type} [Field k] {G : AbVar k} (T : OriginChart G)
    {A N : Type} [CommRing A] [Algebra k A] [CommRing N]

/-- Undo the single automorphism of the tape in both arguments.
This also constructs the complex point of the pair chart. -/
theorem exists_pair_reading [Algebra k ℂ] (τ : qbar →+* ℂ) (ι : k →+* qbar)
    (hι : algebraMap k ℂ = τ.comp ι)
    (g : qbar ≃ₐ[ℚ] qbar) (left right : T.R →ₐ[k] A) (inc : A →+* N)
    (qb : N →+* qbar) (v : T.R →ₐ[k] k)
    (hl : qb.comp (inc.comp left.toRingHom) =
      (g.symm.toRingEquiv.toRingHom.comp ι).comp v.toRingHom)
    (hr : qb.comp (inc.comp right.toRingHom) =
      (g.symm.toRingEquiv.toRingHom.comp ι).comp T.origin.toRingHom) :
    ∃ x : A →ₐ[k] ℂ, ((τ.comp g.toRingEquiv.toRingHom).comp qb).comp inc = x.toRingHom ∧
      x.comp right = T.atZero ℂ ∧ (x.comp left).toRingHom = (τ.comp ι).comp v.toRingHom := by
  let f := ((τ.comp g.toRingEquiv.toRingHom).comp qb).comp inc
  have h (j : T.R →ₐ[k] A) (u : T.R →ₐ[k] k)
      (hj : qb.comp (inc.comp j.toRingHom) =
        (g.symm.toRingEquiv.toRingHom.comp ι).comp u.toRingHom) :
      f.comp j.toRingHom = (τ.comp ι).comp u.toRingHom := by
    unfold f
    rw [RingHom.comp_assoc, RingHom.comp_assoc, hj]
    exact RingHom.ext fun z => congrArg τ (g.apply_symm_apply _)
  have h₁ := h left v hl
  have h₂ := h right T.origin hr
  let x : A →ₐ[k] ℂ := ⟨f, fun a => by
    have ha := RingHom.congr_fun h₁ (algebraMap k T.R a)
    change f (left (algebraMap k T.R a)) = (τ.comp ι) (v (algebraMap k T.R a)) at ha
    rw [left.commutes, v.commutes, ← hι] at ha
    exact ha⟩
  rw [← hι] at h₂
  exact ⟨x, rfl, AlgHom.ext (fun z => RingHom.congr_fun h₂ z), h₁⟩

end Pair

section Model

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} (P : Projector G p) [Algebra P.F ℂ]

private theorem arch_ground {L : Type} [Field L] [CharZero L]
    [Algebra.IsAlgebraic ℚ L] [Algebra P.F L]
    {ψ : L →ₐ[P.F] ℂ_[p]} (e : Extension k ψ.toRingHom)
    (τ : qbar →+* ℂ) (φ : L →ₐ[P.F] ℂ) (he : φ.toRingHom = τ.comp (subq L)) :
    (τ.comp e.toQ).comp P.incl = algebraMap P.F ℂ := by
  refine RingHom.ext fun t => ?_
  let z := algebraMap P.F L t
  have h : e.toK z = P.incl t := by
    apply (algebraMap k ℂ_[p]).injective
    exact (DFunLike.congr_fun e.local_eq z).trans
      ((ψ.commutes t).trans (P.compatible t).symm)
  change τ (e.toQ (P.incl t)) = _
  rw [← h]
  exact (congrArg τ (DFunLike.congr_fun e.marked z)).trans
    ((DFunLike.congr_fun he z).symm.trans (φ.commutes t))

private theorem point_of_projection [Algebra k ℂ]
    (hincl : (algebraMap k ℂ).comp P.incl = algebraMap P.F ℂ)
    (T : OriginChart (target P)) (θ : k →+* ℂ)
    (u : T.R →ₐ[k] k) (L : T.R →ₐ[k] ℂ)
    (hL : L.toRingHom = θ.comp u.toRingHom)
    (Q : PeriodBoxes.Origin P.A P.a) (v : Space P.a)
    (y : (model P.A).pt (Vertical.base P.F ℂ))
    (hv : (model P.A).exp (Vertical.base P.F ℂ) (Q.lie v) = y)
    (h : Sp.map θ ≫ (Additive.toMul (T.point u)).left ≫
      pullback.fst P.A.sch.hom (ground P) =
        (Additive.toMul ((points P.A ℂ).symm y)).left) :
    T.point L = pointAt hincl (targetCart P) Q.lie v := by
  rw [pointAt, hv, ← (points P.A ℂ).apply_symm_apply y]
  apply (projection_iff_pointOver hincl (targetCart P) _ _).mp
  change (Sp.map L.toRingHom ≫ T.inclusion.left) ≫
    pullback.fst P.A.sch.hom (ground P) = _
  rw [hL, Sp.map_comp, Category.assoc, Category.assoc]
  exact h

end Model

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

variable [Algebra f.π.F ℂ]

variable {P : Packet r E D B W t i q} {a : P.Label} (C : Centre P a H)

/-- The embedding used on this ordinary chart restricts to the
specified ground embedding of the division point. -/
theorem Centre.arch_incl (τ : qbar →+* ℂ) (φ : P.point.C.sample.s.L →ₐ[f.π.F] ℂ)
    (he : φ.toRingHom = τ.comp (subq P.point.C.sample.s.L)) :
    (τ.comp C.ext.toQ).comp f.π.incl = algebraMap f.π.F ℂ :=
  arch_ground f.π.toProjector C.ext τ φ he

/-- The fixed chart point at the common reading is precisely the
point of the chosen lift, for any representative with this exponential. -/
theorem Centre.left_period [Algebra k ℂ]
    (hincl : (algebraMap k ℂ).comp f.π.incl = algebraMap f.π.F ℂ)
    (τ : qbar →+* ℂ) (φ : P.point.C.sample.s.L →ₐ[f.π.F] ℂ)
    (he : φ.toRingHom = τ.comp (subq P.point.C.sample.s.L))
    (Q : PeriodBoxes.Origin f.π.A f.π.a) (v : Space f.π.a)
    (hv : (model f.π.A).exp (Vertical.base f.π.F ℂ) (Q.lie v) =
      points f.π.A ℂ (f.π.A.map φ
        (P.point.Z.points.divisionList P.point.C.sample.s P.readings.shift a)))
    (L : l.T.R →ₐ[k] ℂ)
    (hL : L.toRingHom = (τ.comp C.ext.toQ).comp (C.g.q (r.level i)).toRingHom) :
    l.T.point L = pointAt hincl (targetCart f.π.toProjector) Q.lie v :=
  point_of_projection f.π.toProjector hincl l.T (τ.comp C.ext.toQ)
    (C.g.q (r.level i)) L hL Q v _ hv (C.arch_projection τ φ he)

end MarkedCentres
end
end SectionConjecture.LogBound
