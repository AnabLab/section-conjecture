import SectionConjecture.LogBound.LocalSplitting.ChartConnector
import SectionConjecture.LogBound.Division.Fractions
import OAI.NumberTheory.Transcendence.Geo.An.Smooth
import Mathlib.AlgebraicGeometry.Group.Smooth

/-!
# The common leg in the principal open of the geometric projector

The complex point on the model need only lie sufficiently close to zero.
Specialize the open chart to the principal open of the origin chart,
so that all the finite tests may involve the actual denominator.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LocalSplitting.Receiver.Pullback

open AlgebraicGeometry CategoryTheory Limits Filter Topology OAI.NumberTheory.Transcendence
open SAV AV Vertical Projection Projection.Geometry Counterexample.Coordinates Analytic Division
attribute [local instance] completedAlgebra

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} (P : Projector G p) [Algebra P.F ℂ] [CharZero k] [Algebra.IsAlgebraic ℚ k]
  {A : Type} [CommRing A] [Algebra k A]

/-- Paths in a chart of the target with a prescribed complex embedding. -/
theorem projector_connector [Algebra ℤ A] (j : Sp A ⟶ (target P).sch.left) [IsOpenImmersion j]
    (hj : j ≫ (target P).sch.hom = Sp.map (algebraMap k A))
    (a : A →ₐ[k] k) (ha : Sp.map a.toRingHom ≫ j = (Additive.toMul (0 : (target P).Point k)).left)
    (S : Finset A) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ u in 𝓝 (0 : (model P.A).pt (Vertical.base P.F ℂ)),
      ∀ (ψ : k →+* ℂ) (v : A →ₐ[k] k),
        ψ.comp P.incl = algebraMap P.F ℂ →
        Sp.map (ψ.comp v.toRingHom) ≫ j ≫ pullback.fst P.A.sch.hom (Projection.Geometry.ground P) =
          (Additive.toMul ((points P.A ℂ).symm u)).left →
        ∃ q : C(unitInterval, Sol (algebraMap ℤ ℂ) A),
          (q 0).toRingHom = ψ.comp a.toRingHom ∧ (q 1).toRingHom = ψ.comp v.toRingHom ∧
          ∀ t, ∀ r ∈ S, dist (q t r) (ψ (a r)) < ε := by
  let : Algebra P.F k := P.incl.toAlgebra
  let : Algebra P.F A := ((algebraMap k A).comp P.incl).toAlgebra
  have : IsScalarTower P.F k A := .of_algebraMap_eq' rfl
  have : IsScalarTower ℚ P.F k := .of_algebraMap_eq' (RingHom.ext_rat _ _)
  have := Algebra.IsAlgebraic.tower_top (K := ℚ) (A := k) P.F
  let c := (Additive.toMul (0 : P.A.Point P.F)).left
  let y : (model P.A).pt (Vertical.base P.F ℂ) := 0
  have hy : y.val = c.pt (Sp.pt (algebraMap P.F ℂ)) := by
    apply Scheme.pt.ext
    change (Additive.toMul ((points P.A ℂ).symm 0)).left = _
    rw [map_zero]
    exact congrArg (fun z : P.A.Point ℂ => (Additive.toMul z).left)
      (P.A.map (Algebra.ofId P.F ℂ)).map_zero.symm
  have h : IsPullback (pullback.fst P.A.sch.hom (Projection.Geometry.ground P)) (target P).sch.hom
      P.A.sch.hom (Sp.map (algebraMap P.F k)) := IsPullback.of_hasPullback ..
  have : GrpObj (Over.mk P.A.sch.hom) := inferInstanceAs (GrpObj P.A.sch)
  have : Smooth P.A.sch.hom := smooth_of_grpObj P.A.sch.hom
  let : LocallyPathConnectedSpace (P.A.sch.hom.An (Sp.pt (algebraMap P.F ℂ))) := CManifold.lpc _
  have close := chart_connector (algebraMap P.F ℂ) h j hj a c (by
    rw [← Category.assoc, ha]
    exact projected_zero P) y hy S pos
  filter_upwards [close] with u path ψ v ground proj
  let b : Sol (algebraMap P.F ℂ) A := ⟨ψ.comp v.toRingHom, fun r => by
    change ψ (v (algebraMap k A (P.incl r))) = _
    rw [v.commutes]
    exact RingHom.congr_fun ground r⟩
  obtain ⟨q, start, finish, inside⟩ := path b proj
  let f (t : unitInterval) : Sol (algebraMap ℤ ℂ) A := ⟨(q t).toRingHom, fun _ => by simp⟩
  have cont : Continuous f := (Sol.continuous_iff f).mpr fun r =>
    (Sol.continuous_iff (fun t => q t)).mp q.continuous r
  refine ⟨⟨f, cont⟩, ?_, congrArg Sol.toRingHom finish, fun t r hr => ?_⟩
  · change (q 0).toRingHom = _
    rw [start]
    apply RingHom.ext
    intro r
    change ψ (v (algebraMap k A (a r))) = ψ (a r)
    rw [v.commutes, Algebra.algebraMap_self_apply]
  · have eq : b (algebraMap k A (a r)) = ψ (a r) := congrArg ψ (v.commutes (a r))
    rw [← eq]
    exact (inside t).2 r hr

/-- Stay inside every specified test on the localized chart. -/
theorem principal_connector (O : OriginChart (target P)) (d : O.R) (hd : IsUnit (O.origin d))
    (S : Finset (Localization.Away d)) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ u in 𝓝 (0 : (model P.A).pt (Vertical.base P.F ℂ)),
      ∀ (ψ : k →+* ℂ) (v : O.R →ₐ[k] k) (hv : IsUnit (v d)),
        ψ.comp P.incl = algebraMap P.F ℂ →
        Sp.map ψ ≫ (Additive.toMul (O.toChart.point v)).left ≫
          pullback.fst P.A.sch.hom (Projection.Geometry.ground P) =
          (Additive.toMul ((points P.A ℂ).symm u)).left →
        ∃ q : C(unitInterval, Sol (algebraMap ℤ ℂ) (Localization.Away d)),
          (q 0).toRingHom = ψ.comp (Fractions.lift d O.origin hd).toRingHom ∧
          (q 1).toRingHom = ψ.comp (Fractions.lift d v hv).toRingHom ∧
          ∀ t, ∀ r ∈ S, dist (q t r) (ψ (Fractions.lift d O.origin hd r)) < ε := by
  let m := algebraMap O.R (Localization.Away d)
  have : IsOpenImmersion (Sp.map m) := by unfold Sp.map m; infer_instance
  let j := Sp.map m ≫ O.inclusion.left
  have hj : j ≫ (target P).sch.hom = Sp.map (algebraMap k (Localization.Away d)) := by
    have he : O.inclusion.left ≫ (target P).sch.hom = Sp.map (algebraMap k O.R) :=
      Over.w O.inclusion
    unfold j
    rw [Category.assoc, he, ← Sp.map_comp, ← IsScalarTower.algebraMap_eq]
  have read (v : O.R →ₐ[k] k) (hv : IsUnit (v d)) :
      Sp.map (Fractions.lift d v hv).toRingHom ≫ j = (Additive.toMul (O.toChart.point v)).left := by
    have eq : (Fractions.lift d v hv).toRingHom.comp m = v.toRingHom :=
      RingHom.ext (Fractions.lift_apply d v hv)
    unfold j
    rw [← Category.assoc, ← Sp.map_comp, eq]
    rfl
  filter_upwards [projector_connector P j hj (Fractions.lift d O.origin hd)
    (by rw [read, O.point_origin]) S pos] with u hu ψ v hv ground proj
  apply hu ψ (Fractions.lift d v hv) ground
  rw [Sp.map_comp_assoc, ← Category.assoc (Sp.map (Fractions.lift d v hv).toRingHom), read]
  exact proj

end SectionConjecture.LogBound.LocalSplitting.Receiver.Pullback
