import SectionConjecture.LogBound.PlaneAnchor.PlaneChart
import SectionConjecture.LogBound.CurveAnchor.Multiplier
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Topology.ContinuousMap.Units

/-!
# Continuous coordinates on the ambient multiplier chart

Let `P` be a plane chart, the principal open `{F ≠ 0}` of the product of an affine chart `S` with
free coefficients and time, and let `M` be the multiplier chart over it, which adjoins a free unit
`δ` and has edge parameter `t = (plane time) * δ`. A complex point of `M.B` is determined by the
coefficient point `d`, the unit `δ` and the edge parameter `t`, since the plane time is `t / δ`.
It exists as soon as `δ ≠ 0` and `F` does not vanish at `(d, t / δ)` (`existsUnique_reads`), and
it depends continuously on `(d, δ, t)` (`continuous_reads`). The face `t = 0` is included, as `t`
is never inverted.

This is C2.14 of the plan on issue #2721 (issue #3486).
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Transport

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent
open CurveAnchor

variable {τ : Type} {R : Type} [CommRing R]

/-- The point d retains all the free coefficients. Only time is separate. -/
def planeEval (d : MvPolynomial τ R →+* ℂ) (w : ℂ) :
    MvPolynomial (Option τ) R →+* ℂ :=
  (Polynomial.eval₂RingHom d w).comp (MvPolynomial.optionEquivLeft R τ).toAlgHom.toRingHom

/-- In particular this gives the open denominator test on a strip. -/
theorem continuous_planeEval {T : Type} [TopologicalSpace T]
    {d : T → MvPolynomial τ R →+* ℂ} {w : T → ℂ}
    (hd : Continuous d) (hw : Continuous w) :
    Continuous (fun i => planeEval (d i) (w i)) := by
  refine continuous_points.mpr fun a => ?_
  change Continuous fun i => (MvPolynomial.optionEquivLeft R τ a).eval₂ (d i) (w i)
  induction MvPolynomial.optionEquivLeft R τ a using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval₂_add] using! hp.add hq
  | monomial n r =>
    simpa only [Polynomial.eval₂_monomial] using! (continuous_points.mp hd r).mul (hw.pow n)

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι : Type} {S : AffineChart E} {z : ι → S.A} {F : MvPolynomial (Option τ) S.A}
    (P : PlaneChart S z F) {D : Hall} {ρ : P.Y.A →+* D.A}
    (M : Multiplier (P.p (MvPolynomial.X none)) D ρ)

/-- At a point of the ambient multiplier chart the edge parameter t equals
the plane time times δ. The definition includes the fibre at t = 0. -/
structure Reads (d : MvPolynomial τ S.A →+* ℂ) (δ t : ℂ) (v : M.B.A →+* ℂ) : Prop where
  unit : v M.δ = δ
  plane : (v.comp M.i.ψ).comp P.p.toRingHom = planeEval d (t / δ)
  time : v (M.i.ψ (P.p (MvPolynomial.X none)) * M.δ) = t

namespace MultiplierPoints

/-- Ring homomorphisms out of the plane chart agree if they agree on the polynomial ring. -/
private theorem plane_ext {A : Type} [CommRing A] {f g : P.Y.A →+* A}
    (h : f.comp P.p.toRingHom = g.comp P.p.toRingHom) : f = g := by
  let := P.p.toRingHom.toAlgebra
  have : IsLocalization.Away F P.Y.A := P.away
  exact IsLocalization.ringHom_ext (Submonoid.powers F) h

/-- A ring homomorphism on the polynomial ring extends to the plane chart if `F` goes to a
unit. -/
private theorem exists_plane_lift {A : Type} [CommRing A]
    (f : MvPolynomial (Option τ) S.A →+* A) (hf : IsUnit (f F)) :
    ∃ g : P.Y.A →+* A, g.comp P.p.toRingHom = f := by
  let := P.p.toRingHom.toAlgebra
  have : IsLocalization.Away F P.Y.A := P.away
  exact ⟨IsLocalization.Away.lift F hf, IsLocalization.Away.lift_comp F hf⟩

/-- The denominator `F` is a unit on the plane chart. -/
private theorem isUnit_denominator : IsUnit (P.p F) := by
  let := P.p.toRingHom.toAlgebra
  have : IsLocalization.Away F P.Y.A := P.away
  exact IsLocalization.Away.algebraMap_isUnit F

end MultiplierPoints

/-- Invert the three coordinates, including all points of the specified face. -/
theorem existsUnique_reads (d : MvPolynomial τ S.A →+* ℂ) (δ t : ℂ)
    (hδ : δ ≠ 0) (hF : planeEval d (t / δ) F ≠ 0) :
    ∃! v : M.B.A →+* ℂ, Reads P M d δ t v := by
  obtain ⟨g, hg⟩ := MultiplierPoints.exists_plane_lift P (planeEval d (t / δ)) hF.isUnit
  obtain ⟨v, hv, hvδ⟩ := M.free.lift g δ hδ.isUnit
  refine ⟨v, ⟨hvδ, by rw [hv, hg], ?_⟩, fun u hu => ?_⟩
  · have h : v (M.i.ψ (P.p (MvPolynomial.X none))) = t / δ := by
      refine (RingHom.congr_fun hv _).trans ((RingHom.congr_fun hg _).trans ?_)
      simp [planeEval]
    rw [map_mul, h, hvδ, div_mul_cancel₀ t hδ]
  · refine M.free.ext u v (MultiplierPoints.plane_ext P ?_) (hu.unit.trans hvδ.symm)
    rw [hu.plane, hv, hg]

/-- A pointwise choice of these inverses is jointly continuous. -/
theorem continuous_reads {T : Type} [TopologicalSpace T]
    {d : T → MvPolynomial τ S.A →+* ℂ} {δ t : T → ℂ} {v : T → M.B.A →+* ℂ}
    (hd : Continuous d) (hδ : Continuous δ) (ht : Continuous t)
    (hv : ∀ i, Reads P M (d i) (δ i) (t i) (v i)) :
    Continuous v := by
  have hδ0 (i : T) : δ i ≠ 0 := (hv i).unit ▸ (M.free.unit.map (v i)).ne_zero
  have hc : Continuous fun i => planeEval (d i) (t i / δ i) :=
    continuous_planeEval hd (ht.div hδ hδ0)
  -- the polynomial coordinates, as continuous functions of the parameter
  let q : MvPolynomial (Option τ) S.A →+* C(T, ℂ) :=
    { toFun := fun a => ⟨fun i => planeEval (d i) (t i / δ i) a, continuous_points.mp hc a⟩
      map_one' := ContinuousMap.ext fun i => map_one (planeEval (d i) (t i / δ i))
      map_mul' := fun a b => ContinuousMap.ext fun i =>
        map_mul (planeEval (d i) (t i / δ i)) a b
      map_zero' := ContinuousMap.ext fun i => map_zero (planeEval (d i) (t i / δ i))
      map_add' := fun a b => ContinuousMap.ext fun i =>
        map_add (planeEval (d i) (t i / δ i)) a b }
  have hq : IsUnit (q F) := (ContinuousMap.isUnit_iff_forall_ne_zero _).mpr fun i => by
    change planeEval (d i) (t i / δ i) F ≠ 0
    rw [← (hv i).plane]
    exact (((MultiplierPoints.isUnit_denominator P).map M.i.ψ).map (v i)).ne_zero
  obtain ⟨g, hg⟩ := MultiplierPoints.exists_plane_lift P q hq
  obtain ⟨V, hV, hVδ⟩ := M.free.lift g ⟨δ, hδ⟩
    ((ContinuousMap.isUnit_iff_forall_ne_zero _).mpr hδ0)
  have key (i : T) : (ContinuousMap.evalAlgHom ℂ ℂ i).toRingHom.comp V = v i := by
    refine M.free.ext _ _ (MultiplierPoints.plane_ext P ?_) ?_
    · rw [(hv i).plane, RingHom.comp_assoc _ V, hV, RingHom.comp_assoc, hg]
      rfl
    · exact (congrArg (fun f : C(T, ℂ) => f i) hVδ).trans (hv i).unit.symm
  refine continuous_points.mpr fun b => (V b).continuous.congr fun i => ?_
  exact RingHom.congr_fun (key i) b

end SectionConjecture.LogBound.PlaneAnchor.Transport
