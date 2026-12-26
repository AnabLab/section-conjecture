import SectionConjecture.LogBound.PlaneAnchor.TimePoint
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.ModerateGrowth
import OAI.NumberTheory.Transcendence.Geo.SA.Arithmetic
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Restricting the plane open to the transverse line

All free coefficients are zero. The constant coefficient of the excluded
polynomial is a unit on the base. The radius built from the absolute
values of its coefficients is continuous and semialgebraic on every test.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Face

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems Geo
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients
open OAI.AlgebraicGeometry.ZilberPink.Transport MvPolynomial

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {τ : Type} {S : AffineChart E} {X : Type}
    (F : MvPolynomial (Option τ) S.A)

/-- The polynomial in time alone obtained along the chosen section. -/
def radial : Polynomial S.A :=
  MvPolynomial.eval₂Hom Polynomial.C (splice (fun _ => 0) Polynomial.X) F

lemma eval_radial (u : S.H.Pt) (w : ℂ) :
    evalTime u w F = ∑ i ∈ Finset.range ((radial F).natDegree + 1),
      u ((radial F).coeff i) * w ^ i := by
  have e : evalTime (τ := τ) u w =
      (Polynomial.eval₂RingHom u.toRingHom w).comp
        (MvPolynomial.eval₂Hom Polynomial.C (splice (fun _ => 0) Polynomial.X)) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun k => ?_)
    · simp [Polynomial.coe_eval₂RingHom]
    · cases k <;> simp [splice, Polynomial.coe_eval₂RingHom]
  rw [e, RingHom.comp_apply]
  exact Polynomial.eval₂_eq_sum_range ..

lemma radial_unit [Finite τ]
    (hf : IsUnit (aeval (R := S.A) (splice (MvPolynomial.X (σ := τ) (R := S.A)) 0) F)) :
    IsUnit ((radial F).coeff 0) := by
  have e : (Polynomial.evalRingHom (0 : S.A)).comp
      (MvPolynomial.eval₂Hom Polynomial.C (splice (fun _ : τ => 0) Polynomial.X)) =
      (specializeAt S (fun _ : τ => 0)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun k => ?_)
    · simp [specializeAt]
    · cases k <;> simp [specializeAt, splice]
  rw [Polynomial.coeff_zero_eq_eval_zero]
  have he := RingHom.congr_fun e F
  change (radial F).eval 0 = specializeAt S (fun _ : τ => 0) F at he
  rw [he, specializeAt_eq]
  exact hf.map _

/-- Radius of the transverse contour as a function of the original mark. -/
def radius (s : S.H.Mark) : ℝ :=
  ‖S.H.eval s ((radial F).coeff 0)‖ /
    (4 * (1 + ∑ i ∈ Finset.range ((radial F).natDegree + 1), ‖S.H.eval s ((radial F).coeff i)‖))

lemma continuous_radius : Continuous (radius F) := by
  have hc (i : ℕ) : Continuous (fun s => ‖S.H.eval s ((radial F).coeff i)‖) :=
    ((Sol.continuous_apply _).comp S.H.loc.continuous).norm
  refine (hc 0).div (continuous_const.mul (continuous_const.add
    (continuous_finsetSum _ (fun i _ => hc i)))) ?_
  intro s
  positivity

lemma sa_radius [SACoord X] {x : X → S.H.Mark} (hx : SemialgebraicMark x) :
    SA Set.univ (fun t => radius F (x t)) := by
  unfold radius
  exact (hx _).norm.div ((SA.ofNat 4).mul (SA.one.add (SA.sum fun i _ => (hx _).norm)))

lemma coeff_inv_bound {g : Growth X} {x : X → S.H.Mark} (hx : g.marks x)
    (h : IsUnit ((radial F).coeff 0)) :
    g.Bound (fun t => (S.H.eval (x t) ((radial F).coeff 0))⁻¹) := by
  obtain ⟨u, hu⟩ := h
  refine (hx (↑u⁻¹)).congr fun t => ?_
  rw [← hu, map_units_inv]

end SectionConjecture.LogBound.PlaneAnchor.Face
