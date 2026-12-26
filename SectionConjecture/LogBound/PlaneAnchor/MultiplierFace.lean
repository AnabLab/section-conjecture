import SectionConjecture.LogBound.PlaneAnchor.PlaneChart
import SectionConjecture.LogBound.CurveAnchor.Multiplier
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# The full face and the multiplier on a marked ray

Let `P` be a plane chart over the affine chart `S`, with free coefficients indexed by `τ` and a
time coordinate, and let `M` be the product of `P.Y` with a free invertible coordinate `M.δ`,
whose face is `polyChart S τ`. A marked ray of the edge `M.edge` is a path of points of `M.B`.
We project it to a path of points of the full face, which keeps the base and every free
coefficient, and we read off the multiplier along the ray. The time coordinate of `M.edge` is
the plane time times the multiplier, so the path, the multiplier and the edge time determine the
value of every ambient polynomial (`multiplier_face`).

This is C2 step 14 of the plan on issue #2721 (issue #3505).
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Transport

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent FlagGeneration.CurveDetection
open CurveAnchor MvPolynomial
open scoped unitInterval

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} [Finite τ] {S : AffineChart E} {z : ι → S.A}
    {F : MvPolynomial (Option τ) S.A}

namespace MultiplierFace

/-- On the face of the multiplier, a polynomial in the free coefficients alone keeps its value:
specializing time to zero does not change it. -/
lemma base_rename (P : PlaneChart S z F)
    (ρ : P.Y.A →+* (polyChart S τ).A)
    (hρ : ∀ f, ρ (P.p f) =
      aeval (R := S.A) (OAI.AlgebraicGeometry.ZilberPink.Transport.splice
        (MvPolynomial.X : τ → MvPolynomial τ S.A) 0) f)
    (M : Multiplier (P.p (MvPolynomial.X none)) (polyChart S τ).H ρ) (g : MvPolynomial τ S.A) :
    M.r (M.i.ψ (P.p (rename some g))) = g := by
  have h : M.r (M.i.ψ (P.p (rename some g))) = ρ (P.p (rename some g)) :=
    RingHom.congr_fun M.face _
  rw [h, hρ, aeval_rename]
  exact aeval_X_left_apply g

/-- Every point of a marked ray restricts to the given embedding on the coefficient field. -/
lemma point_algebraMap (P : PlaneChart S z F)
    (ρ : P.Y.A →+* (polyChart S τ).A)
    (hρ : ∀ f, ρ (P.p f) =
      aeval (R := S.A) (OAI.AlgebraicGeometry.ZilberPink.Transport.splice
        (MvPolynomial.X : τ → MvPolynomial τ S.A) 0) f)
    (M : Multiplier (P.p (MvPolynomial.X none)) (polyChart S τ).H ρ)
    (ht : (Polynomial.eval₂RingHom (algebraMap ℚ P.Y.A) (P.p (MvPolynomial.X none))).Smooth)
    (h0 : ρ (P.p (MvPolynomial.X none)) = 0) {x : (polyChart S τ).H.Pt}
    (a : MarkedRay M.star.U.H (M.edge ht h0) x.toRingHom) (i : I) (r : E) :
    a.ray.point i (M.i.ψ (P.p (rename some (algebraMap E (MvPolynomial τ S.A) r)))) =
      algebraMap E ℂ r := by
  rcases eq_or_lt_of_le (unitInterval.nonneg' (t := i)) with rfl | hi
  · rw [a.runs.start]
    change x (M.r _) = _
    rw [base_rename P ρ hρ M]
    exact x.commutes r
  · have h1 : P.p (rename some (algebraMap E (MvPolynomial τ S.A) r)) = algebraMap E P.Y.A r := by
      rw [← P.p.commutes r]
      congr 1
      exact (rename_C some _)
    have h2 : M.i.ψ (algebraMap E P.Y.A r) = algebraMap E M.B.A r := M.i.comm r
    have h3 : M.star.loc.ψ (algebraMap E M.B.A r) = algebraMap E M.star.U.A r := M.star.loc.comm r
    rw [a.loc i hi, h1, h2]
    change M.star.U.H.loc (a.lift i) (M.star.loc.ψ _) = _
    rw [h3]
    exact (M.star.U.H.loc (a.lift i)).commutes r

omit [Finite τ] in
/-- A ring homomorphism on polynomials in the free coefficients and time is the evaluation, at the
value of the time variable, of its restriction to the polynomials in the free coefficients. -/
lemma eval_optionEquivLeft {A B : Type} [CommRing A] [CommRing B]
    (u : MvPolynomial (Option τ) A →+* B) (c : MvPolynomial τ A →+* B) (t : B)
    (hc : ∀ g, c g = u (rename some g)) (ht : u (X none) = t) (f : MvPolynomial (Option τ) A) :
    u f = Polynomial.eval₂ c t (optionEquivLeft A τ f) := by
  suffices h : u = (Polynomial.eval₂RingHom c t).comp
      (optionEquivLeft A τ).toRingEquiv.toRingHom from RingHom.congr_fun h f
  refine MvPolynomial.ringHom_ext (fun s => ?_) (fun o => ?_)
  · change _ = Polynomial.eval₂ c t (optionEquivLeft A τ (C s))
    rw [optionEquivLeft_C, Polynomial.eval₂_C, hc, rename_C]
  · change _ = Polynomial.eval₂ c t (optionEquivLeft A τ (X o))
    rcases o with _ | j
    · rw [optionEquivLeft_X_none, Polynomial.eval₂_X, ht]
    · rw [optionEquivLeft_X_some, Polynomial.eval₂_C, hc, rename_X]

end MultiplierFace

/-- Project an actual marked ray to the full face, retaining the base
and every free coefficient. Recover every ambient polynomial evaluation
from this path, the multiplier and the original edge time. -/
theorem multiplier_face (P : PlaneChart S z F)
    (ρ : P.Y.A →+* (polyChart S τ).A)
    (hρ : ∀ f, ρ (P.p f) =
      aeval (R := S.A) (OAI.AlgebraicGeometry.ZilberPink.Transport.splice
        (MvPolynomial.X : τ → MvPolynomial τ S.A) 0) f)
    (M : Multiplier (P.p (MvPolynomial.X none)) (polyChart S τ).H ρ)
    (ht : (Polynomial.eval₂RingHom (algebraMap ℚ P.Y.A) (P.p (MvPolynomial.X none))).Smooth)
    (h0 : ρ (P.p (MvPolynomial.X none)) = 0) {x : (polyChart S τ).H.Pt}
    (a : MarkedRay M.star.U.H (M.edge ht h0) x.toRingHom) :
    ∃ (d : C(I, (polyChart S τ).H.Pt)) (δ : C(I, ℂ)),
      d 0 = x ∧ δ 0 = 1 ∧
      (∀ i, δ i = a.ray.point i M.δ) ∧ (∀ i, δ i ≠ 0) ∧
      (∀ i (g : MvPolynomial τ S.A), d i g =
        a.ray.point i (M.i.ψ (P.p (rename some g)))) ∧
      ∀ i (f : MvPolynomial (Option τ) S.A),
        a.ray.point i (M.i.ψ (P.p f)) =
          Polynomial.eval₂ (d i).toRingHom (a.ray.point i (M.edge ht h0).t / δ i)
            (optionEquivLeft S.A τ f) := by
  have hc (b : M.B.A) : Continuous fun i => a.ray.point i b :=
    continuous_points.mp a.runs.cont b
  let q : MvPolynomial τ S.A →+* M.B.A :=
    M.i.ψ.comp (P.p.toRingHom.comp (rename (R := S.A) some).toRingHom)
  let d : C(I, (polyChart S τ).H.Pt) :=
    { toFun i := ⟨(a.ray.point i).comp q, MultiplierFace.point_algebraMap P ρ hρ M ht h0 a i⟩
      continuous_toFun := (Sol.continuous_iff _).mpr fun g => hc (q g) }
  have hδ (i : I) : a.ray.point i M.δ ≠ 0 := (M.free.unit.map (a.ray.point i)).ne_zero
  refine ⟨d, ⟨fun i => a.ray.point i M.δ, hc _⟩, ?_, ?_, fun _ => rfl, hδ, fun _ _ => rfl,
    fun i f => ?_⟩
  · refine DFunLike.ext _ _ fun g => ?_
    change a.ray.point 0 (q g) = x g
    rw [a.runs.start]
    exact congrArg x (MultiplierFace.base_rename P ρ hρ M g)
  · change a.ray.point 0 M.δ = 1
    rw [a.runs.start]
    exact (congrArg x M.one).trans (map_one x)
  · refine MultiplierFace.eval_optionEquivLeft ((a.ray.point i).comp (M.i.ψ.comp P.p.toRingHom))
      (d i).toRingHom _ (fun _ => rfl) ?_ f
    have h : a.ray.point i (M.edge ht h0).t =
        a.ray.point i (M.i.ψ (P.p (X none))) * a.ray.point i M.δ :=
      map_mul (a.ray.point i) _ _
    exact (eq_div_iff (hδ i)).mpr h.symm

end SectionConjecture.LogBound.PlaneAnchor.Transport
