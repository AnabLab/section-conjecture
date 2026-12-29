import SectionConjecture.LogBound.PlaneAnchor.LocalForm
import SectionConjecture.LogBound.PlaneAnchor.PencilFaceAdjoints
import SectionConjecture.LogBound.PlaneAnchor.RimNumerator

/-!
# The measured adjoint numerators on the time axis

For trperiod, Lemma `lem:gen`, C2.13 of #2721, use one analytic family of
numerators for every mark on a small punctured ray. Its specialization
at zero keeps the column order of the measured pencil.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation.PencilFamily

open AlgebraicGeometry MvPolynomial Filter Topology
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies Geo
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent
open OAI.AlgebraicGeometry.ZilberPink.Transport (splice)
open SectionConjecture.LogBound.PlaneTest

variable [Current] {J : Hall} {d : ℕ} {ι R : Type} [Finite ι] [CommRing R]
  {Z : SchFT J.A} {p : R →+* J.A} {a : Terms d → R}
  {z : ι → J.A} {b : Terms d → J.A}
  {q : SFT.Cart (Sp.map p) Z (model a).sft} (L : PencilFamily z b q)

private theorem ray_origin (σ : J.A →+* ℂ) :
    ((eval₂Hom σ (0 : Terms d → ℂ)).comp L.D.ρ).comp L.P.p.toRingHom =
      eval₂Hom σ (splice (0 : Terms d → ℂ) 0) := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · rw [eval₂Hom_C]
    change eval₂Hom σ (0 : Terms d → ℂ) (L.D.ρ (L.P.p (C r))) = _
    rw [L.D.hρ, aeval_C]
    exact eval₂Hom_C σ (0 : Terms d → ℂ) r
  · rw [eval₂Hom_X']
    change eval₂Hom σ (0 : Terms d → ℂ) (L.D.ρ (L.P.p (X i))) = _
    rw [L.D.hρ, aeval_X]
    cases i with
    | none => exact map_zero (eval₂Hom σ (0 : Terms d → ℂ))
    | some j => exact eval₂Hom_X' σ (0 : Terms d → ℂ) j

attribute [local instance] pencilNoetherian

variable (hd : 3 ≤ d) {n : Type} [Fintype n] [DecidableEq n]
  (m : Marking L.P.star.U.H n (Cell.single (model L.coeffsAt).sft) 1)
  (u : L.Adjoints hd m)

set_option maxHeartbeats 400000 in
omit [Fintype n] in
/-- The analytic numerators agree with the face columns at zero and with
the actual measured numerators at every nearby mark over the time axis. -/
theorem ray_numerators (σ : J.A →+* ℂ) :
    ∃ A : n → (ℂ × (Terms d → ℂ) × ℂ) × ℂ × ℂ → ℂ,
      (∀ j z, AnalyticAt ℂ (A j) ((0, 0, 0), z)) ∧
      (∀ j (z : ℂ × ℂ), A j ((0, 0, 0), z) =
        eval ![z.1, z.2] (MvPolynomial.map σ
          (frameColumn (chosenSplits hd (p ∘ a) L.face_infinity) (u.e j)))) ∧
      ∀ᶠ w in 𝓝 (0 : ℂ), ∀ t : L.P.star.U.H.Mark,
        L.P.coords (L.P.star.U.H.loc t) = eval₂Hom σ (splice (0 : Terms d → ℂ) w) →
        ∀ j (z : ℂ × ℂ), A j ((0, 0, w), z) =
          eval₂ (L.P.star.U.H.eval t) ![z.1, z.2]
            (MvPolynomial.map L.P.star.loc.ψ (L.numerator hd m u j)) := by
  let g := eval₂Hom σ (0 : Terms d → ℂ)
  obtain ⟨v, hv, axis, ha⟩ := analytic_splice σ L.F L.P.p.toRingHom L.P.away
    (g.comp L.D.ρ) (L.ray_origin σ)
  refine ⟨fun j y => eval₂ (v y.1.2.2) ![y.2.1, y.2.2] (L.numerator hd m u j),
    fun j z => analytic_numerator (τ := Terms d) v ha (L.numerator hd m u j) z, ?_, ?_⟩
  · intro j z
    have hg : g.comp C = σ := RingHom.ext fun r => eval₂Hom_C _ _ r
    change eval₂ (v 0) ![z.1, z.2] (L.numerator hd m u j) = _
    rw [hv]
    erw [← eval₂_map L.D.ρ ![z.1, z.2] g, L.numerator_face, eval₂_map, hg,
      eval₂_eq_eval_map]
  · let := L.P.p.toRingHom.toAlgebra
    have := L.P.away
    filter_upwards [axis] with w hw
    intro t ht j z
    have same : v w = (L.P.star.U.H.eval t).comp L.P.star.loc.ψ := by
      apply IsLocalization.ringHom_ext (Submonoid.powers L.F)
      exact hw.trans ht.symm
    change eval₂ (v w) ![z.1, z.2] (L.numerator hd m u j) = _
    rw [same, eval₂_map]

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation.PencilFamily
