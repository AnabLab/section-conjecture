import SectionConjecture.LogBound.PlaneAnchor.PlaneChart
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreSystem
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients.LegendreFamily MvPolynomial

/-- Simultaneous maps to the smooth forms and the Legendre parameter on the
punctured chart, allowing additional localizations in the working open. -/
theorem pencil_maps {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} [Finite τ] {S : AffineChart E} {z : ι → S.A}
    {F : MvPolynomial (Option τ) S.A} (P : PlaneChart S z F)
    (A : Plain E τ) (a b : τ → S.A)
    (hL : X none ^ 2 - 1 ∣ F)
    (v : ℕ) (Q : MvPolynomial (Option τ) S.A) (hQ : Q ∣ F)
    (hA : A.poly.eval₂ (algebraMap E (MvPolynomial (Option τ) S.A))
      (fun i => C (a i) + X none * C (b i) + X none ^ 2 * X (some i)) = X none ^ v * Q) :
    ∃ (c : Hom P.star.U.H A.H) (g : Pass P.star.U.H (line E).H),
      (∀ i, c.ψ (A.X i) = P.star.loc.ψ
        (P.p (C (a i) + X none * C (b i) + X none ^ 2 * X (some i)))) ∧
      ∀ x, coord (g.lift x) =
        P.star.U.H.eval x (P.star.loc.ψ (P.p (X none))) := by
  let φ : MvPolynomial (Option τ) S.A →+* P.star.U.H.A :=
    P.star.loc.ψ.comp P.p.toRingHom
  have hF : IsUnit (φ F) := by
    let := P.p.toRingHom.toAlgebra
    have := P.away
    exact (IsLocalization.Away.algebraMap_isUnit (S := P.Y.A) F).map P.star.loc.ψ
  have ht : IsUnit (φ (X none)) := P.star.inlet.unit
  have hq : IsUnit (φ Q) := isUnit_of_dvd_unit (map_dvd φ hQ) hF
  have hl : IsUnit (φ (X none) ^ 2 - 1) := by
    simpa only [map_sub, map_pow, map_one] using isUnit_of_dvd_unit (map_dvd φ hL) hF
  have base : φ.comp (algebraMap E (MvPolynomial (Option τ) S.A)) =
      Plain.fieldHom P.star.U.H le_rfl := by
    refine RingHom.ext fun r => ?_
    change P.star.loc.ψ (P.p (algebraMap E (MvPolynomial (Option τ) S.A) r)) = _
    rw [P.p.commutes]
    exact P.star.loc.comm r
  let y (i : τ) := φ (C (a i) + X none * C (b i) + X none ^ 2 * X (some i))
  have hy : A.Defined P.star.U.H le_rfl y := by
    have eq := congrArg φ hA
    rw [MvPolynomial.hom_eval₂, base, map_mul, map_pow] at eq
    change A.poly.eval₂ (Plain.fieldHom P.star.U.H le_rfl) y = φ (X none) ^ v * φ Q at eq
    rw [Plain.Defined, eq]
    exact (ht.pow v).mul hq
  have hx : (line E).Defined P.star.U.H le_rfl (fun _ => φ (X none)) :=
    (Coefficients.LegendreFamily.defined_iff E P.star.U.H le_rfl
      (fun _ => φ (X none))).mpr (ht.mul hl)
  obtain ⟨g, hg⟩ := ((line E).liftHom P.star.U.H le_rfl _ hx).exists_pass
  refine ⟨A.liftHom P.star.U.H le_rfl y hy, g, A.liftHom_X P.star.U.H le_rfl y hy, fun x => ?_⟩
  change (line E).H.loc (g.lift x) ((line E).X ()) = P.star.U.H.loc x (φ (X none))
  rw [g.loc_lift, hg, Hom.pt_apply, Plain.liftHom_X]

end SectionConjecture.LogBound.PlaneAnchor
