import SectionConjecture.LogBound.LegendreBlock.Operations
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreResidues

/-!
# Logarithmic pullback of the Legendre equation

For a parameter vanishing along the boundary, only the logarithmic
differential of the parameter enters. The remaining matrix is regular
and its value at zero has square zero.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LegendreBlock

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open KaehlerDifferential

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι : Type} [Fintype ι] {B : BoundaryPair E ι}

/-- The actual panel and its polarized coefficient in the same frame. -/
structure Model (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E] where
  X : Panel 2 (line E).H Ix
  leg : IsLegendre X
  L : Coeff (line E).H Ix
  ok : L.Good
  system : L.toArithmeticSystem = X.toArithmeticSystem
  period : L.P = X.P
  weight : L.w = 1
  grade : L.grade = ![1,0]

namespace Model

variable (m : Model E)

private theorem skew (Q P : Sq) (h : Qᵀ = -Q) : Pᵀ * Q * P = P.det • Q := by
  have d (i) : Q i i = 0 := by
    have e : Q i i = -Q i i := congrFun (congrFun h i) i
    linear_combination e / 2
  have e : Q 1 0 = -Q 0 1 := congrFun (congrFun h 0) 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two, d, e, det_fin_two] <;> ring

/-- Constancy of the determinant and skew symmetry identify the
de Rham pairing at any two marks. -/
theorem constant (s t : (line E).H.Mark) :
    m.L.J.val.map ((line E).H.eval s) = m.L.J.val.map ((line E).H.eval t) := by
  have h := m.ok.sign
  rw [m.weight] at h
  have q : m.L.B.Qᵀ = -m.L.B.Q := by simpa using h
  apply (smul_right_injective _ m.L.c.ne_zero)
  dsimp only
  rw [← m.ok.pol, ← m.ok.pol, skew _ _ q, skew _ _ q, m.period, m.leg.det s t]

/-- A fixed value away from the singularities defines the pairing
over the whole chart, including its boundary. -/
def reference (B : BoundaryPair E ι) : Hom B.H (line E).H :=
  (line E).liftHom B.H le_rfl (fun _ => 2) <|
    ((line E).defined_iff ..).mpr fun s => by
      rw [good_iff]
      change s.toRingHom 2 ≠ 0 ∧ s.toRingHom 2 ^ 2 ≠ 1
      rw [map_ofNat]
      norm_num

theorem paired (f : Pass B.U (line E).H) (x : B.U.Mark) :
    GeneralLinearGroup.map (B.U.eval x) (m.L.pull f).J =
      GeneralLinearGroup.map (B.loc.pt (B.U.loc x)).toRingHom
        (GeneralLinearGroup.map (reference B).ψ m.L.J) := by
  apply Units.ext
  change (m.L.J.val.map f.ψ).map (B.U.eval x) =
    m.L.J.val.map ((reference B).pt (B.loc.pt (B.U.loc x))).toRingHom
  rw [f.eval_matrix]
  obtain ⟨t, ht⟩ := (line E).H.surjective ((reference B).pt (B.loc.pt (B.U.loc x)))
  rw [← ht]
  exact m.constant _ t

open scoped Matrix.Norms.Operator in
theorem differential (f : Pass B.U (line E).H) (g : Plot B.U) :
    (m.L.pull f).omega.map g.hit =
      (f.plot g).hit (D ℚ _ ((line E).X ())) • ode (coord (f.lift (g.pt 0))) := by
  have h := (m.ok.pull f).hasDerivAt g
  simp only [Coeff.pull_P, m.period] at h
  exact (m.X.P _).mul_right_inj.mp (h.unique
    (m.leg.der (f.plot g).cont ((f.plot g).der ((line E).X ()))))

end Model

end
end SectionConjecture.LogBound.LegendreBlock
