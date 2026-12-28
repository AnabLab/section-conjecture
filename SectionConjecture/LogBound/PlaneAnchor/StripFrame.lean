import SectionConjecture.LogBound.PlaneAnchor.LinkEndpoint
import SectionConjecture.LogBound.PlaneAnchor.LegendreColumn
import SectionConjecture.LogBound.PlaneAnchor.LimitFrame

/-!
# The link frame of a plane strip and a calibrated Legendre sector
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.LinkFrame

open Matrix LimitColumns LimitFrame
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {J : Hall} {n : Type} [DecidableEq n] [Fintype n]
    {V : Panel 2 J n} {L : Panel 2 (line E).H Ix}
    {X : Type*} [TopologicalSpace X] {x : X} {w : X → ℂ}
    (S : MarkedStrip V x w) (A : CurveAnchor.Legendre.Frame L)
    (g : GL n ℚ) (j k : Ix → ℚ) (a : ℚ) (hbasis : IsUnit (frame j k))
    (ha : a ≠ 0) (hfix : A.N *ᵥ j = 0) (hstep : A.N *ᵥ k = a • j)

/-- Keep the two actual positive turns and the two regular values at the face. -/
def of_strip : LinkFrame n where
  D := ⟨1 + S.N, 1 - S.N, by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul, S.square,
      add_zero, add_sub_cancel_right], by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, S.square,
      add_zero, add_sub_cancel_right]⟩
  L := A.T
  sd := by
    change (1 + S.N - 1) ^ 2 = 0
    rw [add_sub_cancel_left, sq, S.square]
  sl := by rw [sq]; exact A.square_N
  j := j
  k := k
  a := a
  basis := hbasis
  ne := ha
  fix := hfix
  step := hstep
  g := g
  U := S.unit.unit
  V := A.A.C

/-- The Legendre side of the face intertwining law has scale the Tate period
and the rational parameter one third, evaluated in any marking. -/
theorem of_strip_legendre {H : Hall} (s : H.Mark) :
    let F := of_strip S A g j k a hbasis ha hfix hstep
    (F.L.val - 1).map (algebraMap ℚ ℂ) * F.V.val =
      tatePeriod • (F.V.val * leg (H.eval s (algebraMap ℚ H.A (1/3)))) := by
  have num_eq : leg (H.eval s (algebraMap ℚ H.A (1/3))) = -num 0 := by
    rw [(H.eval s).map_rat_algebraMap]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [leg, num]
  change A.N.map (algebraMap ℚ ℂ) * A.A.C.val = tatePeriod • (A.A.C.val * _)
  rw [A.complex_N, num_eq]
  exact LegendreScale.sector_residue A

end SectionConjecture.LogBound.PlaneAnchor.LinkFrame
