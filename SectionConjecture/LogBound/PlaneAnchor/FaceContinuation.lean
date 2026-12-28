import SectionConjecture.LogBound.PlaneAnchor.PencilBoundary

/-!
# Continuing both factors to the full coefficient face

The logarithm and the local regular value are in the adapted rows. Only
the rational change of these rows depends on the marking of the base.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneChart

open Matrix Filter
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent Coefficients FlagGeneration.CurveDetection
open CurveAnchor LinkFrame LegendreFamily
open scoped Topology unitInterval KaehlerDifferential Kronecker

local notation "φ" => algebraMap ℚ ℂ

variable [Current] {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} [Finite ι] [Finite τ] {S : AffineChart E} {z : ι → S.A}
    {f : MvPolynomial (Option τ) S.A} {P : PlaneChart S z f}
    {n c : Type} [Fintype n] [DecidableEq n] [Fintype c] [DecidableEq c]
    {N : Matrix n n ℚ} {U : S.H.Pt → Matrix n n ℂ}
    {g : Pass P.star.U.H (LegendreFamily.line E).H} {D : P.ZeroSection}
    {r : ∀ s, MarkedRay P.star.U.H (P.sectionEdge D.ρ D.h0 D.s) (S.H.eval s)}

def turnMatrix (N : Matrix n n ℚ) (sq : N * N = 0) : GL n ℚ :=
  ⟨1 + N, 1 - N, by rw [add_mul, one_mul, mul_sub, mul_one, sq]; abel,
    by rw [sub_mul, one_mul, mul_add, mul_one, sq]; abel⟩

namespace Calibration

variable (A : Calibration D g r) (sq : N * N = 0) (hu : ∀ x, IsUnit (U x))
    (C : Continued S.H N U)

/-- The two regular matrices and turns in fixed local rows. -/
def frames (u : (polyChart S τ).H.Mark) : LinkFrame n where
  D := turnMatrix N sq
  L := A.T
  sd := by change (1 + N - 1) ^ 2 = 0; rw [add_sub_cancel_left, pow_two, sq]
  sl := A.sq
  j := A.j
  k := A.k
  a := A.a
  basis := A.basis
  ne := A.ne
  fix := A.fix
  step := A.step
  g := C.g (D.π.lift u)
  U := (hu (S.H.loc (D.π.lift u))).unit
  V := A.W

theorem localFrames : LocalFrames (A.frames sq hu C) where
  turn _ _ _ := rfl
  matrix x y h := Units.ext <| congrArg U (by rw [D.π.loc_lift, D.π.loc_lift, h])
  left _ _ _ := rfl
  right _ _ _ := rfl
  scale _ _ _ := rfl

theorem normalized (u : (polyChart S τ).H.Mark) :
    (A.frames sq hu C u).continued = (C.value (D.π.lift u)).val :=
  (C.eq _).symm

def continuation : Continuation (A.frames sq hu C) where
  N := N
  logarithm u := by
    change (C.g _).val * (1 + N - 1) * (C.g _).inv = N
    rw [add_sub_cancel_left, C.turn]
  period := (C.cont.comp D.π.lift.continuous).congr (fun u => (A.normalized sq hu C u).symm)
  j := A.j
  k := A.k
  a := A.a
  V := A.W
  same _ := ⟨rfl, rfl, rfl, rfl⟩

omit [Current] in
theorem retract (s : S.H.Mark) : D.π.lift (D.s.lift s) = s :=
  congrArg (fun p : Pass S.H S.H => p.lift s) D.section_eq

theorem at_section (s : S.H.Mark) :
    (A.frames sq hu C (D.s.lift s)).U.val = U (S.H.loc s) ∧
    (A.frames sq hu C (D.s.lift s)).g = C.g s := by
  change U (S.H.loc (D.π.lift (D.s.lift s))) = _ ∧ C.g (D.π.lift (D.s.lift s)) = _
  rw [retract]
  exact ⟨rfl, rfl⟩

end Calibration
end SectionConjecture.LogBound.PlaneAnchor.PlaneChart
