import SectionConjecture.LogBound.PlaneAnchor.BoundaryReduction
import SectionConjecture.LogBound.PlaneAnchor.StripLocation

/-!
# The plane section and the inclusion in a single marking

An algebraic comparison on the original central basis makes the corrected
rational collapse independent of the mark.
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
    {V : Panel 2 P.star.U.H n} {X : Coeff P.star.U.H n}
    {A : S.H.Mark → Matrix n c ℚ} {D : P.ZeroSection}

omit [Current] in
theorem Continued.constant_rows {H : Hall} {U : H.Pt → Matrix n n ℂ}
    (C : Continued H N U) {X₀ : Panel 2 H c} (hs : X₀.Sound)
    (B : H.Mark → Matrix n c ℚ) (K : Matrix n c H.A)
    (eq : ∀ s, U (H.loc s) * K.map (H.eval s) = (B s).map φ * (X₀.P s).val)
    (s : H.Mark) : (C.g s).val * B s = B H.zero := by
  have hc : Continuous (fun x => K.map (H.eval x)) :=
    continuous_matrix fun i j => (Sol.continuous_apply (K i j)).comp H.loc.continuous
  have cont : Continuous (fun x => ((C.g x).val * B x).map φ) := by
    refine ((C.cont.matrix_mul hc).matrix_mul
      (Units.continuous_val.comp (continuous_inv.comp hs.cont))).congr ?_
    intro x
    change (C.value x).val * K.map (H.eval x) * (X₀.P x).inv = _
    rw [C.eq, Matrix.mul_assoc ((C.g x).val.map φ) (U (H.loc x)), eq, Matrix.map_mul]
    simp only [Matrix.mul_assoc, Units.val_inv, Matrix.mul_one]
  have e : (C.g s).val * B s = (C.g H.zero).val * B H.zero := by
    ext i j
    exact Transport.FaceResidue.eq_of_continuous_ratCast
      (f := fun x => ((C.g x).val * B x) i j) (cont.matrix_elem i j) _ _
  simpa only [C.base, Units.val_one, Matrix.one_mul] using e

set_option maxHeartbeats 400000 in
omit [Current] in
/-- Undo the local rational change on a germ to recover the strip
in the original arithmetic marking. -/
theorem Boundary.strips (h : P.Boundary V N U) (hu : ∀ x, IsUnit (U x))
    (x : P.Y.Pt) (hx : x (P.p (MvPolynomial.X none)) = 0) :
    ∃ T : MarkedStrip V x (fun y => y (P.p (MvPolynomial.X none))), ∀ᶠ y in 𝓝 x, ∀ s u,
      P.star.loc.pt (P.star.U.H.loc s) = y → Puiseux.q u = y (P.p (MvPolynomial.X none)) →
      P.star.U.H.loc s = P.star.U.H.loc (T.mark y u) := by
  classical
  obtain ⟨B, W, hW, reg⟩ := h.expansion x hx
  let H := P.star.U.H
  let w (y : P.Y.Pt) := y (P.p (MvPolynomial.X none))
  let mark (y : P.Y.Pt) (u : ℂ) := Classical.epsilon fun s =>
    P.star.loc.pt (H.loc s) = y ∧
      B.val.map φ * (V.P s).val = (1 + u • N.map φ) * W y
  have hmark : ∀ᶠ y in 𝓝 x, ∀ u, Puiseux.q u = w y →
      P.star.loc.pt (H.loc (mark y u)) = y ∧
      B.val.map φ * (V.P (mark y u)).val = (1 + u • N.map φ) * W y := by
    filter_upwards [reg] with y hy u hu
    exact Classical.epsilon_spec (hy.2 u hu)
  have inj : Function.Injective P.star.loc.pt := by
    intro i j e
    apply P.coords_inj
    exact congrArg (fun y : P.Y.Pt => y.toRingHom.comp P.p.toRingHom) e
  have inv : B.inv.map φ * B.val.map φ = 1 := by
    rw [← Matrix.map_mul, B.inv_val, Matrix.map_one _ (map_zero _) (map_one _)]
  refine ⟨⟨mark, B.inv * N * B.val, ?_, fun y => B.inv.map φ * W y, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [Matrix.mul_assoc, ← Matrix.mul_assoc B.val B.inv, B.val_inv, Matrix.one_mul,
      ← Matrix.mul_assoc N N, h.square, Matrix.zero_mul, Matrix.mul_zero]
  · rw [hW]
    exact (show IsUnit (B.inv.map φ) from
      (GeneralLinearGroup.map φ (B⁻¹)).isUnit).mul (hu (P.x.pt x))
  · exact reg.mono fun _ hy => hy.1.const_mul (B.inv.map φ)
  · filter_upwards [hmark] with y hy z hz
    exact inj ((hy z hz).1.trans (hy _ ((Puiseux.q_add_one z).trans hz)).1.symm)
  · filter_upwards [hmark] with y hy z hz
    have hj := congrArg (B.inv.map φ * ·) (hy z hz).2
    rw [← Matrix.mul_assoc, inv, Matrix.one_mul] at hj
    rw [hj, Matrix.map_mul, Matrix.map_mul, Matrix.add_mul, Matrix.one_mul,
      Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.add_mul, Matrix.one_mul,
      Matrix.smul_mul]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (B.val.map φ) (B.inv.map φ),
      show B.val.map φ * B.inv.map φ = 1 by
        rw [← Matrix.map_mul, B.val_inv, Matrix.map_one _ (map_zero _) (map_one _)],
      Matrix.one_mul]
  · filter_upwards [hmark] with y hy s z hs hz
    exact inj (hs.trans (hy z hz).1.symm)

end SectionConjecture.LogBound.PlaneAnchor.PlaneChart
