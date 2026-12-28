import SectionConjecture.LogBound.PlaneAnchor.BoundaryBridge

/-!
# The section target before any level cover

Use the marked smooth curve on the full coefficient open. The output keeps
the exact curve, so that the vertical rotations can act on the same fibre.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneChart

open AlgebraicGeometry Matrix Filter
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent Coefficients FlagGeneration.CurveDetection
open CurveAnchor LinkFrame LegendreFamily GradedPolarizationLaws
open PeriodBounds.FlagInterpolation
open scoped Topology unitInterval KaehlerDifferential Kronecker

local notation "φ" => algebraMap ℚ ℂ

variable [Current] {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} [Finite ι] [Finite τ] {S : AffineChart E} {z : ι → S.A}
    {f : MvPolynomial (Option τ) S.A} {P : PlaneChart S z f}
    {n c : Type} [Fintype n] [DecidableEq n] [Fintype c] [DecidableEq c]
    {N : Matrix n n ℚ} {U : S.H.Pt → Matrix n n ℂ}
    {V : Panel 2 P.star.U.H n} {X : Coeff P.star.U.H n}
    {A : S.H.Mark → Matrix n c ℚ} {D : P.ZeroSection}

variable (h : P.Boundary V N U) (hu : ∀ x, IsUnit (U x))
    (sound : Continuous V.P) (good : X.Good) (per : X.P = V.P)
    (arith : X.toArithmeticSystem = V.toArithmeticSystem)

set_option maxHeartbeats 800000 in
include h hu sound good per arith in
/-- The de Rham comparison at every mark is an input only in adapted rows.
Its continued right hand side is necessarily a single rational matrix. -/
theorem boundary_panel [BettiMarkingLaws] [MarkedGeneratorLaws] [GriffithsVariation]
    [Cell.Frames.PeriodBC] [Cell.HBFinite] (hi : Complex.I ∈ E)
    (g : Pass P.star.U.H (LegendreFamily.line E).H)
    (time : ∀ t, coord (g.lift t) = P.star.U.H.eval t (P.star.loc.ψ (P.p (MvPolynomial.X none))))
    (Z : SchFT P.star.U.H.A) [Smooth Z.π] [IsProjective Z.π]
    (m : Marking P.star.U.H n (Cell.single Z) 1)
    (transport : m.DefinesArithmeticTransport X.toArithmeticSystem)
    (wt : X.w = 1) (hd : ∀ i, 0 ≤ X.grade i ∧ X.grade i ≤ 1)
    (overlap : MarkedStrip.ConstantChanges V)
    (w : n → ℤ) (hw : ∀ i, LimitWeight.weight (N.map φ).mulVecLin i = std (-w) (-i))
    (X₀ : Panel 2 S.H c) (hs : X₀.Sound)
    (v : SectionValues D V N U A)
    (hc : ∀ s t p, (X.tr _ _ ((v.ray s).up (v.ray t) p)).val *
        (v.collapse s).map (algebraMap ℚ ℚ_[2]) =
      (v.collapse t).map (algebraMap ℚ ℚ_[2]) * (X₀.tr s t p).val)
    (K : Matrix n c S.A)
    (raw : ∀ s, U (S.H.loc s) * K.map (S.H.eval s) = (A s).map φ * (X₀.P s).val)
    (columns : ∀ {F : (polyChart S τ).H.Mark → LinkFrame n} (C : Continuation F),
      (∀ s, (F (D.s.lift s)).U.val = U (S.H.loc s)) →
      (∀ s, (F (D.s.lift s)).g.val * A s = A S.H.zero) →
      (∀ s, (F (D.s.lift s)).g.val * N * (F (D.s.lift s)).g.inv = C.N) →
      Nonempty (CentralColumns C D.s X₀ (A S.H.zero) X.grade)) :
    ∃ Y : Panel 2 S.H n, Y.Sound ∧ Moderate Y.P ∧
      (∀ s i, (Y.fiber s).W i = std (-w) (-i)) ∧
      (∀ s, (Y.fiber s).F = push (Y.P s).val (std X.grade)) ∧
      (∃ u : X₀.Map Y, u.Mono) ∧ ∃ B : PlaneSection P Y, B.curve = Z := by
  obtain ⟨cal⟩ := calibrated_edge hi D g time v.ray
  obtain ⟨C⟩ := continue_base h hu sound
  let F := cal.frames h.square hu C
  let cont := cal.continuation h.square hu C
  have at_s := cal.at_section h.square hu C
  have val (s) : (F (D.s.lift s)).U.val = U (S.H.loc s) := (at_s s).1
  have rows (s) : (F (D.s.lift s)).g.val * A s = A S.H.zero := by
    rw [show (F _).g = C.g s from (at_s s).2]
    exact C.constant_rows hs A K raw s
  obtain ⟨cols⟩ := columns cont val rows (fun s => by
    rw [show (F (D.s.lift s)).g = C.g s from (at_s s).2]
    exact C.turn s)
  obtain ⟨H, align⟩ := compare_boundary h hu sound good per arith C v cal
  obtain ⟨R, res⟩ := transverse_limit h sound good per C D
  obtain ⟨ω, flat⟩ := horizontal_limit h sound good per C cal.W
  have sec (s) : (F (D.s.lift s)).continued = (C.value s).val := by
    rw [show (F _).continued = _ from cal.normalized h.square hu C (D.s.lift s),
      Calibration.retract]
  let reg : RegularLimit cont D.s D.π := {
    same := fun u => (sec _).trans (cal.normalized h.square hu C u).symm
    R := R
    b := cal.b
    t := tatePeriod
    ne := tatePeriod_ne_zero
    res := fun u => ⟨tatePeriod_ne_zero, by
      change (1 + N - 1).map φ * _ = _
      rw [add_sub_cancel_left]
      exact res u, cal.res u⟩
    ω := ω
    flat := by
      change LimitConnection.Tangential (fun s => (F (D.s.lift s)).continued ⊗ₖ cal.W.invᵀ) ω
      simp_rw [sec]
      exact flat
    period := C.value
    moderate := moderate_limit h sound good per C
    val := fun s => (sec s).symm }
  let sf : SectionFrame (S := S.H) (J := P.star.U.H)
      (P.sectionEdge D.ρ D.h0 D.s) n c n :=
    ⟨v.ray, v.collapse, cal.line,
      fun s => (H.M _ (sectionRay D.square v.ray s)).project⟩
  have collapse : sf.CollapseLaw X₀ ((X.pull D.l).toArithmeticSystem.pull D.k) := by
    rw [show (X.pull D.l).toArithmeticSystem = X.toArithmeticSystem.pull D.l from rfl,
      ← ArithmeticSystem.pull_comp, D.marked, ArithmeticSystem.pull_id]
    exact hc
  have hb (s) : (F (D.s.lift s)).g.val *
      ((H.M _ (sectionRay D.square v.ray s)).B.val * v.collapse s) = A S.H.zero := by
    rw [(align s).1, v.rows]
    exact rows s
  have hj (s) : (H.M _ (sectionRay D.square v.ray s)).C.val *ᵥ cal.line s =
      (F (D.s.lift s)).j := by
    rw [(align s).2]
    exact cal.align s
  obtain ⟨Y, sy, growth, wy, fy, mono, ⟨link⟩⟩ := H.nodal_panel D.square D.π D.section_eq
    cont (cal.localFrames h.square hu C) reg rfl cal.spec.grade hd w hw X₀ _ cols sf
    collapse cal.law cal.line_ne hb hj cal.scale cal.invariant
  exact ⟨Y, sy, growth, wy, fy, mono,
    ⟨Z, m, X, transport, good, wt, V, per, overlap, h.strips hu, cal.R, cal.spec,
      cal.panel, cal.period, cal.frame, g, time, D.π, D.hπ, D.ρ, D.hρ, D.M,
      P.chart.smooth_t, D.h0, D.l, D.hl, link⟩, rfl⟩

end SectionConjecture.LogBound.PlaneAnchor.PlaneChart
