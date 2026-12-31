import SectionConjecture.LogBound.PlaneAnchor.IntegralCusp

/-!
# The CM equations on the normalized cusp system

Fxstart 19–31. A scalar twist of the arithmetic transport preserves
every intertwining equation between two markings. In particular, the
matrix of the geometric endomorphism at the auxiliary point works
after normalization, even if its original cusp character was nontrivial.
We retain the comparison with the original arithmetic transport in the
construction of PlaneChart.Cubic.normalized_integral_cusp.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LegendreBlock.CMMarked

open Matrix
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent Coefficients FlagGeneration.CurveDetection
open CurveAnchor LegendreFamily CurveAnchor.Legendre
open PlaneAnchor.PlaneChart.Cubic SeedEstimates.CuspRoute

section

variable {H : Hall}

/-- What remains of the original comparison after twisting the marked system. -/
structure ScalarTwist (V V' : Coeff H Ix) : Prop where
  period : V'.P = V.P
  action (s t : H.Mark) (r : H.Route (H.loc s) (H.loc t)) :
    ∃ c : ℚ_[2], c ≠ 0 ∧ (V'.tr s t r).val = c • (V.tr s t r).val

variable {V V' : Coeff H Ix}

/-- The two matrices can differ when the two Betti markings differ. -/
theorem ScalarTwist.intertwine (tw : ScalarTwist V V') {s t : H.Mark}
    {r : H.Route (H.loc s) (H.loc t)} {A B : Matrix Ix Ix ℚ_[2]}
    (eq : B * (V.tr s t r).val = (V.tr s t r).val * A) :
    B * (V'.tr s t r).val = (V'.tr s t r).val * A := by
  obtain ⟨c, -, hc⟩ := tw.action s t r
  rw [hc, Matrix.mul_smul, Matrix.smul_mul, eq]

/-- The common de Rham matrix still works in every marking. -/
theorem ScalarTwist.compare (tw : ScalarTwist V V') {s : H.Mark}
    {A B : Matrix Ix Ix ℂ} (eq : B * (V.P s).val = (V.P s).val * A) :
    B * (V'.P s).val = (V'.P s).val * A := by
  rw [tw.period]
  exact eq

end

variable [Current] {D U : Hall} {x : D.Pt} {e : Edge D.A U.A}
variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {Z : Panel 2 (line E).H Ix} {R : Coeff (line E).H Ix}
    {F : CurveAnchor.Legendre.Frame Z}
    {f : Pass U (line E).H} {C : Coordinate e f}

/-- Normalize along the unit-one ray while retaining the scalar relation
on every route, including the returns at the CM point. -/
theorem normalized (br : BettiBranches Z) (leg : IsLegendre Z)
    (spec : LegendreFamily.Spec R) (per : R.P = Z.P)
    (ar : R.toArithmeticSystem = Z.toArithmeticSystem)
    (Q : Endpoint C F x) (hC : e.base C.u = 1) (le : E ≤ D.E) :
    ∃ (Z' : Panel 2 (line E).H Ix) (R' : Coeff (line E).H Ix),
      BettiBranches Z' ∧ IsLegendre Z' ∧ R'.P = Z'.P ∧
      R'.toArithmeticSystem = Z'.toArithmeticSystem ∧ Z'.P = Z.P ∧ Z'.shift = Z.shift ∧
      ScalarTwist R R' ∧
      ∃ spec' : LegendreFamily.Spec R',
        Nonempty (IntegralCusp Q.toCorrected (spec'.good.integral.pull f)) ∧
        ∃ v : Ix → ℚ, v ≠ 0 ∧
          ((R'.pull f).tr _ _ Q.a.inertia).val *ᵥ ((algebraMap ℚ ℚ_[2]) ∘ v) =
            (algebraMap ℚ ℚ_[2]) ∘ v ∧
          ∀ p, ((R'.pull f).tr _ _ (Q.a.up Q.a p)).val *ᵥ ((algebraMap ℚ ℚ_[2]) ∘ v) =
            (algebraMap ℚ ℚ_[2]) ∘ v := by
  obtain ⟨M⟩ := CurveAnchor.Legendre.common E
  obtain ⟨m,j,hj,hI,hs⟩ := over_one (x := x) C hC le Q.a M
  obtain ⟨w,χ,hw,zero,read⟩ := kernel_character leg.integral (m.project Q)
  obtain ⟨Z',R',br',leg',spec',per',ar',P',shift',_,_,_,_,action⟩ :=
    twist br leg spec per ar j hj χ
  let c := fun p : D.Route x x => χ.scalar (m.g.send rfl rfl p)
  have hc (p) : c p ≠ 0 := χ.scalar_ne_zero _
  have eig (p) : (Q.tr Q p).val *ᵥ ((algebraMap ℚ ℚ_[2]) ∘ w) =
      c p • ((algebraMap ℚ ℚ_[2]) ∘ w) := by
    rw [← m.tr Q Q p]
    exact read _
  have up (p) : ((R'.pull f).tr _ _ (Q.a.up Q.a p)).val =
      (c p)⁻¹ • ((Z.toArithmeticSystem.pull f).tr _ _ (Q.a.up Q.a p)).val := by
    change (R'.tr _ _ (f.sendLift _ _ (Q.a.up Q.a p))).val = _
    rw [action]
    exact congrArg (fun t => (χ.scalar t)⁻¹ • (Z.tr _ _ (f.sendLift _ _ (Q.a.up Q.a p))).val) (hs p)
  have fixed : ((R'.pull f).tr _ _ Q.a.inertia).val =
      ((Z.toArithmeticSystem.pull f).tr _ _ Q.a.inertia).val := by
    change (R'.tr _ _ (f.sendLift _ _ Q.a.inertia)).val = _
    rw [action, hI, χ.scalar_refl, inv_one, one_smul]
    rfl
  have tw : ScalarTwist R R' := by
    refine ⟨per'.trans (P'.trans per.symm), ?_⟩
    intro s t r
    have tr : (Z.tr s t r).val = (R.tr s t r).val :=
      congrArg (fun A : ArithmeticSystem 2 (line E).H Ix => (A.tr s t r).val) ar.symm
    refine ⟨(χ.scalar (j.send (hj _) (hj _) r))⁻¹, inv_ne_zero (χ.scalar_ne_zero _), ?_⟩
    rw [action, tr]
  refine ⟨Z', R', br', leg', per', ar', P', shift', tw, spec', ?_,
    undo Q R' w hw zero c hc eig fixed up⟩
  refine IntegralCusp.exists_of_loop _ _ F.N₂ ?_ F.square_N₂ ?_ ?_
  · intro h
    apply F.ne_zero
    apply Matrix.map_injective (algebraMap ℚ ℚ_[2]).injective
    exact h.trans (Matrix.map_zero _ (map_zero (algebraMap ℚ ℚ_[2]))).symm
  · change (Corrected.loop (R'.pull f).toArithmeticSystem Q.toCorrected).val = _
    unfold Corrected.loop Corrected.along
    erw [Units.val_mul, Units.val_mul, fixed]
    exact Q.loop
  · intro p
    change ((R'.pull f).tr _ _ (Q.a.up Q.a p)).val.det = _
    rw [up]
    exact up_determinant Q p w hw zero (c p) (hc p) (eig p)

end SectionConjecture.LogBound.LegendreBlock.CMMarked
