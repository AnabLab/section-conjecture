import SectionConjecture.LogBound.PlaneAnchor.CuspDeterminant
import SectionConjecture.LogBound.TateSeeds.TateMarkedAction

/-!
# The primitive quotient of a normalized dyadic cusp

Fxstart 21–44 and [S] 8361–8426. Use the original integral lattice of
the arithmetic system on the chosen ray. The rational correction at the
endpoint need not preserve this lattice. Descend the monodromy equations
first and choose one split quotient before any finite specialization.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneChart.Cubic

open Matrix
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent Coefficients FlagGeneration.CurveDetection
open CurveAnchor LegendreFamily CurveAnchor.Legendre
open SeedEstimates.CuspRoute
open scoped Matrix

local notation "ι" => algebraMap ℤ_[2] ℚ_[2]

variable [Current] {D U : Hall} {x : D.Pt} {e : Edge D.A U.A}
    {V : ArithmeticSystem 2 U Ix}

/-- The integral residue, the chosen split quotient and its arithmetic
equations, all in the original marking of the same ray. -/
structure IntegralCusp (P : Corrected e Ix x) (I : V.Integral) where
  N : Matrix Ix Ix ℤ_[2]
  inertia : (I.trZ _ _ P.a.inertia).val = 1 - N
  nz : N ≠ 0
  nil : N * N = 0
  q : Ix → ℤ_[2]
  v : Ix → ℤ_[2]
  unit : q ⬝ᵥ v = 1
  kill : q ᵥ* N = 0
  cyclo : ∀ p, (I.trZ _ _ (P.a.up P.a p)).val * N =
    (D.chi 2 p).val • (N * (I.trZ _ _ (P.a.up P.a p)).val)
  det : ∀ p, (I.trZ _ _ (P.a.up P.a p)).val.det = ((D.chi 2 p)⁻¹).val

namespace IntegralCusp

/-- Undo the correction in the field before looking at the integral lattice. -/
private theorem residue (P : Corrected e Ix x) (N : Matrix Ix Ix ℚ_[2])
    (nz : N ≠ 0) (nil : N * N = 0) (turn : (Corrected.loop V P).val = 1 - N) :
    let M := 1 - (V.tr _ _ P.a.inertia).val
    M ≠ 0 ∧ M * M = 0 ∧
      ∀ p, (V.tr _ _ (P.a.up P.a p)).val * M =
        ((D.chi 2 p).val : ℚ_[2]) • (M * (V.tr _ _ (P.a.up P.a p)).val) := by
  intro M
  let b := GeneralLinearGroup.map (algebraMap ℚ ℚ_[2]) P.B
  let T := V.tr _ _ P.a.inertia
  have eq : b.val * M * b⁻¹.val = N := by
    change b.val * (1 - T.val) * b⁻¹.val = _
    rw [mul_sub, mul_one, sub_mul, Units.mul_inv,
      show b.val * T.val * b⁻¹.val = 1 - N from turn, sub_sub_cancel]
  have ne : M ≠ 0 := by
    intro h
    apply nz
    rw [← eq, h, mul_zero, zero_mul]
  have back : M = b⁻¹.val * N * b.val := by
    rw [← eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, one_mul,
      Matrix.mul_assoc, Units.inv_mul, mul_one]
  have sqM : M * M = 0 := by
    rw [back, ← sq, Units.conj_pow', sq, nil, mul_zero, zero_mul]
  let P₀ : Corrected e Ix x := ⟨P.a, 1⟩
  have h₀ : (Corrected.loop V P₀).val = 1 - M := by
    simp [Corrected.loop, Corrected.along, P₀, M]
  refine ⟨ne, sqM, fun p => ?_⟩
  simpa only [Corrected.tr, Corrected.along, P₀, map_one, inv_one, one_mul, mul_one] using
    Corrected.cyclo V P₀ P₀ p M sqM h₀ h₀

/-- The integral lifts of the inertia and up routes satisfy the same
equations. The split row is chosen once for all routes and all levels. -/
theorem exists_of_loop (P : Corrected e Ix x) (I : V.Integral) (N : Matrix Ix Ix ℚ_[2])
    (nz : N ≠ 0) (nil : N * N = 0) (turn : (Corrected.loop V P).val = 1 - N)
    (det : ∀ p, (V.tr _ _ (P.a.up P.a p)).val.det = (((D.chi 2 p)⁻¹).val : ℚ_[2])) :
    Nonempty (IntegralCusp P I) := by
  let M := 1 - (I.trZ _ _ P.a.inertia).val
  have inj : Function.Injective (ι) := IsFractionRing.injective ℤ_[2] ℚ_[2]
  have lift (s t) (r : U.Route (U.loc s) (U.loc t)) :
      (ι).mapMatrix (I.trZ s t r).val = (V.tr s t r).val :=
    congrArg Units.val (I.up_trZ s t r)
  have hM : (ι).mapMatrix M = 1 - (V.tr _ _ P.a.inertia).val := by
    unfold M
    rw [map_sub, map_one, lift]
  obtain ⟨hne, hsq, hc⟩ := residue P N nz nil turn
  have neM : M ≠ 0 := by
    intro h
    apply hne
    rw [← hM, h, map_zero]
  have cancel : Function.Injective ((ι).mapMatrix (m := Ix)) := Matrix.map_injective inj
  have sqM : M * M = 0 := by
    apply cancel
    rw [map_mul, hM, hsq, map_zero]
  obtain ⟨q, v, unit, kill⟩ := tate_primitive_row M neM sqM
  refine ⟨M, by unfold M; rw [sub_sub_cancel], neM, sqM, q, v, unit, kill, ?_, ?_⟩
  · intro p
    apply cancel
    have sm (z : ℤ_[2]) (B : Matrix Ix Ix ℤ_[2]) :
        (ι).mapMatrix (z • B) = (z : ℚ_[2]) • (ι).mapMatrix B := by
      ext i j
      exact map_mul (ι) z (B i j)
    rw [map_mul, sm, map_mul, lift, hM]
    exact hc p
  · intro p
    apply inj
    rw [(ι).map_det, lift]
    exact det p

open Modularity.Pat DigitWindows TateRow

local instance : Digit := ⟨2, Nat.prime_two⟩

variable {P : Corrected e Ix x} {I : V.Integral} (S : IntegralCusp P I)
    {K L : Region} (equal : K.len = L.len)

/-- The chosen integral quotient stays split in every prescribed marking. -/
theorem split (m : ℕ) (g : GL Ix ℤ_[2]) :
    let r := PadicInt.toZModPow (p := 2) K.len
    (TateRow.read equal m (TateRow.row r S.q g)).comp (TateRow.lift equal m (TateRow.vector r S.v g)) = AddMonoidHom.id _ := by
  intro r
  exact read_lift equal m _ _ (row_vector r S.q S.v S.unit g)

/-- The negative turn is the actual inertia transport in the original
lattice. Read it between two prescribed markings of the same level. -/
theorem inertia_action (m : ℕ) (g h : GL Ix ℤ_[2]) :
    let r := PadicInt.toZModPow (p := 2) K.len
    (TateRow.read equal m (TateRow.row r S.q h)).comp
        (cop (DP.mat m ((h.val * (I.trZ _ _ P.a.inertia).val * (g⁻¹).val).map r))) =
      read equal m (TateRow.row r S.q g) := by
  intro r
  rw [S.inertia]
  simpa only [neg_one_smul, ← sub_eq_add_neg] using
    read_inertia equal r m S.N S.q S.kill (-1) g h

/-- Apply the two scalar laws to the integral transport of the given up
route. The only matrix comparison needed is that of the prescribed
higher representation with the indicated symmetric power and twist. -/
theorem action (a : ℕ) (p : D.Route x x) (g h : GL Ix ℤ_[2])
    (T : GL (Fin (2*a+1)) ℤ_[2])
    (transport : T.val = (D.chi 2 p).val ^ a •
      DP.mat (2*a) (h.val * (I.trZ _ _ (P.a.up P.a p)).val * (g⁻¹).val)) :
    let r := PadicInt.toZModPow (p := 2) K.len
    let s := PadicInt.toZModPow (p := 2) L.len
    let A := PairedData.stereo (Fin (2*a+1)) K
    let B := PairedData.stereo Unit L
    let π := fun k => TateRow.read equal (2*a) (TateRow.row r S.q k)
    (π h).comp (copP K T.val) = (scale (s ((D.chi 2 p)⁻¹).val ^ a)).comp (π g) ∧
      ∀ y, ccontra (Word K) (GeneralLinearGroup.map r T) (A.tr B (π g) y) =
        A.tr B (π h) (scale (s (D.chi 2 p).val ^ a) y) := by
  exact padic_action equal a S.N _ (D.chi 2 p) S.nz S.nil (S.cyclo p) (S.det p)
    S.q S.v S.unit S.kill g h T transport

end IntegralCusp

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {Z : Panel 2 (line E).H Ix} {R : Coeff (line E).H Ix}
    {F : CurveAnchor.Legendre.Frame Z}
    {f : Pass U (line E).H} {C : Coordinate e f}

/-- Use the twist of the auxiliary Legendre coefficient on the given ray.
The same new system has the original complex periods and shifts, a fixed
rational vector, and a primitive quotient of its integral lattice. -/
theorem normalized_integral_cusp (br : BettiBranches Z) (leg : IsLegendre Z)
    (spec : LegendreFamily.Spec R) (per : R.P = Z.P)
    (ar : R.toArithmeticSystem = Z.toArithmeticSystem)
    (Q : Endpoint C F x) (hC : e.base C.u = 1) (le : E ≤ D.E) :
    ∃ (Z' : Panel 2 (line E).H Ix) (R' : Coeff (line E).H Ix),
      BettiBranches Z' ∧ IsLegendre Z' ∧ R'.P = Z'.P ∧
      R'.toArithmeticSystem = Z'.toArithmeticSystem ∧ Z'.P = Z.P ∧ Z'.shift = Z.shift ∧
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
  refine ⟨Z',R',br',leg',per',ar',P',shift',spec',?_,undo Q R' w hw zero c hc eig fixed up⟩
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

end SectionConjecture.LogBound.PlaneAnchor.PlaneChart.Cubic
