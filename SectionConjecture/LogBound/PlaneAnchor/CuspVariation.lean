import SectionConjecture.LogBound.LegendreBlock.TateVariation
import SectionConjecture.LogBound.PlaneAnchor.IntegralCusp

/-!
# The full twisted Legendre system on the marked cusp

Fxstart 10–44 and [S] 8297–8426. Read the original integral transport
of the full variation between two prescribed markings above the ray.
The change of marking uses the two actual docks. After reduction the
same quotient works for the transition, inertia and the arithmetic lift.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneChart.Cubic.IntegralCusp

open Matrix
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Modularity.Pat DigitWindows
open OAI.AlgebraicGeometry.ZilberPink Tangent Coefficients FlagGeneration.CurveDetection
open CurveAnchor LegendreFamily SeedEstimates.CuspRoute
open scoped Matrix

local notation "ι" => algebraMap ℤ_[2] ℚ_[2]

variable {U : Hall} {o s t : U.Mark}

/-- Change both endpoints of a self-route by the indicated markings. -/
def between (l : U.loc o = U.loc s) (r : U.loc o = U.loc t)
    (p : U.Route (U.loc o) (U.loc o)) : U.Route (U.loc s) (U.loc t) :=
  (U.dock l.symm).trans (p.trans (U.dock r))

private lemma chi_between (l : U.loc o = U.loc s) (r : U.loc o = U.loc t)
    (p : U.Route (U.loc o) (U.loc o)) : U.chi 2 (between l r p) = U.chi 2 p := by
  rw [between, Hall.chi_trans, Hall.chi_trans, Hall.chi_dock, Hall.chi_dock, one_mul, mul_one]

private lemma trZ_between {X : ArithmeticSystem 2 U Ix} (I : X.Integral)
    (l : U.loc o = U.loc s) (r : U.loc o = U.loc t) (p : U.Route (U.loc o) (U.loc o)) :
    I.trZ s t (between l r p) =
      I.trZ o t (U.dock r) * I.trZ o o p * (I.trZ o s (U.dock l))⁻¹ := by
  have back : X.tr s o (U.dock l.symm) * X.tr o s (U.dock l) = 1 := by
    rw [← X.tr_trans, ← Hall.dock_trans, Hall.dock_rfl, X.tr_refl]
  apply eq_mul_inv_iff_mul_eq.mpr
  apply ArithmeticSystem.Integral.up_injective
  simp only [map_mul, ArithmeticSystem.Integral.up_trZ, between]
  rw [X.tr_trans s o t, X.tr_trans o o t, mul_assoc _ (X.tr s o _), back, mul_one]

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {V : Coeff (line E).H Ix} (spec : LegendreFamily.Spec V) (f : Pass U (line E).H)

include spec in
/-- The integral system used before taking the scalar quotient. -/
theorem powerIntegral (a : ℕ) :
    (((Coeff.plus^[a]) (V.sym (2*a))).toArithmeticSystem.pull f).Integral :=
  (LegendreBlock.tate_variation spec a).1.integral.pull f

/-- On every route, descend the arithmetic formula for the full system
from the field to the lattice. The cyclotomic factor is read on U. -/
theorem power_trZ (a : ℕ) (s t : U.Mark) (p : U.Route (U.loc s) (U.loc t)) :
    ((powerIntegral spec f a).trZ s t p).val =
      (U.chi 2 p).val ^ a • DP.mat (2*a) ((spec.good.integral.pull f).trZ s t p).val := by
  let W := (Coeff.plus^[a]) (V.sym (2*a))
  have hW : ((powerIntegral spec f a).trZ s t p).val.map (ι) =
      (W.tr (f.lift s) (f.lift t) (f.sendLift s t p)).val :=
    congrArg Units.val ((powerIntegral spec f a).up_trZ s t p)
  have hV : ((spec.good.integral.pull f).trZ s t p).val.map (ι) =
      (V.tr (f.lift s) (f.lift t) (f.sendLift s t p)).val :=
    congrArg Units.val ((spec.good.integral.pull f).up_trZ s t p)
  have tr := (LegendreBlock.tate_variation spec a).2.2.2.2.2.2
    (f.lift s) (f.lift t) (f.sendLift s t p)
  rw [f.chi_sendLift, ← hV, DP.mat_map] at tr
  apply Matrix.map_injective (IsFractionRing.injective ℤ_[2] ℚ_[2])
  refine hW.trans (tr.trans ?_)
  ext i j
  exact ((map_mul (ι) _ _).trans (congrArg (· * _) (map_pow (ι) _ a))).symm

/-- Integral binary change of marking from the chosen base marking. -/
def marking (l : U.loc o = U.loc s) : GL Ix ℤ_[2] :=
  (spec.good.integral.pull f).trZ o s (U.dock l)

/-- The two markings in the high-rank transport are the actual binary
dock transports, with the inverse at the starting end. -/
theorem power_between (a : ℕ) (l : U.loc o = U.loc s) (r : U.loc o = U.loc t)
    (p : U.Route (U.loc o) (U.loc o)) :
    ((powerIntegral spec f a).trZ s t (between l r p)).val =
      (U.chi 2 p).val ^ a • DP.mat (2*a)
        ((marking spec f r).val * ((spec.good.integral.pull f).trZ o o p).val *
          (marking spec f l)⁻¹.val) := by
  rw [power_trZ spec f, chi_between, trZ_between, Units.val_mul, Units.val_mul]
  rfl

local instance : Digit := ⟨2, Nat.prime_two⟩

open TateRow

variable {K L : Region} (equal : K.len = L.len)

/-- The dock between the prescribed marks transports both the quotient
and its section. This uses the integral transport of the full system. -/
theorem power_shift (a : ℕ) (l : U.loc o = U.loc s) (r : U.loc o = U.loc t)
    (q v : Ix → ℤ_[2]) :
    let ρ := PadicInt.toZModPow (p := 2) K.len
    let g := marking spec f l
    let h := marking spec f r
    let T := (powerIntegral spec f a).trZ s t (U.dock (l.symm.trans r))
    (TateRow.read equal (2*a) (TateRow.row ρ q h)).comp (copP K T.val) =
        TateRow.read equal (2*a) (TateRow.row ρ q g) ∧
      (copP K T.val).comp (TateRow.lift equal (2*a) (TateRow.vector ρ v g)) =
        TateRow.lift equal (2*a) (TateRow.vector ρ v h) := by
  intro ρ g h T
  refine padic_shift equal (2*a) q v g h T.val ?_
  have ht : between l r (.refl _) = U.dock (l.symm.trans r) := by
    rw [between, Site.FPath.refl_trans, ← Hall.dock_trans]
  have h₁ : (spec.good.integral.pull f).trZ o o (.refl _) = 1 := by
    apply ArithmeticSystem.Integral.up_injective
    rw [ArithmeticSystem.Integral.up_trZ, map_one, ArithmeticSystem.tr_refl]
  have hχ : U.chi 2 (x := U.loc o) (y := U.loc o) (.refl _) = 1 := by
    rw [← U.sail_refl, Hall.chi_sail (p := 2)]
  unfold T
  rw [← ht, power_between spec f, hχ, Units.val_one, one_pow, one_smul, h₁, Units.val_one, mul_one]

variable [Current] {D : Hall} {x : D.Pt} {e : Edge D.A U.A}
    {P : Corrected e Ix x} (S : IntegralCusp P (spec.good.integral.pull f))

private theorem chi_inertia (P : Corrected e Ix x) : U.chi 2 P.a.inertia = 1 := by
  refine (Edge.chi_up 2 (H := D) (J := U) (x := x) (y := x)
    (u := U.loc (P.a.lift 1)) (v := U.loc (P.a.lift 1))
    P.a.runs (P.a.runs.turn 1) (.refl _)).trans ?_
  rw [← D.sail_refl, Hall.chi_sail (p := 2)]

/-- The negative turn gives trivial action on the scalar quotient on
every pair of bands in the two chosen markings. -/
theorem power_inertia (a : ℕ) (l : U.loc P.mark = U.loc s) (r : U.loc P.mark = U.loc t) :
    let ρ := PadicInt.toZModPow (p := 2) K.len
    let g := marking spec f l
    let h := marking spec f r
    let T := (powerIntegral spec f a).trZ s t (between l r P.a.inertia)
    (TateRow.read equal (2*a) (TateRow.row ρ S.q h)).comp (copP K T.val) =
      TateRow.read equal (2*a) (TateRow.row ρ S.q g) := by
  intro ρ g h T
  unfold T
  rw [power_between spec f, chi_inertia P, Units.val_one, one_pow, one_smul, copP_eq,
    dropP, ← DP.mat_map]
  exact S.inertia_action equal (2*a) g h

/-- The same integral variation on every lifted arithmetic route, with
inverse cyclotomic power on wires and forward power on dual labels.
There is no assumption on the matrix of the higher transport. -/
theorem power_action (a : ℕ) (p : D.Route x x)
    (l : U.loc P.mark = U.loc s) (r : U.loc P.mark = U.loc t) :
    let ρ := PadicInt.toZModPow (p := 2) K.len
    let σ := PadicInt.toZModPow (p := 2) L.len
    let A := PairedData.stereo (Fin (2*a+1)) K
    let B := PairedData.stereo Unit L
    let π := fun k => TateRow.read equal (2*a) (TateRow.row ρ S.q k)
    let g := marking spec f l
    let h := marking spec f r
    let T := (powerIntegral spec f a).trZ s t (between l r (P.a.up P.a p))
    (π h).comp (copP K T.val) = (scale (σ ((D.chi 2 p)⁻¹).val ^ a)).comp (π g) ∧
      ∀ y, ccontra (Word K) (GeneralLinearGroup.map ρ T) (A.tr B (π g) y) =
        A.tr B (π h) (scale (σ (D.chi 2 p).val ^ a) y) := by
  intro ρ σ A B π g h T
  refine S.action equal a p g h T ?_
  have hχ : U.chi 2 (P.a.up P.a p) = D.chi 2 p :=
    Edge.chi_up 2 (H := D) (J := U) (x := x) (y := x)
      (u := U.loc (P.a.lift 1)) (v := U.loc (P.a.lift 1)) P.a.runs P.a.runs p
  unfold T
  rw [power_between spec f, hχ]

end SectionConjecture.LogBound.PlaneAnchor.PlaneChart.Cubic.IntegralCusp
