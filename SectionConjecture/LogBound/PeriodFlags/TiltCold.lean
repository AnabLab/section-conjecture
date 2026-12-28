import SectionConjecture.LogBound.PeriodFlags.Tilt
import SectionConjecture.LogBound.PeriodFlags.JetBlocks
import SectionConjecture.LogBound.PeriodFlags.JetWeights
import OAI.AlgebraicGeometry.ZilberPink.Availability.EmbeddingReturn
import OAI.AlgebraicGeometry.ZilberPink.Availability.HodgeCocharacter

/-!
# Reading the shifted jet on the desk of specialization

The actual twist puts the common offset into the weight of the panel.
Thus one cuts at twice the marker itself. The dormant flag shifts by R,
and the constant scalar in the comparison matrix fixes all subspaces.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PeriodFlags

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open OAI.AlgebraicGeometry.ZilberPink Availability
open PeriodLemmas.Kummer MarkedCharts Matrix
open FlagInterpolation (push std mem_std)
open JointPlan.Centres.Restriction.Basis (movingWeight)

attribute [local instance] etaleAnFacts PeriodSystems.TateCharacter.Theory.holds

variable {G H : Hall} {I : Type} [DecidableEq I] [Fintype I]

/-- Tate transport pulls back along the same route as the underlying panel. -/
theorem tilt_pull (X : Panel 2 H I) (R : ℕ) (r : Pass G H) :
    (tilt X R).pull r = tilt (X.pull r) R := by
  apply Panel.ext
  · apply HodgeSystem.ext
    · apply ArithmeticSystem.ext
      · funext s t q
        change ((ArithmeticSystem.powers 2 H I (-(R : ℤ))).pull r).tr s t q *
          (X.pull r).tr s t q =
          (ArithmeticSystem.powers 2 G I (-(R : ℤ))).tr s t q * (X.pull r).tr s t q
        rw [ArithmeticSystem.pull_powers]
      · rfl
    · rfl
  · rfl

/-- The pullback uses the original integral frame. -/
theorem tilt_pull_integral {X : Panel 2 H I} (R : ℕ) (r : Pass G H)
    (hx : (X.pull r).toArithmeticSystem.Integral) :
    ((tilt X R).pull r).toArithmeticSystem.Integral := by
  rw [tilt_pull]
  exact inverseTate_integral hx R

/-- The scalar on the integral lift is measured on the projected route. -/
theorem tilt_pull_trZ {X : Panel 2 H I} {R : ℕ} (r : Pass G H)
    (hx : (X.pull r).toArithmeticSystem.Integral)
    (ht : ((tilt X R).pull r).toArithmeticSystem.Integral)
    (s t : G.Mark) (q : G.Route (G.loc s) (G.loc t)) :
    ht.trZ s t q = (scale 2 (r.sendLift s t q))⁻¹ ^ R • hx.trZ s t q := by
  apply ArithmeticSystem.Integral.up_injective
  rw [ht.up_trZ, tilt_pull, ← inverseTate_trZ_sendLift hx R s t q r,
    (inverseTate_integral hx R).up_trZ] <;> rfl

/-- The Hodge filtration shifts once, in the original Betti basis. -/
theorem tilt_pull_F (X : Panel 2 H I) (R : ℕ) (r : Pass G H) (v : G.Mark) (k : ℤ) :
    (((tilt X R).pull r).fiber v).F k = (X.fiber (r.lift v)).F (k - R) := rfl

/-- In the dormant tape it is the target of the return that supplies the mark. -/
theorem tilt_pull_quiescent (X : Panel 2 H I) (R : ℕ) (r : Pass G H)
    (z : EmbeddingReturn G) (k : ℤ) :
    quiescent (z.shot ((tilt X R).pull r)).H k =
      quiescent (z.shot (X.pull r)).H (k - R) := by
  rw [PointComparison.H, quiescent_mu, PointComparison.H, quiescent_mu] <;> rfl

/-- The extra Tate period scales every column by the same unit. -/
theorem tilt_pull_push (X : Panel 2 H I) (R : ℕ) (r : Pass G H)
    (v : G.Mark) (F : ModuleFlag ℂ I) :
    push (((tilt X R).pull r).P v).val F = push ((X.pull r).P v).val F := by
  let c := tatePeriodUnit ^ (R : ℤ)
  have e : (((tilt X R).pull r).P v).val.mulVecLin =
      c.val • ((X.pull r).P v).val.mulVecLin := by
    change (GeneralLinearGroup.scalar I c * (X.pull r).P v).val.mulVecLin = _
    rw [Units.val_mul, scalar_val, Matrix.smul_mul, Matrix.one_mul]
    apply LinearMap.ext
    intro x
    exact Matrix.smul_mulVec _ _ _
  funext k
  unfold push
  rw [e]
  exact Submodule.map_smul _ _ _ c.ne_zero

/-- The active tape is shifted by its de Rham index alone. -/
theorem tilt_pull_push_shift (X : Panel 2 H I) (R : ℕ) (r : Pass G H)
    (v : G.Mark) (F : ModuleFlag ℂ I) (k : ℤ) :
    push (((tilt X R).pull r).P v).val (F.shift R) k =
      push ((X.pull r).P v).val F (k - R) := by
  rw [tilt_pull_push] <;> rfl

variable {h d R : ℕ} {A B : Panel 2 H (Unit ⊕ Fin h)}
    {y : Fin h → H.Aˣ} {logs : Fin h → C(H.Mark, ℂ)}
    {hz : ∀ j v, Complex.exp (logs j v) = H.eval v (y j)}
    {U : Panel 2 H (Request h d)} {V : Panel 2 H (Request h (R - 1))}

/-- The hypotheses for the original polynomial powers suffice for the
integral marking of the shifted panel on the chosen desk. -/
theorem tilt_jetSum_integral_pull (r : Pass G H)
    (ha : (A.pull r).toArithmeticSystem.Integral) (hb : CommonBoundary hz B)
    (hu : PolynomialPower A d U) (hv : PolynomialPower B (R - 1) V) :
    ((tilt (jetSum (R := R) U V) R).pull r).toArithmeticSystem.Integral :=
  tilt_pull_integral R r (jetSum_integral_pull (R := R) r hu hv ha (hb.integral.pull r))

/-- The inverse generator ratio occurs once on the entire two-block action. -/
theorem tilt_jetSum_trZ (r : Pass G H)
    (hx : ((jetSum (R := R) U V).pull r).toArithmeticSystem.Integral)
    (ht : ((tilt (jetSum (R := R) U V) R).pull r).toArithmeticSystem.Integral)
    (hu : (U.pull r).toArithmeticSystem.Integral)
    (hv : (V.pull r).toArithmeticSystem.Integral)
    (s t : G.Mark) (q : G.Route (G.loc s) (G.loc t)) :
    ht.trZ s t q = (scale 2 (r.sendLift s t q))⁻¹ ^ R •
      glSum (hu.trZ s t q, glTens ((1 : GL (Request h d) ℤ_[2]), hv.trZ s t q)) := by
  rw [tilt_pull_trZ r hx ht, jetSum_trZ (R := R) r hx hu hv]

/-- In descending weight notation the coordinate degrees decrease by 2R. -/
theorem tilt_jetSum_weight (r : Pass G H) (v : G.Mark)
    (ha : ∀ k, (A.fiber (r.lift v)).W k = std (-AbelianPanel.relativeWeight) (-k))
    (hb : CommonBoundary hz B) (hu : PolynomialPower A d U) (hv : PolynomialPower B (R - 1) V)
    (k : ℤ) :
    (((tilt (jetSum (R := R) U V) R).pull r).fiber v).W k =
      std (fun i => jetDegrees h d R i - 2 * (R : ℤ)) (-k) := by
  change ((jetSum (R := R) U V).fiber (r.lift v)).W (k - ((R : ℤ) + R)) = _
  rw [jetSum_weight (R := R) (r.lift v) ha hb hu hv]
  ext x
  rw [mem_std, mem_std]
  refine forall_congr' fun i => imp_congr ?_ Iff.rfl
  omega

/-- The same integral marker cutoff, now with the common offset absorbed
by the weight filtration of the panel. -/
theorem tilt_jetSum_weight_cut (r : Pass G H) (v : G.Mark)
    (ha : ∀ k, (A.fiber (r.lift v)).W k = std (-AbelianPanel.relativeWeight) (-k))
    (hb : CommonBoundary hz B) (hu : PolynomialPower A d U) (hv : PolynomialPower B (R - 1) V)
    (T : ModuleFlag ℚ (Ix h d R))
    (ht : ∀ k, T.vecScale (Rat.castHom ℂ) k =
      (((tilt (jetSum (R := R) U V) R).pull r).fiber v).W (-k)) (t : ℝ) :
    T (-⌊2 * t⌋) = Submodule.pi {c | t < movingWeight (R := R) c} ⊥ := by
  let T₀ := T.shift ((R : ℤ) + R)
  have ht₀ (k : ℤ) : T₀.vecScale (Rat.castHom ℂ) k =
      ((jetSum (R := R) U V).fiber (r.lift v)).W (-k) := by
    change T.vecScale (Rat.castHom ℂ) (k - ((R : ℤ) + R)) = _
    rw [ht]
    change ((jetSum (R := R) U V).fiber (r.lift v)).W
      (-(k - ((R : ℤ) + R)) - ((R : ℤ) + R)) = _
    rw [show -(k - ((R : ℤ) + R)) - ((R : ℤ) + R) = -k by omega]
  have idx : -⌊2 * t⌋ = -⌊2 * (t - R)⌋ - ((R : ℤ) + R) := by
    rw [show 2 * (t - R) = 2 * t - (↑((R : ℤ) + R) : ℝ) by push_cast; ring,
      Int.floor_sub_intCast]
    omega
  rw [idx]
  exact jetSum_weight_cut (R := R) (r.lift v) ha hb hu hv T₀ ht₀ t

end SectionConjecture.LogBound.PeriodFlags
