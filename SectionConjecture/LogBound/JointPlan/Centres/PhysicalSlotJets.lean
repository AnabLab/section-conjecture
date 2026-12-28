import SectionConjecture.LogBound.Coding.SmallColumns
import SectionConjecture.LogBound.JointPlan.Centres.LogTaylorColumns

/-!
# Reading point and time polynomials in the original displacement slots

The integer, basis, shutter and factorial letters do not enter the
shared polynomials. The constant coefficient of a time power belongs
to the point summand of the joint space.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.Coding.SmallColumns

open OAI.NumberTheory.Transcendence Groups
open JointPlan.Centres Equations.Jet MvPolynomial
open OutputJets Components.Polynomials

variable {V : FI} {K : Type} [Field K] (σ : K →+* ℂ) (z : output V → ℂ) (n : ℕ)

/-- The original point and time coordinates in the displaced output algebra. -/
def jetLetters : Option V.α → Ambient.Space ℂ (output V) n :=
  (Ambient.coord n z ∘ position V) ∘ point V

theorem onSlots_map (P : MvPolynomial (Option V.α) K) :
    onSlots σ z n P = aeval (jetLetters (V := V) z n) (MvPolynomial.map σ P) := by
  rw [onSlots, eval_map, aeval_def, eval₂_map]
  rfl

theorem onSlots_integral (P : MvPolynomial (Option V.α) ℤ) :
    onSlots σ z n (MvPolynomial.map (algebraMap ℤ K) P) =
      aeval (jetLetters (V := V) z n) P := by
  rw [onSlots, eval_map, eval₂_map, aeval_def]
  exact congrArg (fun g => eval₂ g (jetLetters (V := V) z n) P)
    (RingHom.ext_int _ _)

end SectionConjecture.LogBound.Coding.SmallColumns

namespace SectionConjecture.LogBound.JointPlan.Centres

open OAI.NumberTheory.Transcendence Groups PeriodBounds DigitWindows PolyAction
open Equations.Jet MvPolynomial

variable {h d R : ℕ} {H : Ranks.Hodge h d R} {S : MarkedWires.Shape}
  (a : HodgeData S H) (j : Fin R)

/-- Include the constant in the point component and the positive powers in the time slot. -/
theorem HodgeData.includeJet_timeSeries (g : PowerSeries ℂ) :
    a.includeJet j (TimeJet.inJoint a.jets.pointVariables.α j.val (TimeJet.project j.val g)) =
      Polynomial.aeval (Ambient.delta ℂ a.outputVariables.α (j.val + 1)
        (a.outputCoordinates (.inr ()))) (PowerSeries.trunc (j.val + 1) g) := by
  let t := Ambient.delta ℂ a.outputVariables.α (j.val + 1) (a.outputCoordinates (.inr ()))
  change a.pointMap j (PowerSeries.coeff 0 g • 1) +
    (∑ i : Fin j.val, PowerSeries.coeff (i.val + 1) g • t ^ (i.val + 1)) = _
  rw [map_smul, map_one, Polynomial.aeval_def, PowerSeries.eval₂_trunc_eq_sum_range,
    Finset.sum_range_succ']
  conv_rhs => rw [add_comm]
  rw [Fin.sum_univ_eq_sum_range
      (fun i => PowerSeries.coeff (i + 1) g • t ^ (i + 1))]
  simp only [pow_zero]
  have act (c : ℂ) (v : Ambient.Space ℂ a.outputVariables.α (j.val + 1)) :
      c • v = algebraMap ℂ (Ambient.Space ℂ a.outputVariables.α (j.val + 1)) c * v :=
    Algebra.smul_def c v
  refine congrArg₂ (· + ·) (act (PowerSeries.coeff 0 g) 1) ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  exact act (PowerSeries.coeff (i + 1) g) (t ^ (i + 1))

theorem HodgeData.includeJet_timePower (θ : ℂ) (k : ℕ) (hk : k < j.val + 1) :
    a.includeJet j (JetArc.timePower a.jets.pointVariables.α j.val θ k) =
      (Ambient.delta ℂ a.outputVariables.α (j.val + 1) (a.outputCoordinates (.inr ())) +
        algebraMap ℂ (Ambient.Space ℂ a.outputVariables.α (j.val + 1)) θ) ^ k := by
  have hd : ((Polynomial.X + Polynomial.C θ) ^ k).natDegree < j.val + 1 := by
    rw [Polynomial.natDegree_pow_X_add_C]
    exact hk
  rw [JetArc.timePower, HodgeData.includeJet_timeSeries, ← Polynomial.coe_X,
    ← Polynomial.coe_C, ← Polynomial.coe_add, ← Polynomial.coe_pow,
    PowerSeries.trunc_coe_eq_self hd, map_pow, map_add, Polynomial.aeval_X, Polynomial.aeval_C]

namespace FactorialColumns

open Coding Coding.OutputJets Coding.SmallColumns

variable {K : Type} [Field K] (σ : K →+* ℂ) (T W : FI) (ι : a.jets.equationGenerators.α ↪ T.α)
    (y : output a.jets.pointVariables → ℂˣ)

local notation "A₀" => onColumns T W a ι
local notation "z₀" => (fun i => Units.val (y i))

theorem includeJet_pointPolynomial (P : MvPolynomial a.jets.pointVariables.α ℂ) :
    (A₀).includeJet j (JetArc.polynomialColumn (pointValues A₀ y) P) =
      aeval ((jetLetters (V := a.jets.pointVariables) z₀ (j.val + 1)) ∘ some) P := by
  simp only [JetArc.polynomialColumn, JetArc.pointColumn, HodgeData.includeJet,
    Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
  erw [pointMap_taylor A₀ j y P, Ambient.taylor, aeval_rename]
  rfl

theorem onSlots_point (P : MvPolynomial a.jets.pointVariables.α K) :
    onSlots σ z₀ (j.val + 1) (rename some P) =
      (A₀).includeJet j (JetArc.polynomialColumn (pointValues A₀ y) (MvPolynomial.map σ P)) := by
  rw [onSlots_map, map_rename, aeval_rename]
  exact (includeJet_pointPolynomial a j T W ι y (MvPolynomial.map σ P)).symm

/-- At a reserved equation address, evaluation uses the ordinary embedded column. -/
theorem onSlots_equation (i : (FixedColumns.equations a.jets.pointVariables T R).α) :
    onSlots a.jets.embedding z₀ (j.val + 1) (rename some ((A₀).jets.ordinaryEquationColumn i)) =
      (A₀).includeJet j
        (JetArc.polynomialColumn (pointValues A₀ y) ((A₀).jets.equationColumn i)) := by
  rw [← (A₀).jets.equationColumn_map i]
  exact onSlots_point a j a.jets.embedding T W ι y ((A₀).jets.ordinaryEquationColumn i)

private theorem evalLieProduct {A V : Type} [CommRing A] [Algebra ℂ A]
    (x : V → A) (v : Fin h → V) (μ : Request h d) :
    (∏ i, (x (v i) - 1) ^ μ.exp i) =
      aeval x (∏ i, (X (v i) - 1 : MvPolynomial V ℂ) ^ μ.exp i) := by
  simp only [map_prod, map_pow, map_sub, aeval_X, map_one]

theorem onSlots_lie (μ : Request h d) :
    onSlots σ z₀ (j.val + 1)
      (MvPolynomial.map (algebraMap ℤ K) (lie (V := a.jets.pointVariables)
        (fun i => a.jets.torusAndLie (.inr i)) μ)) =
      (A₀).includeJet j (JetArc.polynomialColumn (pointValues A₀ y) (liePolynomial A₀ μ)) := by
  rw [onSlots_integral]
  erw [lie_eval (V := a.jets.pointVariables) (fun i => a.jets.torusAndLie (.inr i)) μ,
    includeJet_pointPolynomial a j T W ι y (liePolynomial A₀ μ)]
  exact evalLieProduct (jetLetters (V := a.jets.pointVariables) z₀ (j.val + 1) ∘ some)
    (fun i => a.jets.torusAndLie (.inr i)) μ

theorem onSlots_constant :
    onSlots σ z₀ (j.val + 1)
      (MvPolynomial.map (algebraMap ℤ K) (1 : MvPolynomial (Option a.jets.pointVariables.α) ℤ)) =
      (A₀).includeJet j (JetArc.constantColumn a.jets.pointVariables.α j.val 1) := by
  rw [onSlots_integral, map_one]
  simp [JetArc.constantColumn, JetArc.pointColumn, HodgeData.includeJet]
  exact (map_one ((A₀).pointMap j)).symm

end FactorialColumns
end SectionConjecture.LogBound.JointPlan.Centres
