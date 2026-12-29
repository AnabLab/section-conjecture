import SectionConjecture.LogBound.JointPlan.Centres.BracketErrors

/-!
# The two time estimates from one analytic chart

Use one chart function on the disc at zero and its actual local series
at the sampled time. Equations are evaluated on the chart before
division. The common multiplier on point inputs is carried unchanged.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.FactorialColumns

open OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.Transcendence
open Groups PeriodBounds DigitWindows PolyAction Coding
local notation "w∞" => World.inf (RingEquiv.refl ℂ)

variable {h d R : ℕ} {H : Ranks.Hodge h d R} {S : MarkedWires.Shape} {T W : FI}
    {A : HodgeData S H} {ι : A.jets.equationGenerators.α ↪ T.α}
    {F : Type} [Field F] [NumberField F] (e : F →ₐ[ℚ] ℂ)
    {side : Bool} (p : Location (onColumns T W A ι) side) (j : Fin R)
    {x : A.jets.pointVariables.α → PowerSeries F}
    {u : A.jets.pointVariables.α → (Unit → ℂ) → ℂ} {r a ρ B ε : ℝ}

local notation "V₀" => JetData.pointVariables (HodgeData.jets A)
local notation "A₀" => onColumns T W A ι
local notation "s₀" => ((1 / 2 : ℝ) * (a * r))

/-- An equation descending to the coding field has the prescribed quotient error. -/
theorem equation_code_le (N : ℕ) (θ : F) (f : PowerSeries F)
    (P : MvPolynomial (V₀).α F) (Q : MvPolynomial (V₀).α ℂ)
    (image : MvPolynomial.map e.toRingHom P = Q)
    (divides : MvPolynomial.eval₂ PowerSeries.C x P =
      (PowerSeries.X - PowerSeries.C θ) ^ (2 * R - 1) * f)
    (glob : ∀ i, w∞.HasSeries (fun _ : Unit => s₀) (u i) (PowerSeries.map e.toRingHom (x i)))
    (loc : ∀ i, w∞.HasSeriesAt (u i) (fun _ => p.theta)
      (A.jets.displacement i + algebraMap ℂ (PowerSeries ℂ) (p.point i)))
    (bound : w∞.CoeffBound (fun _ : Unit => r) (PowerSeries.map e.toRingHom f) B)
    (ha : 0 < a) (ha' : a < 1) (hρ : 0 < ρ) (ht : ‖p.theta‖ + ρ ≤ s₀) (i : ℕ)
    (cost : (s₀ + ‖e θ‖) ^ (2 * R - 1) * (B * a ^ (N + 1) * 2) ≤ ε * ρ ^ i) :
    ‖PowerSeries.coeff i (p.timeTrace Q) - (translatedQuotient e θ R p.theta N f).coeff i‖ ≤ ε := by
  have hq := w∞.hasSeries_aeval Q glob
  have hm : (PowerSeries.map e.toRingHom).comp PowerSeries.C =
      PowerSeries.C.comp e.toRingHom := RingHom.ext fun _ => PowerSeries.map_C ..
  have eq : MvPolynomial.aeval (fun l => PowerSeries.map e.toRingHom (x l)) Q =
      PowerSeries.map e.toRingHom ((PowerSeries.X - PowerSeries.C θ) ^ (2 * R - 1) * f) := by
    rw [← divides, MvPolynomial.eval₂_comp_left, hm, ← image,
      MvPolynomial.aeval_def, MvPolynomial.eval₂_map, PowerSeries.algebraMap_eq]
    rfl
  rw [eq] at hq
  exact translatedQuotient_le e N R θ f bound ha ha' hq
    (w∞.hasSeriesAt_aeval Q loc) hρ ht i cost

set_option maxHeartbeats 400000 in
/-- Estimate both the scaled point monomials and the unscaled powers of time. -/
theorem input_code_le (N b : ℕ) (l : ScalarInputs (V₀).α R)
    (hs : p.inputScale = (A₀).scales b)
    (glob : ∀ i, w∞.HasSeries (fun _ : Unit => s₀) (u i) (PowerSeries.map e.toRingHom (x i)))
    (loc : ∀ i, w∞.HasSeriesAt (u i) (fun _ => p.theta)
      (A.jets.displacement i + algebraMap ℂ (PowerSeries ℂ) (p.point i)))
    (bound : w∞.CoeffBound (fun _ : Unit => r)
      (PowerSeries.map e.toRingHom (SmallColumns.arc b x l)) B)
    (ha : 0 < a) (ha' : a < 1) (hρ : 0 < ρ) (ht : ‖p.theta‖ + ρ ≤ s₀)
    (i : ℕ) (hi : i < j.val + 1) (cost : B * a ^ (N + 1) * 2 ≤ ε * ρ ^ i) :
    ‖(translatedBracket e p.theta N (SmallColumns.arc b x l)).coeff i -
       (p.inputTaylor j l).coeff i‖ ≤ ε := by
  unfold Location.inputTaylor
  rw [hs]
  rcases l with m | v
  · let P := MvPolynomial.monomial m.val (1 : ℂ)
    let c := (b : ℂ) ^ R
    have hg := (w∞.hasSeries_C (fun _ : Unit => s₀) c).mul (w∞.hasSeries_aeval P glob)
    have hl := (w∞.hasSeriesAt_C (fun _ : Unit => p.theta) c).mul (w∞.hasSeriesAt_aeval P loc)
    have he : PowerSeries.map e.toRingHom (SmallColumns.arc (R := R) b x (.inl m)) =
        PowerSeries.C c * MvPolynomial.aeval (fun l => PowerSeries.map e.toRingHom (x l)) P := by
      rw [SmallColumns.arc, map_mul, PowerSeries.map_C, map_pow, map_natCast, map_monoEval]
      dsimp only [P]
      rw [MvPolynomial.aeval_monomial, map_one, one_mul] <;> rfl
    have hg' : w∞.HasSeries (fun _ : Unit => s₀)
        (fun z => c * MvPolynomial.eval (fun i => u i z) P)
        (PowerSeries.map e.toRingHom (SmallColumns.arc (R := R) b x (.inl m))) := by
      rw [he]
      exact hg
    have h := translatedBracket_le e N (SmallColumns.arc (R := R) b x (.inl m))
      bound ha ha' hg' hl hρ ht i cost
    change ‖_ - PowerSeries.coeff i (PowerSeries.C c * p.timeTrace P)‖ ≤ ε at h
    rw [PowerSeries.coeff_C_mul] at h
    change ‖_ - (Polynomial.C (((b ^ R : ℕ) : ℂ)) * p.timeTaylor j P).coeff i‖ ≤ ε
    have coeff : (p.timeTaylor j P).coeff i = PowerSeries.coeff i (p.timeTrace P) := by
      unfold Location.timeTaylor
      rw [PowerSeries.coeff_trunc, ite_eq_left hi]
    rw [Polynomial.coeff_C_mul, Nat.cast_pow, coeff]
    exact h
  · have hg : w∞.HasSeries (fun _ : Unit => s₀) (fun z => z () ^ (v.val + 1))
        (PowerSeries.map e.toRingHom (SmallColumns.arc (R := R) b x (.inr v))) := by
      rw [SmallColumns.arc, map_pow, PowerSeries.map_X]
      exact (w∞.hasSeries_X _ ()).pow _
    have hl := (w∞.hasSeriesAt_apply (fun _ : Unit => p.theta) ()).pow (v.val + 1)
    have h := translatedBracket_le e N (SmallColumns.arc (R := R) b x (.inr v))
      bound ha ha' hg hl hρ ht i cost
    change ‖_ - PowerSeries.coeff i
      ((PowerSeries.C p.theta + PowerSeries.X) ^ (v.val + 1))‖ ≤ ε at h
    change ‖_ - (Polynomial.C ((1 : ℕ) : ℂ) *
      (Polynomial.X + Polynomial.C p.theta) ^ (v.val + 1)).coeff i‖ ≤ ε
    have coeff : ((Polynomial.X + Polynomial.C p.theta) ^ (v.val + 1)).coeff i =
        PowerSeries.coeff i ((PowerSeries.C p.theta + PowerSeries.X) ^ (v.val + 1)) := by
      rw [← Polynomial.coeff_coe, Polynomial.coe_pow, Polynomial.coe_add,
        Polynomial.coe_X, Polynomial.coe_C,
        add_comm (PowerSeries.X : PowerSeries ℂ) (PowerSeries.C p.theta)]
    rw [Nat.cast_one, map_one, one_mul, coeff]
    exact h

end SectionConjecture.LogBound.JointPlan.Centres.FactorialColumns
