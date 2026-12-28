import SectionConjecture.LogBound.PriceChange.TerminalOffsets

/-!
# Prices on different choices of the same radicals

Trchoice 61–104 and pojunction 155–164. Changing the choice of a
root of a fixed centre can change the terminal action. The same
price works on every marking, including the two final corrections.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange.TerminalBudget

open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Puiseux Arith
open FullRows ScalarGates

variable {L K : Type} [Field K] [NumberField K] (e : L → ℕ+)
    (n D : ℕ) [NeZero n]

private theorem norm_of_power_eq {J : Type} [NormedField J] (σ : K →+* J)
    {u v : K} {r : ℕ} [NeZero r] (h : u ^ r = v ^ r) : ‖σ u‖ = ‖σ v‖ := by
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (NeZero.ne r)).mp
  rw [← norm_pow, ← norm_pow, ← map_pow, ← map_pow, h]

private theorem singleton_of_power_eq {u v : K} (h : u ^ n = v ^ n) :
    scalarBudget e {u} = scalarBudget e {v} := by
  refine GrowthBudget.ext rfl ?_ rfl
  funext w σ
  simp only [scalarBudget, Finset.sum_singleton, norm_of_power_eq σ h]

/-- Both endpoint diagonals and the pure step use the same prices. -/
theorem constantFare_of_powers {a a' b b' : Kˣ}
    (ha : (a : K) ^ n = (a' : K) ^ n) (hb : (b : K) ^ n = (b' : K) ^ n) :
    constantFare e n D a b = constantFare e n D a' b' := by
  have step : pureBudget K e n D a b = pureBudget K e n D a' b' := by
    refine GrowthBudget.ext rfl ?_ rfl
    funext w σ
    simp only [pureBudget, norm_of_power_eq σ ha, norm_of_power_eq σ hb]
  unfold constantFare
  rw [step, singleton_of_power_eq e n ha, singleton_of_power_eq e n hb]

variable [DecidableEq L] (t : L)

/-- The variable endpoint and the step exponent are kept fixed. -/
theorem variableFare_of_power {a a' : Kˣ} (k : ℕ)
    (ha : (a : K) ^ n = (a' : K) ^ n) :
    variableFare e n D a t k = variableFare e n D a' t k := by
  have step : pureVarBudget K e n D a t k (Int.natCast_nonneg k) =
      pureVarBudget K e n D a' t k (Int.natCast_nonneg k) := by
    refine GrowthBudget.ext rfl ?_ rfl
    funext w σ
    simp only [pureVarBudget, norm_of_power_eq σ ha]
  unfold variableFare
  rw [step, singleton_of_power_eq e n ha]

/-- Change the chosen root while retaining the same time parameter. -/
theorem midpoint_of_power {θ ρ ρ' : K} (h : ρ ^ n = ρ' ^ n) :
    midpoint e n D t θ ρ = midpoint e n D t θ ρ' := by
  have step : pureMidBudget K e n D t θ ρ = pureMidBudget K e n D t θ ρ' := by
    refine GrowthBudget.ext rfl ?_ rfl
    funext w σ
    simp only [pureMidBudget, h]
  have diag : midPrice e t n θ ρ = midPrice e t n θ ρ' := by
    refine GrowthBudget.ext rfl ?_ rfl
    change ((scalarBudget e {ρ}).puff (1 / n)).b = ((scalarBudget e {ρ'}).puff (1 / n)).b
    rw [singleton_of_power_eq e n h]
  unfold midpoint
  rw [step, diag]

end SectionConjecture.LogBound.PriceChange.TerminalBudget
