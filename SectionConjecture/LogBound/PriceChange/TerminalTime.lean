import SectionConjecture.LogBound.PriceChange.TerminalOffsets
import SectionConjecture.LogBound.ScalarGates.TimeCost

/-!
# Additive charges of the pure scalar transports

Trchoice 61–107, fxgrid 86–127 and 153–170, Proof-OrdinaryRun §§3 and 9.
Charge the two Taylor diagonals as well as the stored relative action.
At the request embedding the constant roots are charged by the logarithms
of their original centres. The middle unit is free there. For a variable
endpoint the extra diagonal consumes half a time allowance.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange.TerminalBudget

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux PeriodBounds Groups
open PadicSchanuel FourierFrames Polylogarithm
open Arith Real ArcGates ScalarGates TorusActions TorusCovariance FullRows
open Equiv (Perm)

variable {L K : Type} [Field K] [NumberField K]

section Pure

variable [Fintype L]

private theorem constUnit_paid {e : L → ℕ+} (a : Kˣ) :
    RootPaid (scalarBudget e {(a : K)}) (ScalarGates.constUnit L a) := by
  have h : (ArcGates.twoCentre (L := L) (a : K) a.ne_zero).root = ScalarGates.constUnit L a := by
    apply Units.ext
    rfl
  rw [← h]
  exact two_paid a.ne_zero

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {S : Shape} {n : ℕ} [NeZero n] (D : ℕ) (pc : GL S.Wire (ZMod n) →* Perm Λ)
  {i : S.Q} {x y : S.Q → ℂˣ} (A : Route n i x y) (a₀ : Endpoint n x) (b₀ : Endpoint n y)
  (φ : K →+* qbar) (e : L → ℕ+) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
include φ

/-- The constant fare carries the actual pure step with the two marked endpoint diagonals
(trchoice 61–107 and fxgrid 86–127). -/
theorem constantFare_carries (a b : Kˣ) :
    (constantFare e n D a b).Carries
      (ofRelative D pc A a₀ b₀ (ScalarGates.constUnit L a) (ScalarGates.constUnit L b)
        (pureUnit L D hζ (translationAction_add pc i) a b)) := by
  apply ofRelative_paid D pc A a₀ b₀ (φ := φ)
  · rw [upU_pureUnit]
    exact stored_pureGate φ e D hζ (translationAction_add pc i) a b
  · exact constUnit_paid a
  · exact constUnit_paid b

variable [DecidableEq L]

/-- The variable fare carries the pure step into the time variable in additive modes
(trchoice 79–88 and Proof-OrdinaryRun §3). -/
theorem variableFare_carries (a : Kˣ) (t : L) (k : ℕ) :
    (variableFare e n D a t k).Carries
      (ofRelative D pc A a₀ b₀ (ScalarGates.constUnit L a) (rampRoot t k)
        (pureVarUnit e D hζ (translationAction_add pc i) a t k)) := by
  apply ofRelative_paid D pc A a₀ b₀ (φ := φ)
  · rw [upU_pureVarUnit]
    exact stored_pureVarGate φ e D hζ (translationAction_add pc i) a t (Int.natCast_nonneg k)
  · exact constUnit_paid a
  · exact rampRoot_paid t k

/-- The same fare carries the pure return from the time variable with the endpoint roots
exchanged (trchoice 79–88 and Proof-OrdinaryRun §3). -/
theorem variableFare_carries_reverse (a : Kˣ) (t : L) (k : ℕ) :
    (variableFare e n D a t k).Carries
      (ofRelative D pc A a₀ b₀ (rampRoot t k) (ScalarGates.constUnit L a)
        (pureVarUnit e D hζ (translationAction_add pc i) a t k)⁻¹) := by
  rw [variableFare, price_swap]
  apply ofRelative_paid D pc A a₀ b₀ (φ := φ)
  · rw [map_inv, upU_pureVarUnit]
    exact (stored_pureVarGate φ e D hζ (translationAction_add pc i) a t (Int.natCast_nonneg k)).inv
  · exact rampRoot_paid t k
  · exact constUnit_paid a

end Pure

section Midpoint

variable [DecidableEq L]

section Paid

variable [Fintype L] {S : Shape} {N : ℕ} [NeZero N] {Λ : Type} [Fintype Λ]
    [DecidableEq Λ] (pc : GL S.Wire (ZMod N) →* Perm Λ)
    {i : S.Q} {x y : S.Q → ℂˣ} (A : Route N i x y) (a : Endpoint N x) (b : Endpoint N y)
    (φ : K →+* qbar) (e : L → ℕ+) (D : ℕ) {ζ : K} (hζ : IsPrimitiveRoot ζ N)
    {P : (PEmpty × ZMod N → ZMod N) → Perm Λ} (hP : ∀ d d', P (d + d') = P d * P d')
    {T : (Unit → ZMod N) → Perm Λ} (hT : ∀ d d', T (d + d') = T d * T d')
    (t : L) {θ ρ : K} (hρ : ρ ≠ 0) (hθ : 1 + θ ≠ 0)
include φ hθ

/-- The midpoint budget carries the pure step from `1` to `1 + θ - t`
after restoring additive modes and the prescribed markings
(trchoice 61–107, fxgrid 157–170, Proof-OrdinaryRun §9). -/
theorem midpoint_carries :
    (midpoint e N D t θ ρ).Carries
      (ofRelative D pc A a b oneCentre.root (midCentre e t N θ ρ hρ).root
        (arcGateUnit D hζ hP hT (fun j => j.elim) (fun j => j.elim) oneCentre
          (midCentre e t N θ ρ hρ))) :=
  ofRelative_paid D pc A a b _ _ _ (stored_pureMidGate φ e D hζ hP hT t hρ hθ)
    one_paid (mid_paid hρ hθ)

/-- The midpoint budget also carries the reverse pure step, with the
two endpoint diagonals charged in the opposite order
(trchoice 61–107, fxgrid 157–170, Proof-OrdinaryRun §9). -/
theorem midpoint_carries_reverse :
    (midpoint e N D t θ ρ).Carries
      (ofRelative D pc A a b (midCentre e t N θ ρ hρ).root oneCentre.root
        (arcGateUnit D hζ hP hT (fun j => j.elim) (fun j => j.elim)
          (midCentre e t N θ ρ hρ) oneCentre)) := by
  rw [midpoint, price_swap]
  exact ofRelative_paid D pc A a b _ _ _ (stored_pureMidGate_back φ e D hζ hP hT t hρ hθ)
    (mid_paid hρ hθ) one_paid

end Paid

/-- At the request embedding the full additive midpoint budget has zero
time cost. The two diagonal additions preserve the time slope and poles,
and their offsets vanish at this finite place (fxgrid 86–127, 157–170). -/
theorem midpoint_time (e : L → ℕ+) {N : ℕ} (D : ℕ) (t : L)
    {p : Nat.Primes} {σ : K →+* completedAt (some p)} {θ ρ : K}
    (hN : ¬ p.val ∣ N) (hθ : ‖σ (1 + θ)‖ = 1) (hρ : ‖σ ρ‖ = 1) :
    TimeCost σ t D 0 0 (midpoint e N D t θ ρ) := by
  have h := TimeCost.middle e D t hN hθ hρ
  refine ⟨fun j _ => by rw [midpoint_m]; rfl, ?_, ?_, ?_⟩
  · rw [midpoint_h]
    exact h.slope
  · rw [midpoint_m]
    norm_num
  · simpa [midpoint, price, modePrice, midPrice, GrowthBudget.merge_b, GrowthBudget.puff_b,
      GrowthBudget.dilate_b, scalarBudget, infinity, hρ] using h.offset

end Midpoint

variable (e : L → ℕ+) {n : ℕ} (D : ℕ) {p : Nat.Primes} (σ : K →+* completedAt (some p))
    (t : L)

private theorem constant_diagonal (n : ℕ) (a : Kˣ) :
    TimeCost σ t D 0 |log ‖σ ((a : K) ^ n)‖|
      (modePrice D n (scalarBudget e {(a : K)})) := by
  constructor
  · intro i _
    simp [modePrice, scalarBudget]
  · rfl
  · simp [modePrice, scalarBudget]
  · simp only [modePrice, GrowthBudget.puff_b, GrowthBudget.dilate_b, scalarBudget,
      Finset.sum_singleton, reduceCtorEq, ite_false, add_zero, Nat.cast_mul, map_pow,
      norm_pow, log_pow, abs_mul, Nat.abs_cast]
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (abs_nonneg (log ‖σ (a : K)‖))]

/-- At the request embedding the diagonal charges use only the two unrooted
centres. In particular, unit centres give a zero local offset. -/
theorem constantFare_time [NeZero n] (a b : Kˣ) (hn : ¬p.val ∣ n) :
    TimeCost σ t D 0 (3 * (|log ‖σ ((a : K) ^ n)‖| + |log ‖σ ((b : K) ^ n)‖|))
      (constantFare e n D a b) := by
  have paid := (constant_diagonal e D σ t n b).merge
    ((TimeCost.constant e D t a b hn σ).merge (constant_diagonal e D σ t n a))
  rw [zero_add, zero_add] at paid
  convert paid using 1
  · ring
  · rfl

variable [DecidableEq L]

private theorem variable_diagonal {k : ℕ} (hk : n * k = (e t : ℕ)) :
    TimeCost σ t D (1 / 2) 0 (modePrice D n (rootPrice K e t k)) := by
  constructor
  · intro i hi
    simp [modePrice, rootPrice, Pi.single_eq_of_ne hi]
  · rfl
  · simp only [modePrice, GrowthBudget.puff_m, GrowthBudget.dilate_m, rootPrice,
      Pi.single_eq_same]
    push_cast
    have h : (n : ℝ) * k = (e t : ℝ) := by exact_mod_cast hk
    linarith only [congrArg (fun x : ℝ => x * D) h, Nat.cast_nonneg (α := ℝ) (e t : ℕ)]
  · simp [modePrice, rootPrice]

/-- Charge a variable step in either direction. The constant diagonal adds
one offset allowance and the variable diagonal adds half a time allowance. -/
theorem variableFare_time (a : Kˣ) {k : ℕ} (hk : n * k = (e t : ℕ))
    (hn : ¬p.val ∣ n) (ht : ¬p.val ∣ (e t : ℕ)) :
    TimeCost σ t D (3 / 2) (3 * |log ‖σ ((a : K) ^ n)‖|) (variableFare e n D a t k) := by
  have h : (n : ℤ) * k = (e t : ℤ) := by exact_mod_cast hk
  have paid := (variable_diagonal e D σ t hk).merge
    ((TimeCost.variable_step e D t a (Int.natCast_nonneg k) h hn ht σ).merge
      (constant_diagonal e D σ t n a))
  convert paid using 1
  · norm_num
  · ring
  · rfl

end
end SectionConjecture.LogBound.PriceChange.TerminalBudget
