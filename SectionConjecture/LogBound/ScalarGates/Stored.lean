import SectionConjecture.LogBound.ScalarGates.Naturality
import SectionConjecture.LogBound.FullRows.Interface
import OAI.NumberTheory.Transcendence.LocalEstimates.EmbeddingRates.Rates

/-!
# The ramp gate of a shape is stored over every number field

The gate of `Sheets.lean` and its inverse (the gate back) form a unit (`shapeUnit`). For a
number field `K`, an embedding `φ : K →+* qbar`, and endpoints over `K`, the gate over `qbar`
built from the data carried along `φ` is `FullRows.Stored φ` for the explicit budget
`rampBudget` (`stored_shapeGate`):

* poles `N k_a + 2 D e_a` in the input variable `a` (from the gate) and `N k_b + 2 D e_b` in
  the output variable `b` (from its inverse), linear in `D`;
* slopes: the root slopes `ρ` of the marked roots of the monomials, plus `1` at infinity in
  `a` and `b` only. All other variables keep the slopes of `ρ` (zero if `ρ` vanishes there);
* offsets `unitCost`: the projectors, the cyclic products and `2 D (wild_v(e_a) + wild_v(e_b))
  + O(D)` at infinity. They are summable over the places, by OAI's `Rate`s of `wild` and
  `infinity` (`rate_unitCost`).

Nothing depends on `K` beyond the data: the same gate over `qbar` is stored over every
number field containing `ζ_N` and the coefficients of the marked roots (`upU_shapeUnit`).
-/

namespace SectionConjecture.LogBound.ScalarGates

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith Real
open OAI.NumberTheory.Transcendence.PadicSchanuel FourierFrames Polylogarithm
open OAI.NumberTheory.Transcendence.LocalEstimates.Facet (Rate rate_base rate_infinity
  rate_wild)
open Equiv (Perm)
open scoped BigOperators

variable {L : Type} [Fintype L] [DecidableEq L] {N : ℕ} [NeZero N]
  {s : Shape} {c : s.Code} {i : s.Q} {Y : Type} [Fintype Y] [DecidableEq Y]
  (play : GL s.Wire (ZMod N) →* Perm Y)

/-! ### The unit -/

section Unit

variable {K : Type} [Field K] [CharZero K] (e : L → ℕ+) (D : ℕ) {ζ : K}
  (hζ : IsPrimitiveRoot ζ N)

/-- The gate of a shape and the gate back, as a unit. -/
def shapeUnit (p q : Endpoint L K (s.active c i)) :
    (Matrix (Y × Fin D) (Y × Fin D) (Puiseux L K))ˣ where
  val := shapeGate play e D ζ p q
  inv := shapeGate play e D ζ q p
  val_inv := shapeGate_inv play e D hζ q p
  inv_val := shapeGate_inv play e D hζ p q

theorem upU_shapeUnit {K' : Type} [Field K'] [CharZero K'] (φ : K →+* K')
    (p q : Endpoint L K (s.active c i)) :
    upU φ (shapeUnit play e D hζ p q) =
      shapeUnit play e D (hζ.map_of_injective φ.injective) (p.map φ) (q.map φ) :=
  Units.ext (by rw [upU_val]; exact up_rampGate φ e D ζ _ _ p q)

end Unit

/-! ### The budget -/

/-- The offset of the gate and of its inverse. -/
def unitCost (v : Option Nat.Primes) (N : ℕ) [NeZero N] (A : Type) [Fintype A] (D : ℕ)
    (ea eb : ℕ) (ka kb : ℤ) : ℝ :=
  2 * rampCost v N A + 2 * D * (wild v ea + wild v eb) +
    infinity v * (|(N * ka : ℝ)| / ea + |(N * kb : ℝ)| / eb + D * log 2 + 7 * D)

theorem rampCost_nonneg (v : Option Nat.Primes) (A : Type) [Fintype A] :
    0 ≤ rampCost v N A := by
  have hN : 0 ≤ log (N : ℝ) := log_natCast_nonneg N
  unfold rampCost frameCost transCost
  have := projCost_nonneg v N (A × ZMod N)
  have := projCost_nonneg v N Unit
  have := cycCost_nonneg (N := N) v
  have := infinity_nonneg v
  positivity

theorem unitCost_nonneg (v : Option Nat.Primes) (A : Type) [Fintype A] (D : ℕ)
    (ea eb : ℕ) (ka kb : ℤ) : 0 ≤ unitCost v N A D ea eb ka kb := by
  unfold unitCost
  have := rampCost_nonneg (N := N) v A
  have := wild_nonneg v ea
  have := wild_nonneg v eb
  have := infinity_nonneg v
  have := log_nonneg one_le_two
  positivity

theorem rampGateCost_le_unitCost (v : Option Nat.Primes) (A : Type) [Fintype A] (D : ℕ)
    (ea eb : ℕ) (ka kb : ℤ) :
    rampGateCost v N A D ea eb ka ≤ unitCost v N A D ea eb ka kb := by
  unfold rampGateCost unitCost
  have : 0 ≤ infinity v * (|(N * kb : ℝ)| / eb) :=
    mul_nonneg (infinity_nonneg v) (by positivity)
  nlinarith

theorem rampGateCost_le_unitCost' (v : Option Nat.Primes) (A : Type) [Fintype A] (D : ℕ)
    (ea eb : ℕ) (ka kb : ℤ) :
    rampGateCost v N A D eb ea kb ≤ unitCost v N A D ea eb ka kb := by
  unfold rampGateCost unitCost
  have : 0 ≤ infinity v * (|(N * ka : ℝ)| / ea) :=
    mul_nonneg (infinity_nonneg v) (by positivity)
  nlinarith

/-- `unitCost` is a combination of `wild` and `infinity` with coefficients independent of the
place. -/
theorem unitCost_le (v : Option Nat.Primes) (A : Type) [Fintype A] (D : ℕ) (ea eb : ℕ)
    (ka kb : ℤ) :
    unitCost v N A D ea eb ka kb ≤
      2 * (Fintype.card (A × ZMod N) + 1) * wild v N + 2 * D * wild v ea + 2 * D * wild v eb +
        (2 * (Fintype.card A * log (archConst N * (1 + N)) +
          Fintype.card (A × ZMod N) * log N + log N) +
          (|(N * ka : ℝ)| / ea + |(N * kb : ℝ)| / eb + D * log 2 + 7 * D)) * infinity v := by
  have hp (X : Type) [Fintype X] : projCost v N X ≤ Fintype.card X * wild v N := by
    unfold projCost
    split
    · exact mul_nonneg (Nat.cast_nonneg _) (wild_nonneg v N)
    · exact le_rfl
  have h1 := hp (A × ZMod N)
  have h2 := hp Unit
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at h2
  unfold unitCost rampCost frameCost transCost cycCost
  nlinarith [infinity_nonneg v]

/-- The offsets are summable over the places, with a total independent of the field. -/
theorem rate_unitCost (K : Type) [Field K] [NumberField K] (A : Type) [Fintype A] (D : ℕ)
    (ea eb : ℕ) (ka kb : ℤ) :
    Rate K (fun v _ => unitCost v N A D ea eb ka kb)
      (2 * (Fintype.card (A × ZMod N) + 1) * (1 + log N) + 2 * D * (1 + log ea) +
        2 * D * (1 + log eb) +
        (2 * (Fintype.card A * log (archConst N * (1 + N)) +
          Fintype.card (A × ZMod N) * log N + log N) +
          (|(N * ka : ℝ)| / ea + |(N * kb : ℝ)| / eb + D * log 2 + 7 * D)) * 1) := by
  have hC : 0 ≤ 2 * (Fintype.card A * log (archConst N * (1 + N)) +
      Fintype.card (A × ZMod N) * log N + log N) +
      (|(N * ka : ℝ)| / ea + |(N * kb : ℝ)| / eb + D * log 2 + 7 * D) := by
    have := cycCost_nonneg (N := N) none
    rw [cycCost, infinity_none, one_mul] at this
    have := log_natCast_nonneg N
    have := log_nonneg one_le_two
    positivity
  refine Rate.weaken ((((rate_wild K N).scale (by positivity)).add
    ((rate_wild K ea).scale (by positivity))).add ((rate_wild K eb).scale (by positivity))
    |>.add ((rate_infinity K).scale hC) |>.weaken ?_ ?_) (fun v _ => unitCost_nonneg v A D ..)
    (fun v _ => le_rfl)
  · intro v _
    exact unitCost_nonneg v A D ..
  · intro v _
    simpa only [mul_comm _ (infinity v)] using
      (unitCost_le (N := N) v A D ea eb ka kb).trans_eq (by ring)

/-- The budget of the gate and of its inverse, over a number field `K`, for root slopes `ρ`
(nonnegative and summable over the places in each variable). -/
def rampBudget (K : Type) [Field K] [NumberField K] (e : L → ℕ+)
    (ρ : (v : Option Nat.Primes) → (K →+* completedAt v) → L → ℝ)
    (hρ0 : ∀ v σ, 0 ≤ ρ v σ) (hρs : ∀ j, Summable fun v => 𝔼 σ, ρ v σ j)
    (A : Type) [Fintype A] (D : ℕ) (a b : L) (ka kb : ℤ) (hka : 0 ≤ ka) (hkb : 0 ≤ kb) :
    GrowthBudget K e where
  m := Pi.single a (N * ka + 2 * (D * (e a : ℤ))) + Pi.single b (N * kb + 2 * (D * (e b : ℤ)))
  b v _ := unitCost v N A D (e a) (e b) ka kb
  h v σ := ρ v σ + infinity v • (Pi.single a 1 + Pi.single b 1)
  m_nonneg := add_nonneg (Pi.single_nonneg.2 (by positivity))
    (Pi.single_nonneg.2 (by positivity))
  b_nonneg v _ := unitCost_nonneg v A D ..
  h_nonneg v σ := add_nonneg (hρ0 v σ) (smul_nonneg (infinity_nonneg v)
    (add_nonneg (Pi.single_nonneg.2 zero_le_one) (Pi.single_nonneg.2 zero_le_one)))
  b_summable := (rate_unitCost (N := N) K A D (e a) (e b) ka kb).summable
  h_summable j := by
    have hc : (0 : L → ℝ) ≤ Pi.single a 1 + Pi.single b 1 :=
      add_nonneg (Pi.single_nonneg.2 zero_le_one) (Pi.single_nonneg.2 zero_le_one)
    have hinf := (rate_infinity K).scale (hc j)
    have := (hρs j).add hinf.summable
    refine this.congr fun v => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.expect_add_distrib]
    ring_nf

/-- **The total slope of `rampBudget`.** Summed over the variables and the places, the slopes
are at most `2 + ∑_j R_j` for rates `R_j` of the root slopes; the `2` comes from the slope `1` at
infinity in the two endpoint variables. -/
theorem rampBudget_slopes_le (K : Type) [Field K] [NumberField K] (e : L → ℕ+)
    (ρ : (v : Option Nat.Primes) → (K →+* completedAt v) → L → ℝ)
    (hρ0 : ∀ v σ, 0 ≤ ρ v σ) (hρs : ∀ j, Summable fun v => 𝔼 σ, ρ v σ j)
    (A : Type) [Fintype A] (D : ℕ) (a b : L) (ka kb : ℤ) (hka : 0 ≤ ka) (hkb : 0 ≤ kb)
    {R : L → ℝ} (hR : ∀ j, Rate K (fun v σ => ρ v σ j) (R j)) :
    ∑ j, ∑' v, 𝔼 σ, (rampBudget (N := N) K e ρ hρ0 hρs A D a b ka kb hka hkb).h v σ j ≤
      2 + ∑ j, R j := by
  have hc1 : (0 : L → ℝ) ≤ Pi.single a 1 + Pi.single b 1 :=
    add_nonneg (Pi.single_nonneg.2 zero_le_one) (Pi.single_nonneg.2 zero_le_one)
  have hc : ∀ j, (0 : ℝ) ≤ (Pi.single a 1 : L → ℝ) j + (Pi.single b 1 : L → ℝ) j := fun j => by
    simpa only [Pi.add_apply, Pi.zero_apply] using hc1 j
  have H : ∀ j, ∑' v, 𝔼 σ, (rampBudget (N := N) K e ρ hρ0 hρs A D a b ka kb hka hkb).h v σ j ≤
      R j + ((Pi.single a 1 : L → ℝ) j + (Pi.single b 1 : L → ℝ) j) * 1 := by
    intro j
    refine le_of_eq_of_le (tsum_congr fun v => Finset.expect_congr rfl fun σ _ => ?_)
      ((hR j).add ((rate_infinity K).scale (hc j))).total
    simp only [rampBudget, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  refine (Finset.sum_le_sum fun j _ => H j).trans (le_of_eq ?_)
  simp only [mul_one, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, ite_true]
  ring

/-! ### Stored -/

/-- The gate from `a` to `b` at the place `v`, with the slopes `ρ + infinity` in the two
endpoint variables, a larger pole and a larger offset. -/
theorem quote_shapeGate_budget {K : Type} [Field K] [CharZero K] (e : L → ℕ+) (D : ℕ)
    {ζ : K} (hζ : IsPrimitiveRoot ζ N) (σℂ : K →+* ℂ) {v : Option Nat.Primes}
    {σ : K →+* completedAt v} {ρ : L → ℝ} (hρ : 0 ≤ ρ)
    {a b : Endpoint L K (s.active c i)} (hab : a.var ≠ b.var)
    (hfa : ∀ x, Based (a.root x)) (hfb : ∀ x, Based (b.root x))
    (Ha : ∀ x, Bill e v σ ρ 0 (rootCost v N s.R) (a.root x))
    (Hb : ∀ x, Bill e v σ ρ 0 (rootCost v N s.R) (b.root x))
    (hka : 0 ≤ a.k) (hkb : 0 ≤ b.k) {m : L → ℤ}
    (hm : Pi.single a.var (N * a.k + 2 * (D * (e a.var : ℤ))) ≤ m) {cost : ℝ}
    (hc : rampGateCost v N (s.active c i) D (e a.var) (e b.var) a.k ≤ cost) :
    Quote e v σ (ρ + infinity v • (Pi.single a.var 1 + Pi.single b.var 1)) m cost
      (shapeGate play e D ζ a b) := by
  have hinf := infinity_nonneg v
  have hc1 : (0 : L → ℝ) ≤ Pi.single a.var 1 + Pi.single b.var 1 :=
    add_nonneg (Pi.single_nonneg.2 zero_le_one) (Pi.single_nonneg.2 zero_le_one)
  have H := quote_shapeGate play e D hζ σℂ hab hfa hfb Ha Hb hka hkb hρ
    (h' := ρ + infinity v • (Pi.single a.var 1 + Pi.single b.var 1))
    (fun j => le_add_of_nonneg_right (smul_nonneg hinf hc1 j))
    (by simp [Pi.single_eq_of_ne hab])
    (by simp [Pi.single_eq_of_ne hab.symm])
  exact H.mono le_rfl (fun j => add_nonneg (hρ j) (smul_nonneg hinf hc1 j)) hm hc

variable {K : Type} [Field K] [NumberField K] (φ : K →+* qbar) (e : L → ℕ+) (D : ℕ) {ζ : K}
  (hζ : IsPrimitiveRoot ζ N)
  (ρ : (v : Option Nat.Primes) → (K →+* completedAt v) → L → ℝ)
  (hρ0 : ∀ v σ, 0 ≤ ρ v σ) (hρs : ∀ j, Summable fun v => 𝔼 σ, ρ v σ j)
  {p q : Endpoint L K (s.active c i)} (hpq : p.var ≠ q.var)
  (hfp : ∀ a, Based (p.root a)) (hfq : ∀ a, Based (q.root a))
  (Hp : ∀ v σ a, Bill e v σ (ρ v σ) 0 (rootCost v N s.R) (p.root a))
  (Hq : ∀ v σ a, Bill e v σ (ρ v σ) 0 (rootCost v N s.R) (q.root a))
  (hkp : 0 ≤ p.k) (hkq : 0 ≤ q.k)

include hζ hpq hfp hfq Hp Hq in
/-- **The gate of a shape is stored over `K`.** For endpoints over the number field `K`, the
gate over `qbar` of the data carried along `φ` is stored over `K` with the budget
`rampBudget`. -/
theorem stored_shapeGate :
    FullRows.Stored φ (rampBudget (N := N) K e ρ hρ0 hρs (s.active c i) D p.var q.var p.k q.k hkp hkq)
      (shapeUnit play e D (hζ.map_of_injective φ.injective) (p.map φ) (q.map φ)) := by
  rw [← upU_shapeUnit play e D hζ φ p q]
  refine FullRows.Stored.of_carries ⟨?_, ?_⟩
  · have Q : ∀ v σ, Quote e v σ (ρ v σ + infinity v • (Pi.single p.var 1 + Pi.single q.var 1))
        (Pi.single p.var (N * p.k + 2 * (D * (e p.var : ℤ))) +
          Pi.single q.var (N * q.k + 2 * (D * (e q.var : ℤ))))
        (unitCost v N (s.active c i) D (e p.var) (e q.var) p.k q.k)
        (shapeGate play e D ζ p q) := fun v σ =>
      quote_shapeGate_budget play e D hζ (qbar.subtype.comp φ) (hρ0 v σ)
        hpq hfp hfq (Hp v σ) (Hq v σ) hkp hkq
        (le_add_of_nonneg_right (Pi.single_nonneg.2 (by positivity)))
        (rampGateCost_le_unitCost v _ D _ _ _ _)
    exact ⟨(Q none (qbar.subtype.comp φ)).pole, fun v σ => (Q v σ).bulk⟩
  · have Q : ∀ v σ, Quote e v σ (ρ v σ + infinity v • (Pi.single p.var 1 + Pi.single q.var 1))
        (Pi.single p.var (N * p.k + 2 * (D * (e p.var : ℤ))) +
          Pi.single q.var (N * q.k + 2 * (D * (e q.var : ℤ))))
        (unitCost v N (s.active c i) D (e p.var) (e q.var) p.k q.k)
        (shapeGate play e D ζ q p) := fun v σ => by
      have H := quote_shapeGate_budget play e D hζ (qbar.subtype.comp φ) (hρ0 v σ)
        hpq.symm hfq hfp (Hq v σ) (Hp v σ) hkq hkp
        (m := Pi.single p.var (N * p.k + 2 * (D * (e p.var : ℤ))) +
          Pi.single q.var (N * q.k + 2 * (D * (e q.var : ℤ))))
        (le_add_of_nonneg_left (Pi.single_nonneg.2 (by positivity)))
        (rampGateCost_le_unitCost' v _ D _ _ p.k _)
      refine H.mono (fun j => le_of_eq ?_) (fun j => ?_) le_rfl le_rfl
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      · have hc1 : (0 : L → ℝ) ≤ Pi.single p.var 1 + Pi.single q.var 1 :=
          add_nonneg (Pi.single_nonneg.2 zero_le_one) (Pi.single_nonneg.2 zero_le_one)
        exact add_nonneg (hρ0 v σ j) (smul_nonneg (infinity_nonneg v) hc1 j)
    exact ⟨(Q none (qbar.subtype.comp φ)).pole, fun v σ => (Q v σ).bulk⟩

end

end SectionConjecture.LogBound.ScalarGates
