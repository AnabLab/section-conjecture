import SectionConjecture.LogBound.JointPlan.Centres.PhysicalSlotAllowance
import SectionConjecture.LogBound.ShutterRoots.Displacements

/-!
# Heights of the unrooted coordinates on the ordinary prefix

Trperiod 981–997 and trchoice 61–88. Use the physical cutoff for
the denominator and factorial before choosing a field or any roots.
The point hypothesis is on the unrooted divided coordinates.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ShutterRoots.Marking

open Filter Scales Coding OutputJets PriceBounds JointPlan.Centres MovingGates.Radial
open OAI.NumberTheory.Transcendence Arith Groups PadicSchanuel Encoding EncodingParameters

private theorem nat_height_le (K : Type) [Field K] [NumberField K] (n : ℕ)
    {k : ℝ} (hk : 1 ≤ k) (hn : (n : ℝ) ≤ Real.exp k) :
    Arith.height (n : K) ≤ k := by
  rw [← Int.cast_natCast, height_intCast, Int.norm_natCast]
  have hexp := Real.one_le_exp (zero_le_one.trans hk)
  exact (Real.log_le_iff_le_exp (by positivity)).mpr (max_le hexp hn)

/-- All stationary coordinates, including constant time, are
small enough for the offset of a pure step. -/
theorem coeff_height {F : Type} [Field F] [NumberField F] (V : FI)
    (B : Band) (p : Nat.Primes) (m R : ℕ) (hR : 0 < R) (β θ : F) :
    ∀ᶠ k : ℝ in atTop, ∀ (K : Type) [Field K] [NumberField K] (ι : F →+* K)
      (N : ℕ) (U : Marking N (multiplier p ⌊ramp B k⌋₊ ^ m)
        (code B true R R k) (ι β) (ι θ)) (P : V.α → K),
      (∀ i, Arith.height (P i ^ N) ≤ k) →
      ∀ i, Arith.height (U.coeff P i ^ N) ≤ k := by
  filter_upwards [eventually_code_slots B p m R hR, eventually_ge_atTop (2 : ℝ),
    eventually_ge_atTop (Arith.height β), eventually_ge_atTop (Arith.height θ)]
    with k hc hk hb ht
  intro K _ _ ι N U P hp
  have h1 : 1 ≤ k := one_le_two.trans hk
  have hd : 0 < B.δ := div_pos B.positive (by norm_num)
  have hu : 0 < B.upper := div_pos B.gamma.1 (by norm_num)
  have ha : B.admits B.upper (1 - B.δ) :=
    ⟨⟨by unfold Band.lower; linarith, le_rfl⟩, le_rfl, by linarith⟩
  have he : Real.exp (k ^ (1 - B.δ)) ≤ Real.exp k := by
    apply Real.exp_le_exp.mpr
    exact (Real.rpow_le_rpow_of_exponent_le h1 (sub_le_self 1 hd.le)).trans_eq (Real.rpow_one k)
  obtain ⟨hD, hJ⟩ := hc _ _ ha
  have two : Arith.height ((2 : K)) ≤ k := by
    simpa using nat_height_le K 2 h1 ((by norm_num : ((2 : ℕ) : ℝ) ≤ 2).trans
      (hk.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))))
  rintro ((i | i) | i)
  · exact hp i
  · change Arith.height (U.X 0 ^ N) ≤ k
    rw [U.roots.basis, height_map]
    exact hb
  · fin_cases i
    · change Arith.height (U.time ^ N) ≤ k
      rw [U.clock, height_map]
      exact ht
    · change Arith.height (U.X 1 ^ N) ≤ k
      rwa [U.roots.binary]
    · change Arith.height ((1 : K) ^ N) ≤ k
      simpa using zero_le_one.trans h1
    · change Arith.height (U.X 2 ^ N) ≤ k
      rw [eq_inv_of_mul_eq_one_right U.roots.denominator, height_inv]
      exact nat_height_le K _ h1 (hD.trans he)
    · change Arith.height (U.X 1 ^ N) ≤ k
      rwa [U.roots.binary]
    · change Arith.height (U.X 3 ^ N) ≤ k
      rw [U.roots.factorial]
      exact nat_height_le K _ h1 (hJ.trans he)

end SectionConjecture.LogBound.ShutterRoots.Marking
