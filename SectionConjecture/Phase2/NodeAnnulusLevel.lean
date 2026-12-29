import SectionConjecture.Phase2.NodeAnnulusLaurent
import SectionConjecture.Phase2.StableNodes
import SectionConjecture.Standard.ValuationUltralimit

/-!
# Irrational levels in a chosen node annulus

For §5, `prop:arbitrary-roots`, of *The p-adic section conjecture* (6 October 2026).
Take a limit of Gauss points on the specified branch, at radii tending to an
irrational level. We work in the outer half, where the two terms of
`t + α z ^ ℓ / t` have different absolute values.
-/

namespace SectionConjecture.Phase2.NodeAnnulus

open Filter

variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {W : ValuationSubring L} {t z : L} {α η π : K} {ℓ : ℕ}

private theorem exists_outer_gauss [IsAlgClosed K] [IsAlgClosed L]
    [CharZero L] [Algebra.IsAlgebraic (IntermediateField.adjoin K {t}) L]
    (D : IsCyclicCover W t z α η ℓ) (hp : W.valuation (algebraMap K L π) < 1)
    {N : ℕ} (hN : W.valuation (algebraMap K L α) ^ N < W.valuation (algebraMap K L π))
    {a r : ℕ} (ha : 0 < a) (hr : 0 < r) (har : N * (2 * a) ≤ r) :
    ∃ V ∈ annulus W t z α η, V.valuation (algebraMap K L α) < V.valuation t ^ 2 ∧
      V.valuation t ^ r = V.valuation (algebraMap K L π) ^ a := by
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (π ^ a) hr
  have he (U : ValuationSubring L) : U.valuation (algebraMap K L ρ) ^ r =
      U.valuation (algebraMap K L π) ^ a := by
    rw [← map_pow, ← map_pow, hρ, map_pow, map_pow]
  have ho : W.valuation (algebraMap K L ρ) < 1 := by
    apply lt_of_pow_lt_pow_left₀ r zero_le
    rw [he, one_pow]
    exact pow_lt_one₀ zero_le hp ha.ne'
  have hi : W.valuation (algebraMap K L α) < W.valuation (algebraMap K L ρ) ^ 2 := by
    apply lt_of_pow_lt_pow_left₀ r zero_le
    rw [← pow_mul, Nat.mul_comm 2, pow_mul, he, ← pow_mul, Nat.mul_comm a]
    refine (pow_le_pow_of_le_one zero_le D.lt_one.le har).trans_lt ?_
    rw [pow_mul]
    exact pow_lt_pow_left₀ hN zero_le (by positivity)
  obtain ⟨V, hV, hv, -⟩ := D.exists_gauss_point_zero
    (hi.trans_le (pow_le_of_le_one zero_le ho.le (by decide))) ho
  refine ⟨V, hV, ?_, by rw [hv, he]⟩
  rw [hv, ← map_pow, ← map_pow]
  exact (hV.2.1.isEquiv.lt_iff_lt (x := α) (y := ρ ^ 2)).mpr (by simpa using hi)

private theorem limit_le_iff (Z : ℕ → ValuationSubring L) (u : Ultrafilter ℕ) (a b : L) :
    (Standard.DecompositionFieldLimit.ultralimit u Z).valuation a ≤
      (Standard.DecompositionFieldLimit.ultralimit u Z).valuation b ↔
        ∀ᶠ n in u, (Z n).valuation a ≤ (Z n).valuation b := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp [nonpos_iff_eq_zero]
  have he (V : ValuationSubring L) : V.valuation a ≤ V.valuation b ↔ a / b ∈ V := by
    rw [← V.valuation_le_one_iff, map_div₀, div_le_one₀ (V.valuation.pos_iff.mpr hb)]
  simp only [he, Standard.DecompositionFieldLimit.mem_ultralimit]

private theorem exists_outer_limit [IsAlgClosed K] [IsAlgClosed L]
    [CharZero L] [Algebra.IsAlgebraic (IntermediateField.adjoin K {t}) L]
    (D : IsCyclicCover W t z α η ℓ) (hp0 : π ≠ 0)
    (hp : W.valuation (algebraMap K L π) < 1) :
    ∃ (x : ℝ) (_ : 0 < x) (_ : Irrational x) (V : ValuationSubring L),
      SameConst K W V ∧ V.valuation (algebraMap K L α) < V.valuation t ^ 2 ∧
      V.valuation t < 1 ∧ V.valuation (z - algebraMap K L η) < 1 ∧
      DeepLevels.IsLevel (V.valuation (algebraMap K L π)) (V.valuation t) x := by
  obtain ⟨N, hN⟩ := exists_pow_lt_valuation_of_isCoatom D.isCoatom D.lt_one
    ((_root_.map_ne_zero (algebraMap K L)).mpr hp0)
  obtain ⟨x, hxi, hx, hx'⟩ := exists_irrational_btwn
    (show (0 : ℝ) < 1 / (2 * N + 1) by positivity)
  let d (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  choose a r hr ha hb using fun n ↦ DeepLevels.exists_nat_div_btwn (le_max_left 0 (x - d n))
    (max_lt hx (sub_lt_self _ (show 0 < d n by unfold d; positivity)))
  have hr' (n) : (0 : ℝ) < r n := by exact_mod_cast hr n
  have ha' (n) : 0 < a n := by
    by_contra! h
    have := (le_max_left _ _).trans_lt (ha n)
    simp [Nat.eq_zero_of_le_zero h] at this
  have har (n) : N * (2 * a n) ≤ r n := by
    have h := (div_lt_div_iff₀ (hr' n) (by positivity)).mp ((hb n).trans hx')
    have h' : (N : ℝ) * (2 * a n) ≤ r n := by nlinarith [Nat.cast_nonneg (α := ℝ) (a n)]
    exact_mod_cast h'
  choose Z hZ hi he using fun n ↦ exists_outer_gauss D hp hN (ha' n) (hr n) (har n)
  let u := Ultrafilter.of (atTop : Filter ℕ)
  let V := Standard.DecompositionFieldLimit.ultralimit u Z
  have hlt (b c : L) (h : ∀ n, (Z n).valuation b < (Z n).valuation c) :
      V.valuation b < V.valuation c := by
    rw [← not_le, limit_le_iff Z u]
    exact fun hh ↦ (hh.exists.elim fun n hn ↦ (h n).not_ge hn)
  have hp' (n) : (Z n).valuation (algebraMap K L π) ≤ 1 :=
    ((hZ n).2.1.isEquiv.lt_one_iff_lt_one.mpr hp).le
  refine ⟨x, hx, hxi, V, fun c ↦ ?_, ?_, ?_, ?_, ?_⟩
  · change (algebraMap K L c ∈ Standard.DecompositionFieldLimit.ultralimit u Z) ↔ _
    rw [Standard.DecompositionFieldLimit.mem_ultralimit]
    simp only [(hZ _).2.1 c, eventually_const]
  · rw [← map_pow]
    exact hlt _ _ fun n ↦ by rw [map_pow]; exact hi n
  · rw [← map_one V.valuation]
    exact hlt _ _ fun n ↦ by rw [map_one]; exact (hZ n).2.2.2.1
  · rw [← map_one V.valuation]
    exact hlt _ _ fun n ↦ by rw [map_one]; exact (hZ n).2.2.2.2
  intro i m hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  constructor
  · intro h
    rw [← map_pow V.valuation, ← map_pow V.valuation, limit_le_iff Z u]
    have hs : ∀ᶠ n in u, d n < x - i / (m : ℝ) :=
      (show (u : Filter ℕ) ≤ atTop from Ultrafilter.of_le _)
        (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (sub_pos.mpr h)))
    filter_upwards [hs] with n hn
    have hle : i * r n ≤ a n * m := by
      have h' := (lt_sub_comm.mp hn).trans ((le_max_right _ _).trans_lt (ha n))
      exact_mod_cast ((div_lt_div_iff₀ hm' (hr' n)).mp h').le
    rw [map_pow, map_pow]
    apply le_of_pow_le_pow_left₀ (hr n).ne' zero_le
    rw [← pow_mul, Nat.mul_comm m, pow_mul, he, ← pow_mul, ← pow_mul]
    exact pow_le_pow_of_le_one zero_le (hp' n) hle
  · intro h
    rw [← map_pow V.valuation, ← map_pow V.valuation, limit_le_iff Z u]
    refine Eventually.of_forall fun n ↦ ?_
    have hle : a n * m ≤ i * r n := by
      exact_mod_cast ((div_lt_div_iff₀ (hr' n) hm').mp ((hb n).trans h)).le
    rw [map_pow, map_pow]
    apply le_of_pow_le_pow_left₀ (hr n).ne' zero_le
    rw [← pow_mul, ← pow_mul, Nat.mul_comm m, pow_mul _ (r n), he, ← pow_mul]
    exact pow_le_pow_of_le_one zero_le (hp' n) hle

variable {k F : Type} [Field k] [Field F] [Algebra k F]

local notation "K₀" => IntermediateField.adjoin F (Kbar k F : Set (Ω F))

/-- The outer half of every branch contains a rank-one point at a positive
irrational level, as used to read the slope in §5, `prop:arbitrary-roots`. -/
theorem exists_outer_level {p : ℕ} [Fact p.Prime] [Algebra ℚ_[p] k]
    [FiniteDimensional ℚ_[p] k] [CharZero k] (hF : IsCurveFunctionField k F)
    {W : ValuationSubring (Ω F)}
    (hW : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W)
    (hp : (p : Ω F)⁻¹ ∉ W) {t : K₀} (ht : (t : Ω F) ∉ Kbar k F)
    {z : Ω F} {α η : Kbar k F} (D : IsCyclicCover W (t : Ω F) z α η ℓ) :
    ∃ (x : ℝ) (_ : 0 < x) (_ : Irrational x) (V : ValuationSubring (Ω F)),
      V ∈ annulus W (t : Ω F) z α η ∧ V.valuation (α : Ω F) < V.valuation (t : Ω F) ^ 2 ∧
      AtCollarLevel p W t x V := by
  let : IsAlgClosed (Kbar k F) := IsAlgClosure.isAlgClosed k
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  let : CharZero (Kbar k F) := charZero_of_injective_algebraMap (algebraMap k _).injective
  let : Algebra.IsAlgebraic (IntermediateField.adjoin (Kbar k F) {(t : Ω F)}) (Ω F) :=
    isAlgebraic_adjoin_of_notMem_Kbar hF ht
  have hp₀ : (p : Kbar k F) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp₁ : W.valuation (algebraMap (Kbar k F) (Ω F) p) < 1 := by
    rw [map_natCast, ← W.mem_nonunits_iff]
    exact W.mem_nonunits_iff_or.mpr (.inr hp)
  obtain ⟨x, hx, hxi, V, hc, hi, ho, hz, hlev⟩ := exists_outer_limit D hp₀ hp₁
  rw [map_natCast] at hlev
  have hl : AtCollarLevel p W t x V := ⟨hc, hlev⟩
  have hr := ((irrational_level_fibre p k F hF W hW hp D.isCoatom t ht x hx hxi ⊥
    (by infer_instance)).2.1 V hl).1
  exact ⟨x, hx, hxi, V, ⟨hr, hc, hi.trans_le (pow_le_of_le_one zero_le ho.le two_ne_zero),
    ho, hz⟩, hi, hl⟩

end SectionConjecture.Phase2.NodeAnnulus
