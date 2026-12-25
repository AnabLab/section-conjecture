import SectionConjecture.LogBound.ArcGates.Principal
import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.ValidEvaluation

/-!
# The evaluated radicals are the principal branches at infinity

The archimedean counterpart of `Principal.lean` (Proof-OrdinaryRun §6.3, `#542`). At infinity
openai/math's branch convention `Radicals.Branch` asks for the principal value
`exp(log(1 + z)/N)`, which the power identity alone does not select. It is obtained by moving the
point to zero along the segment `s ↦ s z`, `s ∈ [0, 1]`.

* `absolute_norm_eval_le_of_bill_arch`: at infinity, a series with a cost bound at offset `b`
  and no pole converges absolutely, with value of norm at most `exp b`, at every point of the
  closed polydisc of the slopes (openai/math `Bulk.op_le_arch`, `Bulk.absolute_arch`).
* `eval_homothety`, `continuousOn_eval_homothety`, `eval_homothety_zero`: for a series with
  nonnegative exponents, the value at `s z` is continuous in `s ∈ [0, 1]`, dominated by the
  absolute sum at `z`; a based series vanishes at `0 · z`.
* `eval_radical_arch`: for a based series `F` with a pole-free cost bound at an offset `b < 0`,
  the value of `(1 + F)^{1/N}` at a point of the closed polydisc is `exp(log(1 + F(z))/N)`.
  Along the segment `|F(s z)| ≤ exp b < 1`; the quotient of the value of the radical by the
  principal value is a continuous `N`th root of unity, equal to `1` at `s = 0`. The cost of the
  radical comes from openai/math `Bill.radical_fee` with `a = -b`.
* `branch_eval_radical_arch`, `eval_sheetRoot_eq_branchRoot_arch`: hence the evaluated radical,
  and the evaluated sheet radical, is `Radicals.branchRoot` for the archimedean absolute value.
-/

namespace SectionConjecture.LogBound.ArcGates

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith Real
open OAI.NumberTheory.Transcendence.PadicSchanuel
open HahnSeries (C)
open ScalarGates
open Set (Icc)

set_option autoImplicit false

section Arch

variable {J K : Type} [Fintype J] [Field K] {e : J → ℕ+} {σ : K →+* completedAt none}
  {h : J → ℝ}

/-- **Values on the closed polydisc at infinity.** A series with a cost bound at offset `b` and
no pole converges absolutely at every point of the closed polydisc of the slopes, with value of
norm at most `exp b`. -/
theorem absolute_norm_eval_le_of_bill_arch {b : ℝ} {F : Puiseux J K}
    (H : Bill e none σ h 0 b F) {z : J → completedAt none} (hz : ∀ j, ‖z j‖ ≤ rad e h j) :
    Absolute σ z F ∧ ‖eval σ z F‖ ≤ exp b := by
  have hi : Inside e 0 h z := ⟨hz, fun j hj => absurd hj (lt_irrefl 0)⟩
  refine ⟨H.quote.bulk.absolute_arch rfl H.quote.pole hi le_rfl () (), ?_⟩
  have := H.quote.bulk.op_le_arch rfl H.quote.pole hi le_rfl
  rw [depth_zero_right, add_zero, unit_op, evalM_apply] at this
  exact this

/-- A term at the point `s z`, for a series with nonnegative exponents. -/
theorem term_homothety {F : Puiseux J K} (hF : Aground F) (z : J → ℂ) (s : ℂ) (i : J → ℤ) :
    term σ (fun j => s * z j) F i = s ^ (∑ j, (i j).toNat) * term σ z F i := by
  by_cases hc : F.coeff i = 0
  · simp [term, hc]
  · have hi : 0 ≤ i := hF i ((HahnSeries.mem_support _ _).2 hc)
    rw [term, term, mon, mon, mul_left_comm, ← Finset.prod_pow_eq_pow_sum,
      ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (hi j)
    rw [hn, Int.toNat_natCast, zpow_natCast, zpow_natCast, mul_pow]

/-- The value at `s z` of a series with nonnegative exponents. -/
theorem eval_homothety {F : Puiseux J K} (hF : Aground F) (z : J → ℂ) (s : ℂ) :
    eval σ (fun j => s * z j) F = ∑' i, s ^ (∑ j, (i j).toNat) * term σ z F i := by
  rw [eval]
  exact tsum_congr (term_homothety hF z s)

/-- A based series vanishes at `0 · z`. -/
theorem eval_homothety_zero {F : Puiseux J K} (hF : Based F) (z : J → ℂ) :
    eval σ (fun j => (0 : ℂ) * z j) F = 0 := by
  rw [eval_homothety (fun i hi => (hF i hi).le) z 0]
  refine (tsum_congr fun i => ?_).trans tsum_zero
  by_cases hc : F.coeff i = 0
  · simp [term, hc]
  · have hi : 0 < i := hF i ((HahnSeries.mem_support _ _).2 hc)
    have hd : (∑ j, (i j).toNat) ≠ 0 := by
      obtain ⟨j, hj⟩ : ∃ j, i j ≠ 0 := by
        by_contra hne
        push Not at hne
        exact hi.ne' (funext hne)
      have hj0 : 0 ≤ i j := hi.le j
      intro hs
      have := Finset.sum_eq_zero_iff.1 hs j (Finset.mem_univ j)
      omega
    rw [zero_pow hd, zero_mul]

/-- The value at `s z`, `s ∈ [0, 1]`, of a series with nonnegative exponents converging
absolutely at `z` is continuous in `s`. -/
theorem continuousOn_eval_homothety {F : Puiseux J K} (hF : Aground F) {z : J → ℂ}
    (hz : Absolute σ z F) :
    ContinuousOn (fun t : ℝ => eval σ (fun j => (t : ℂ) * z j) F) (Icc 0 1) := by
  have he : (fun t : ℝ => eval σ (fun j => (t : ℂ) * z j) F) =
      fun t : ℝ => ∑' i, (t : ℂ) ^ (∑ j, (i j).toNat) * term σ z F i :=
    funext fun t => eval_homothety hF z t
  rw [he]
  refine continuousOn_tsum (u := fun i => ‖term σ z F i‖) (fun i => ?_) hz.summable
    (fun i t ht => ?_)
  · exact ((Complex.continuous_ofReal.pow _).mul continuous_const).continuousOn
  · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht.1 ht.2)

variable [CharZero K]

/-- **The evaluated radical is the principal branch at infinity.** For a based series `F` with a
pole-free cost bound at an offset `b < 0`, the value of `(1 + F)^{1/N}` at a point of the closed
polydisc of the slopes is `exp(log(1 + F(z))/N)`. -/
theorem eval_radical_arch {N : ℕ} [NeZero N] {b : ℝ} {F : Puiseux J K}
    (H : Bill e none σ h 0 b F) (hb : b < 0) (hF : Based F) {z : J → completedAt none}
    (hz : ∀ j, ‖z j‖ ≤ rad e h j) :
    eval σ z (radical N F : Puiseux J K) = Complex.exp (Complex.log (1 + eval σ z F) / N) := by
  have hN0 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have HR : Bill e none σ h 0 (infinity none / N / (-b)) (radical N F : Puiseux J K) := by
    have := H.radical_fee (N := N) hF (j := 1) (by norm_num) (neg_pos.2 hb)
      (fun _ => (neg_neg b).ge) (fun hv => (hv rfl).elim)
    simpa using this
  have hRag : Aground (radical N F : Puiseux J K) := by simpa using radical_aground N F 1
  have hFag : Aground F := fun i hi => (hF i hi).le
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j, ‖(t : ℂ) * z j‖ ≤ rad e h j := fun t ht j => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (hz j)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := Set.left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := Set.right_mem_Icc.2 zero_le_one
  set f : ℝ → ℂ := fun t => eval σ (fun j => (t : ℂ) * z j) F with hfdef
  set g : ℝ → ℂ := fun t => eval σ (fun j => (t : ℂ) * z j) (radical N F : Puiseux J K)
    with hgdef
  have hfc : ContinuousOn f (Icc 0 1) :=
    continuousOn_eval_homothety hFag (absolute_norm_eval_le_of_bill_arch H hz).1
  have hgc : ContinuousOn g (Icc 0 1) :=
    continuousOn_eval_homothety hRag (absolute_norm_eval_le_of_bill_arch HR hz).1
  have hfs : ∀ t ∈ Icc (0 : ℝ) 1, ‖f t‖ < 1 := fun t ht =>
    (absolute_norm_eval_le_of_bill_arch H (hseg t ht)).2.trans_lt (Real.exp_lt_one_iff.2 hb)
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, 1 + f t ≠ 0 := fun t ht h0' => by
    have h2 : f t = -1 := by linear_combination h0'
    have := hfs t ht
    rw [h2, norm_neg, norm_one] at this
    exact lt_irrefl 1 this
  have hpow : ∀ t ∈ Icc (0 : ℝ) 1, g t ^ N = 1 + f t := fun t ht => by
    have aR := (absolute_norm_eval_le_of_bill_arch HR (hseg t ht)).1
    have aF := (absolute_norm_eval_le_of_bill_arch H (hseg t ht)).1
    simp only [hgdef, hfdef]
    rw [← eval_pow' aR, radical_pow hF, eval_add absolute_one aF, eval_one]
  set q : ℝ → ℂ := fun t => g t / Complex.exp (Complex.log (1 + f t) / N) with hqdef
  have hqc : ContinuousOn q (Icc 0 1) :=
    hgc.div (((continuousOn_const.add hfc).clog fun t ht =>
      Complex.mem_slitPlane_of_norm_lt_one (hfs t ht)).div_const _).cexp
      fun t _ => Complex.exp_ne_zero _
  have hq1 : ∀ t ∈ Icc (0 : ℝ) 1, q t ^ N = 1 := fun t ht => by
    rw [hqdef, div_pow, hpow t ht, ← Complex.exp_nat_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (NeZero.ne N)), Complex.exp_log (hne t ht),
      div_self (hne t ht)]
  have hconst := isPreconnected_Icc.constant_of_mapsTo
    (Set.Finite.isDiscrete (Polynomial.nthRootsFinset N (1 : ℂ)).finite_toSet) hqc
    (fun t ht => Finset.mem_coe.2 ((Polynomial.mem_nthRootsFinset hN0 1).2 (hq1 t ht))) h0 h1
  have hf0 : f 0 = 0 := by
    show eval σ (fun j => ((0 : ℝ) : ℂ) * z j) F = 0
    rw [Complex.ofReal_zero]
    exact eval_homothety_zero hF z
  have hg0 : g 0 = 1 := by
    have aR := (absolute_norm_eval_le_of_bill_arch HR (hseg 0 h0)).1
    have aR1 : Absolute σ (fun j => ((0 : ℝ) : ℂ) * z j) ((radical N F : Puiseux J K) - 1) := by
      rw [sub_eq_add_neg]
      exact aR.add absolute_one.neg
    have e1 : (radical N F : Puiseux J K) = ((radical N F : Puiseux J K) - 1) + 1 :=
      (sub_add_cancel _ _).symm
    show eval σ (fun j => ((0 : ℝ) : ℂ) * z j) (radical N F : Puiseux J K) = 1
    rw [e1, eval_add aR1 absolute_one, eval_one, Complex.ofReal_zero,
      eval_homothety_zero (radical_based N hF) z, zero_add]
  have hq0 : q 0 = 1 := by
    rw [hqdef]
    simp only [hf0, hg0, add_zero, Complex.log_one, zero_div, Complex.exp_zero, div_one]
  have key : g 1 / Complex.exp (Complex.log (1 + f 1) / N) = 1 := hconst.symm.trans hq0
  rw [div_eq_one_iff_eq (Complex.exp_ne_zero _)] at key
  have hz1 : (fun j => ((1 : ℝ) : ℂ) * z j) = z :=
    funext fun j => by rw [Complex.ofReal_one, one_mul]
  simpa only [hgdef, hfdef, hz1] using key

/-- **The evaluated radical is the principal branch at infinity**, for the archimedean absolute
value `ν` on `ℂ`. -/
theorem branch_eval_radical_arch {N : ℕ} [NeZero N] {ν : AbsoluteValue ℂ ℝ}
    (hν : ∀ y, ν y = ‖y‖) {b : ℝ} {F : Puiseux J K} (H : Bill e none σ h 0 b F) (hb : b < 0)
    (hF : Based F) {z : J → completedAt none} (hz : ∀ j, ‖z j‖ ≤ rad e h j) :
    Radicals.Branch N ν (eval σ z F) (eval σ z (radical N F : Puiseux J K)) := by
  rw [eval_radical_arch H hb hF hz]
  refine Radicals.Branch.of_arch hν ?_
  rw [hν]
  exact (absolute_norm_eval_le_of_bill_arch H hz).2.trans_lt (Real.exp_lt_one_iff.2 hb)

/-- **The evaluated sheet radicals are openai/math's principal branches at infinity.** -/
theorem eval_sheetRoot_eq_branchRoot_arch {N : ℕ} [NeZero N] {ν : AbsoluteValue ℂ ℝ}
    (hν : ∀ y, ν y = ‖y‖) {A : Type} {ζ : K} (hζ : IsPrimitiveRoot ζ N)
    {f : A → Puiseux J K} {b : ℝ} (hf : ∀ a, Based (f a)) (Hf : ∀ a, Bill e none σ h 0 b (f a))
    (hb : b < 0) {z : J → completedAt none} (hz : ∀ j, ‖z j‖ ≤ rad e h j) (s : A × ZMod N) :
    eval σ z (sheetRoot N ζ f s : Puiseux J K) =
      Radicals.branchRoot N ν (eval σ z (C (-(ζ ^ (-s.2).val)) * f s.1)) := by
  have H1 : Bill e none σ h 0 0 (C (-(ζ ^ (-s.2).val)) : Puiseux J K) := by
    refine bill_C ?_
    have h1 : ‖σ ζ‖ = 1 := (isOfFinOrder_iff_pow_eq_one.2
      ⟨N, Nat.pos_of_ne_zero (NeZero.ne N), by rw [← map_pow, hζ.pow_eq_one, map_one]⟩).norm_eq_one
    rw [map_neg, norm_neg, map_pow, norm_pow, h1, one_pow, exp_zero]
  have HB := H1.mul (Hf s.1)
  simp only [zero_add] at HB
  have hB := branch_eval_radical_arch (N := N) hν HB hb ((hf s.1).mul_left (aground_C _)) hz
  exact (Radicals.branchRoot_spec (Or.inl hν) hB.small).unique hB |>.symm

end Arch

end

end SectionConjecture.LogBound.ArcGates
