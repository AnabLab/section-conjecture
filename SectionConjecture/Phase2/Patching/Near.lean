import SectionConjecture.PartI.Horizontal
import SectionConjecture.Phase2.Patching.SupCompletion
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Functions near a point of a curve

Let `K` be algebraically closed with an absolute value, and `X/K` the function field of a curve. A
rational function `s` whose only pole is at the place `P` cuts out small disks about `P` by `|s| ≥
|T|`. In the gluing step of §3 (`prop:patching`) of *The p-adic section conjecture* (6 October 2026)
we need uniform bounds on such a disk: functions regular at `P` are bounded, and functions vanishing
at `P` are small. We test them at all valuation rings of `X` extending the one of `K`. This covers
all points of the analytic curve, also those where evaluation has a kernel.
-/

namespace SectionConjecture.Phase2

open _root_.ValuationSubring FreeCoverRigidity

variable {K C X : Type} [Field K] [NormedField C] [Algebra K C] [Field X] [Algebra K X]

variable (K C) in
/-- The valuation ring `V` of `X` extends the valuation ring of the absolute value of `K`, which is
given by an embedding of `K` in the normed field `C`. -/
def ExtendsNorm (V : ValuationSubring X) : Prop :=
  ∀ c : K, algebraMap K X c ∈ V ↔ ‖algebraMap K C c‖ ≤ 1

/-- A valuation extending the norm compares constants in the same order as that norm. -/
theorem ExtendsNorm.valuation_le_iff {V : ValuationSubring X} (hV : ExtendsNorm K C V) (c d : K) :
    V.valuation (algebraMap K X c) ≤ V.valuation (algebraMap K X d) ↔
      ‖algebraMap K C c‖ ≤ ‖algebraMap K C d‖ := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  have h1 : 0 < V.valuation (algebraMap K X d) := by
    simpa [Valuation.pos_iff] using hd
  have h2 : 0 < ‖algebraMap K C d‖ := by simpa using hd
  rw [← div_le_one₀ h1, ← map_div₀, ← map_div₀, V.valuation_le_one_iff, hV, map_div₀, norm_div,
    div_le_one h2]

/-- A valuation extending the norm strictly compares constants as that norm does. -/
theorem ExtendsNorm.valuation_lt_iff {V : ValuationSubring X} (hV : ExtendsNorm K C V) (c d : K) :
    V.valuation (algebraMap K X c) < V.valuation (algebraMap K X d) ↔
      ‖algebraMap K C c‖ < ‖algebraMap K C d‖ := by
  rw [← not_le, ← not_le, hV.valuation_le_iff]

/-- For each place of a curve over an algebraically closed field there is a function whose only pole
is this place (Riemann–Roch). -/
theorem exists_single_pole [IsAlgClosed K] [CharZero K]
    [WeilCurves.FunctionField.IsFunctionField K X] (P : WeilCurves.FunctionField.Place K X) :
    ∃ s : X, s ∉ P.1 ∧ ∀ Q : WeilCurves.FunctionField.Place K X, Q ≠ P → s ∈ Q.1 := by
  classical
  let D (n : ℕ) : WeilCurves.FunctionField.Divisor K X := Finsupp.single P (n : ℤ)
  have hdeg (n : ℕ) : (D n).deg = n * P.deg := by
    simp [D, WeilCurves.FunctionField.Divisor.deg]
  have hP : 0 < P.deg := P.deg_pos
  obtain ⟨n, hng⟩ : ∃ n : ℕ, 2 * WeilCurves.FunctionField.genus K X + 1 ≤ n :=
    ⟨(2 * WeilCurves.FunctionField.genus K X + 1).toNat, Int.self_le_toNat _⟩
  have hn : (n : ℤ) ≤ n * P.deg := by
    have : (n : ℤ) * 1 ≤ n * P.deg :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hP) (by positivity)
    omega
  have h1 := WeilCurves.FunctionField.ell_eq_of_deg_gt (A := D n) (by rw [hdeg]; omega)
  have h2 := WeilCurves.FunctionField.ell_eq_of_deg_gt (A := D (n + 1))
    (by rw [hdeg]; push_cast; rw [add_mul]; omega)
  have hlt : WeilCurves.FunctionField.Divisor.ell (D n) <
      WeilCurves.FunctionField.Divisor.ell (D (n + 1)) := by
    rw [hdeg] at h1 h2
    push_cast at h2
    rw [add_mul] at h2
    omega
  obtain ⟨s, hs, hsn⟩ : ∃ s ∈ WeilCurves.FunctionField.Divisor.L (D (n + 1)),
      s ∉ WeilCurves.FunctionField.Divisor.L (D n) := by
    by_contra! h
    have h' : WeilCurves.FunctionField.Divisor.L (D (n + 1)) ≤
      WeilCurves.FunctionField.Divisor.L (D n) := h
    exact hlt.not_ge (Submodule.finrank_mono h')
  have hs0 : s ≠ 0 := by rintro rfl; exact hsn (zero_mem _)
  rw [WeilCurves.FunctionField.Divisor.mem_L, or_iff_right hs0] at hs hsn
  have hQ (Q : WeilCurves.FunctionField.Place K X) (hQP : Q ≠ P) : 0 ≤ Q.ord s := by
    have := hs Q
    simpa [D, Finsupp.single_apply, hQP.symm] using this
  refine ⟨s, fun hsP ↦ hsn fun Q ↦ ?_, fun Q hQP ↦ Q.mem_of_ord_nonneg (hQ Q hQP)⟩
  have h3 : (0 : ℤ) ≤ D n Q := by
    simp only [D, Finsupp.single_apply]
    split_ifs <;> positivity
  have h4 : 0 ≤ Q.ord s := by
    rcases eq_or_ne Q P with rfl | hQP
    exacts [Q.ord_nonneg_of_mem hsP, hQ Q hQP]
  omega

variable (K C) in
/-- The functions that are bounded by a constant on a neighbourhood `|s| ≥ |T|` of the poles of `s`
(see *The p-adic section conjecture*, 6 October 2026, §3, `prop:patching`). -/
def boundedNear (s : X) : Subring X where
  carrier := {x | ∃ m T : K, 1 ≤ ‖algebraMap K C m‖ ∧ ∀ V : ValuationSubring X, ExtendsNorm K C V →
    V.valuation (algebraMap K X T) ≤ V.valuation s → V.valuation x ≤ V.valuation (algebraMap K X m)}
  zero_mem' := ⟨1, 0, by simp, fun V _ _ ↦ by simp⟩
  one_mem' := ⟨1, 0, by simp, fun V _ _ ↦ by simp⟩
  neg_mem' := fun ⟨m, T, hm, h⟩ ↦ ⟨m, T, hm, fun V hV hs ↦ by
    rw [Valuation.map_neg]; exact h V hV hs⟩
  add_mem' := by
    rintro x y ⟨m, T, hm, h⟩ ⟨n, U, hn, h'⟩
    obtain ⟨W, h1, h2⟩ :=
      Std.Total.directed (r := (· ≤ ·)) (fun c : K ↦ ‖algebraMap K C c‖) T U
    obtain ⟨l, h3, h4⟩ :=
      Std.Total.directed (r := (· ≤ ·)) (fun c : K ↦ ‖algebraMap K C c‖) m n
    refine ⟨l, W, hm.trans h3, fun V hV hs ↦ ?_⟩
    refine (V.valuation.map_add x y).trans (max_le ?_ ?_)
    · exact (h V hV (((hV.valuation_le_iff _ _).mpr h1).trans hs)).trans
        ((hV.valuation_le_iff _ _).mpr h3)
    · exact (h' V hV (((hV.valuation_le_iff _ _).mpr h2).trans hs)).trans
        ((hV.valuation_le_iff _ _).mpr h4)
  mul_mem' := by
    rintro x y ⟨m, T, hm, h⟩ ⟨n, U, hn, h'⟩
    obtain ⟨W, h1, h2⟩ :=
      Std.Total.directed (r := (· ≤ ·)) (fun c : K ↦ ‖algebraMap K C c‖) T U
    refine ⟨m * n, W, ?_, fun V hV hs ↦ ?_⟩
    · rw [map_mul, norm_mul]
      exact one_le_mul_of_one_le_of_one_le hm hn
    · rw [map_mul, map_mul, map_mul]
      exact mul_le_mul' (h V hV (((hV.valuation_le_iff _ _).mpr h1).trans hs))
        (h' V hV (((hV.valuation_le_iff _ _).mpr h2).trans hs))

/-- A constant function is bounded on every neighbourhood of the poles of `s`. -/
theorem algebraMap_mem_boundedNear (s : X) (c : K) : algebraMap K X c ∈ boundedNear K C s := by
  obtain ⟨m, h1, h2⟩ :=
    Std.Total.directed (r := (· ≤ ·)) (fun c : K ↦ ‖algebraMap K C c‖) c 1
  exact ⟨m, 0, by simpa using h2, fun V hV _ ↦ (hV.valuation_le_iff _ _).mpr h1⟩

/-- A root of a monic polynomial with coefficients of value at most `γ ≥ 1` has value at most
`γ`. -/
theorem valuation_le_of_monic {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation X Γ)
    {γ : Γ} (hγ : 1 ≤ γ) {d : ℕ} (a : ℕ → X) (ha : ∀ i, v (a i) ≤ γ) {x : X}
    (hx : x ^ d = ∑ i ∈ Finset.range d, a i * x ^ i) : v x ≤ γ := by
  by_contra hlt
  rw [not_le] at hlt
  have hx1 : 1 < v x := hγ.trans_lt hlt
  have hx0 : 0 < v x := zero_lt_one.trans hx1
  have h : v (x ^ d) < v (x ^ d) := by
    conv_lhs => rw [hx]
    refine v.map_sum_lt (by rw [map_pow]; exact (pow_pos hx0 d).ne') fun i hi ↦ ?_
    rw [map_mul, map_pow, map_pow]
    have hid : i + 1 ≤ d := Finset.mem_range.mp hi
    calc v (a i) * v x ^ i ≤ γ * v x ^ i := by gcongr; exact ha i
      _ < v x * v x ^ i := by
          exact mul_lt_mul_of_pos_right hlt (pow_pos hx0 i)
      _ = v x ^ (i + 1) := by rw [pow_succ, mul_comm]
      _ ≤ v x ^ d := pow_le_pow_right₀ hx1.le hid
  exact lt_irrefl _ h

open Polynomial in
/-- Functions integral over the functions bounded near the poles of `s` are themselves bounded
near those poles. -/
theorem isIntegrallyClosedIn_boundedNear (s : X) : IsIntegrallyClosedIn (boundedNear K C s) X := by
  refine isIntegrallyClosedIn_iff.mpr ⟨Subtype.val_injective, fun {x} hx ↦ ?_⟩
  obtain ⟨q, hq, hqx⟩ := hx
  suffices x ∈ boundedNear K C s from ⟨⟨x, this⟩, rfl⟩
  choose m T hm h using fun i ↦ (q.coeff i).2
  obtain ⟨M₀, hM₀⟩ :=
    (Std.Total.directed (r := (· ≤ ·)) (fun c : K ↦ ‖algebraMap K C c‖)).finite_le
      (fun i : Fin q.natDegree ↦ m i)
  obtain ⟨M, hM, hM1⟩ :=
    Std.Total.directed (r := (· ≤ ·)) (fun c : K ↦ ‖algebraMap K C c‖) M₀ 1
  obtain ⟨W, hW⟩ :=
    (Std.Total.directed (r := (· ≤ ·)) (fun c : K ↦ ‖algebraMap K C c‖)).finite_le
      (fun i : Fin q.natDegree ↦ T i)
  simp only [map_one, norm_one] at hM1
  refine ⟨M, W, hM1, fun V hV hs ↦ ?_⟩
  refine valuation_le_of_monic V.valuation (d := q.natDegree) ?_
    (fun i ↦ if i < q.natDegree then -(q.coeff i : X) else 0) (fun i ↦ ?_) ?_
  · have := (hV.valuation_le_iff 1 M).mpr (by simpa using hM1)
    simpa using this
  · split_ifs with hi
    · rw [Valuation.map_neg]
      exact (h i V hV (((hV.valuation_le_iff _ _).mpr (hW ⟨i, hi⟩)).trans hs)).trans
        ((hV.valuation_le_iff _ _).mpr ((hM₀ ⟨i, hi⟩).trans hM))
    · simp
  · rw [hq.as_sum] at hqx
    simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_finsetSum, eval₂_mul, eval₂_C] at hqx
    rw [eq_neg_of_add_eq_zero_left hqx, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [ite_eq_left (Finset.mem_range.mp hi), neg_mul]
    rfl

/-- **Functions regular at the poles of `s` are bounded near them.** The bounded functions form an
integrally closed ring. A valuation ring that contains it is trivial on the constants. If it is
not a pole of `s`, then `s` has a value `c` there; but `(s - c)⁻¹` is bounded near the poles
(see *The p-adic section conjecture*, 6 October 2026, §3, `prop:patching`). -/
theorem mem_boundedNear [IsAlgClosed K] [CharZero K]
    [WeilCurves.FunctionField.IsFunctionField K X] {s w : X}
    (hK : ∀ r : ℝ, ∃ c : K, r < ‖algebraMap K C c‖)
    (hw : ∀ P : WeilCurves.FunctionField.Place K X, s ∉ P.1 → w ∈ P.1) :
    w ∈ boundedNear K C s := by
  by_contra hwB
  have := isIntegrallyClosedIn_boundedNear (C := C) (K := K) s
  obtain ⟨V, hBV, hwV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hwB
  let P : WeilCurves.FunctionField.Place K X :=
    ⟨V, fun h ↦ hwV (h ▸ trivial), fun c ↦ hBV (algebraMap_mem_boundedNear s c)⟩
  have hsV : s ∈ P.1 := by
    by_contra hs
    exact hwV (hw P hs)
  obtain ⟨c, hc⟩ := exists_sub_mem_nonunits P hsV
  obtain ⟨T, hT⟩ := hK (max ‖algebraMap K C c‖ 1)
  obtain ⟨hTc, hT1⟩ := max_lt_iff.mp hT
  have hval (V' : ValuationSubring X) (hV' : ExtendsNorm K C V')
      (hs : V'.valuation (algebraMap K X T) ≤ V'.valuation s) :
      V'.valuation (algebraMap K X T) ≤ V'.valuation (s - algebraMap K X c) := by
    rw [Valuation.map_sub_eq_of_lt_left]
    · exact hs
    · exact ((hV'.valuation_lt_iff _ _).mpr hTc).trans_le hs
  rcases eq_or_ne (s - algebraMap K X c) 0 with h0 | h0
  · refine hwB ⟨1, T, by simp, fun V' hV' hs ↦ ?_⟩
    have h1 := hval V' hV' hs
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff, map_eq_zero] at h1
    rw [h1, map_zero, norm_zero] at hT1
    exact absurd hT1 (by norm_num)
  · have hz : (s - algebraMap K X c)⁻¹ ∈ boundedNear K C s := by
      refine ⟨1, T, by simp, fun V' hV' hs ↦ ?_⟩
      have h1 : 1 ≤ V'.valuation (s - algebraMap K X c) := by
        refine le_trans ?_ (hval V' hV' hs)
        have := (hV'.valuation_le_iff 1 T).mpr (by simpa using hT1.le)
        simpa using this
      rw [map_inv₀, map_one, map_one]
      exact inv_le_one_of_one_le₀ h1
    exact (V.mem_nonunits_iff_or.mp hc).resolve_left h0 (hBV hz)

/-- **Functions vanishing at the pole of `s` are small near it.** (see *The p-adic section
conjecture*, 6 October 2026, §3, `prop:patching`). -/
theorem exists_forall_valuation_le [IsAlgClosed K] [CharZero K]
    [WeilCurves.FunctionField.IsFunctionField K X] {s w : X}
    (hK : ∀ r : ℝ, ∃ c : K, r < ‖algebraMap K C c‖) {P : WeilCurves.FunctionField.Place K X}
    (hsP : s ∉ P.1) (hs : ∀ Q : WeilCurves.FunctionField.Place K X, Q ≠ P → s ∈ Q.1)
    (hw : w ∈ P.1.nonunits) {ε : K} (hε : ε ≠ 0) :
    ∃ T : K, ∀ V : ValuationSubring X, ExtendsNorm K C V →
      V.valuation (algebraMap K X T) ≤ V.valuation s →
        V.valuation w ≤ V.valuation (algebraMap K X ε) := by
  rcases eq_or_ne w 0 with rfl | hw0
  · exact ⟨0, fun V _ _ ↦ by simp⟩
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hsP P.1.zero_mem
  have hord : P.ord s < 0 := P.ord_neg_iff.mpr hsP
  have hordw : 0 < P.ord w := P.ord_pos_iff.mpr ⟨hw0, hw⟩
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hord.le)
  have hn0 : n ≠ 0 := by rintro rfl; omega
  obtain ⟨m, T, hm, h⟩ : w ^ n * s ∈ boundedNear K C s := by
    refine mem_boundedNear hK fun Q hQ ↦ ?_
    obtain rfl : Q = P := by_contra fun h ↦ hQ (hs Q h)
    refine Q.mem_of_ord_nonneg ?_
    rw [Q.ord_mul (pow_ne_zero _ hw0) hs0, Q.ord_pow]
    have : (n : ℤ) * 1 ≤ n * Q.ord w := mul_le_mul_of_nonneg_left hordw (by positivity)
    omega
  obtain ⟨W, h1, h2⟩ :=
    Std.Total.directed (r := (· ≤ ·)) (fun c : K ↦ ‖algebraMap K C c‖) T (m / ε ^ n)
  refine ⟨W, fun V hV hW ↦ ?_⟩
  have h3 := h V hV (((hV.valuation_le_iff _ _).mpr h1).trans hW)
  have h4 := ((hV.valuation_le_iff _ _).mpr h2).trans hW
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [map_zero, norm_zero] at hm
    exact absurd hm (by norm_num)
  have hVm : 0 < V.valuation (algebraMap K X m) := by simpa [Valuation.pos_iff] using hm0
  have hVε : 0 < V.valuation (algebraMap K X ε) := by simpa [Valuation.pos_iff] using hε
  refine le_of_pow_le_pow_left₀ hn0 zero_le ?_
  rw [map_div₀, map_div₀, map_pow, map_pow, div_le_iff₀ (pow_pos hVε n)] at h4
  rw [map_mul, map_pow] at h3
  have h5 : V.valuation w ^ n * V.valuation s ≤
      V.valuation (algebraMap K X ε) ^ n * V.valuation s := by
    rw [mul_comm (V.valuation (algebraMap K X ε) ^ n)]
    exact h3.trans h4
  exact le_of_mul_le_mul_right h5 (pos_of_ne_zero fun h0 ↦ by
    rw [h0, zero_mul] at h4
    exact absurd h4 (not_le.mpr hVm))

/-- A function with a nonzero value `c` at the pole of `s` has absolute value `|c|` near it (see
*The p-adic section conjecture*, 6 October 2026, §3, `prop:patching`). -/
theorem exists_forall_valuation_eq [IsAlgClosed K] [CharZero K]
    [WeilCurves.FunctionField.IsFunctionField K X] {s w : X}
    (hK : ∀ r : ℝ, ∃ c : K, r < ‖algebraMap K C c‖) {P : WeilCurves.FunctionField.Place K X}
    (hsP : s ∉ P.1) (hs : ∀ Q : WeilCurves.FunctionField.Place K X, Q ≠ P → s ∈ Q.1)
    {c : K} (hc : c ≠ 0) (hw : w - algebraMap K X c ∈ P.1.nonunits) :
    ∃ T : K, ∀ V : ValuationSubring X, ExtendsNorm K C V →
      V.valuation (algebraMap K X T) ≤ V.valuation s →
        V.valuation w = V.valuation (algebraMap K X c) := by
  obtain ⟨a, ha⟩ := hK 1
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero, norm_zero] at ha
    exact absurd ha (by norm_num)
  obtain ⟨T, hT⟩ := exists_forall_valuation_le (C := C) hK hsP hs hw (div_ne_zero hc ha0)
  refine ⟨T, fun V hV hTs ↦ ?_⟩
  have h1 : V.valuation (w - algebraMap K X c) < V.valuation (algebraMap K X c) := by
    refine (hT V hV hTs).trans_lt ((hV.valuation_lt_iff _ _).mpr ?_)
    rw [map_div₀, norm_div]
    exact div_lt_self (by simpa using hc) ha
  have := V.valuation.map_add_eq_of_lt_left h1
  rwa [add_sub_cancel] at this

end SectionConjecture.Phase2
