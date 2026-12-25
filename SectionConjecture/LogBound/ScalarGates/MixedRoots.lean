import SectionConjecture.LogBound.ScalarGates.Perturbed
import SectionConjecture.LogBound.ScalarGates.ArcForm

/-!
# The shared ramp step with a stationary monomial coordinate

manuscript/fxgrid.tex l.78–110 and the shared ramp step of the last gate (`#542`): the
stationary coordinates of the shape carry the perturbed roots `pertRoots`, except that at the
arc the time coordinate `jt` is stationary with marked root the nonnegative monomial
`t^{1/N} = X_t^{kₜ/e_t}` (`rampRoot t kₜ`), not a series unit. Its powers enter the marked roots
of the monomials.

* `mixedRoots N i var k x f jt t kₜ`: `pertRoots N i var k x f` with the entry `jt` replaced by
  `rampRoot t kₜ`. The values `x jt` and `f jt` are not used.
* `shapeEndpoint_mixed_root`: the marked root of `m` is the marked root at the perturbed centre
  with the placeholders `x_jt = 1`, `f_jt = 0`, times the time monomial `X_t^{m_jt kₜ}`.
  `stationaryPart_mixed`: the same for the stationary parts.
* `based_mixedRoot`, `bill_mixedRoot`: the marked roots are based, with the offset
  `rootCost` for the slopes of `bill_pertRoot` with the placeholders. The time monomial has
  nonnegative exponents, so it costs neither offset nor pole (`bill_monomial`).
* `stored_mixedGate`: the gate between the endpoint variables `a ≠ b` is stored for
  `pertBudget` with the placeholder `x_jt = 1`, the budget of `stored_pertGate`. No new slope in
  `t` and no pole.
* For `shapeGate_basic_of_bill` (the evaluation side): `mixedRoots_self` (the moving root),
  `mixedRoots_of_ne` (the stationary roots do not depend on the endpoint),
  `mixedRoots_mem_freeOf` (free of an endpoint variable `a ≠ t`, if the series `f` are;
  `radical_mem_freeOf`), `aground_mixedRoots`, and `bill_stationaryPart_mixed` (the stationary
  parts cost what they cost with the placeholders, with the same slopes and no pole).

The relation `N kₜ = e_t` is not used here.
-/

namespace SectionConjecture.LogBound.ScalarGates

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith Real
open OAI.NumberTheory.Transcendence.PadicSchanuel FourierFrames Polylogarithm
open OAI.NumberTheory.Transcendence.LocalEstimates.Facet (Rate)
open Equiv (Perm)
open scoped BigOperators

variable {L K : Type} [Fintype L] [DecidableEq L] [Field K] [CharZero K]

omit [DecidableEq L] in
/-- The `N`-th root of `1 + 0` is `1`. -/
theorem radical_zero_val (N : ℕ) : (radical N (0 : Puiseux L K) : Puiseux L K) = 1 := by
  rw [radical_eq based_zero]
  ext i
  obtain ⟨n, hn, hn1⟩ := ((plunge_soon based_zero
    (PowerSeries.binomialSeries K (1 / (N : ℚ))) i).and (Filter.eventually_ge_atTop 1)).exists
  rw [← hn, Finset.sum_eq_single 0]
  · rw [pow_zero, mul_one, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.binomialSeries_constantCoeff, map_one]
  · intro b _ hb
    rw [zero_pow hb, mul_zero]
  · intro h0
    exact absurd (Finset.mem_range.mpr hn1) h0

omit [DecidableEq L] in
/-- The root of a series free of the variable `a` is free of `a`. -/
theorem radical_mem_freeOf {a : L} {f : Puiseux L K} (hf0 : f ∈ freeOf a) (N : ℕ) :
    (radical N f : Puiseux L K) ∈ freeOf a := by
  by_cases hf : Based f
  · rw [radical_eq hf]
    intro i hi
    obtain ⟨n, hn⟩ := (plunge_soon hf (PowerSeries.binomialSeries K (1 / (N : ℚ))) i).exists
    have hmem : (∑ k ∈ Finset.range n,
        HahnSeries.C (PowerSeries.coeff k (PowerSeries.binomialSeries K (1 / (N : ℚ)))) * f ^ k) ∈
          freeOf (K := K) a :=
      Subring.sum_mem _ fun k _ => Subring.mul_mem _ (C_mem_freeOf a _) (Subring.pow_mem _ hf0 k)
    refine hmem i ?_
    rw [HahnSeries.mem_support, hn]
    exact hi
  · rw [radical, dite_eq_right hf, Units.val_one]
    exact Subring.one_mem _

section Shape

variable {s : Shape} {c : s.Code}

/-- **The stationary roots with a monomial time coordinate**: the perturbed roots
`pertRoots N i var k x f`, with the entry of the time coordinate `jt` replaced by
`rampRoot t kₜ = X_t^{kₜ/e_t}`. -/
def mixedRoots (N : ℕ) (i : s.Q) (var : L) (k : ℤ) (x : s.Q → K) (f : s.Q → Puiseux L K)
    (jt : s.Q) (t : L) (kt : ℤ) : s.Q → Puiseux L K :=
  Function.update (pertRoots N i var k x f) jt ((rampRoot t kt : (Puiseux L K)ˣ) : Puiseux L K)

variable {N : ℕ} {i jt : s.Q} {var : L} {k : ℤ} {x : s.Q → K} {f : s.Q → Puiseux L K} {t : L}
  {kt : ℤ}

/-- With the placeholders `x_jt = 1`, `f_jt = 0`, the perturbed root at `jt` is `1`. -/
theorem pertRoots_placeholder (hjt : jt ≠ i) :
    pertRoots N i var k (Function.update x jt 1) (Function.update f jt 0) jt = 1 := by
  rw [pertRoots, ite_eq_right hjt, Function.update_self, Function.update_self, radical_zero_val,
    map_one, one_mul]

/-- The mixed roots are the perturbed roots with the placeholders, times `rampRoot t kₜ` at
`jt`. -/
theorem mixedRoots_eq (hjt : jt ≠ i) :
    mixedRoots N i var k x f jt t kt = fun j =>
      pertRoots N i var k (Function.update x jt 1) (Function.update f jt 0) j *
        Function.update (1 : s.Q → Puiseux L K) jt
          ((rampRoot t kt : (Puiseux L K)ˣ) : Puiseux L K) j := by
  funext j
  by_cases hj : j = jt
  · subst hj
    rw [mixedRoots, Function.update_self, Function.update_self, pertRoots_placeholder hjt,
      one_mul]
  · rw [mixedRoots, Function.update_of_ne hj, Function.update_of_ne hj, Pi.one_apply, mul_one]
    by_cases hji : j = i
    · rw [pertRoots, pertRoots, ite_eq_left hji, ite_eq_left hji]
    · rw [pertRoots, pertRoots, ite_eq_right hji, ite_eq_right hji, Function.update_of_ne hj,
        Function.update_of_ne hj]

/-- A product of powers of the mixed roots: the product with the placeholders, times the time
monomial `X_t^{m_jt kₜ}`. -/
theorem prod_mixedRoots (hjt : jt ≠ i) (m : s.Q →₀ ℕ) :
    (m.prod fun j n => mixedRoots N i var k x f jt t kt j ^ n) =
      (m.prod fun j n =>
        pertRoots N i var k (Function.update x jt 1) (Function.update f jt 0) j ^ n) *
        HahnSeries.single (Pi.single t ((m jt : ℤ) * kt)) (1 : K) := by
  rw [mixedRoots_eq hjt]
  simp_rw [mul_pow]
  rw [Finsupp.prod_mul]
  congr 1
  rw [Finsupp.prod_eq_single jt]
  · have hexp : (m jt • Pi.single t kt : L → ℤ) = Pi.single t ((m jt : ℤ) * kt) := by
      funext j
      by_cases hj : j = t
      · subst hj
        simp
      · simp [Pi.single_eq_of_ne hj]
    rw [Function.update_self, ← Units.val_pow_eq_pow_val, val_monomial_pow, hexp]
  · intro b _ hb
    rw [Function.update_of_ne hb, Pi.one_apply, one_pow]
  · intro _
    rw [pow_zero]

/-- **The marked root of a monomial at the mixed endpoint**: the marked root at the perturbed
centre with the placeholders `x_jt = 1`, `f_jt = 0`, times the time monomial `X_t^{m_jt kₜ}`. -/
theorem shapeEndpoint_mixed_root (hjt : jt ≠ i) (m : s.active c i) :
    (shapeEndpoint (c := c) (i := i) var k (mixedRoots N i var k x f jt t kt)).root m =
      (shapeEndpoint (c := c) (i := i) var k
        (pertRoots N i var k (Function.update x jt 1) (Function.update f jt 0))).root m *
        HahnSeries.single (Pi.single t ((m.val jt : ℤ) * kt)) (1 : K) :=
  prod_mixedRoots hjt m.val

/-- The stationary part of a marked root at the mixed endpoint: that with the placeholders,
times the time monomial. -/
theorem stationaryPart_mixed (hjt : jt ≠ i) (m : s.active c i) :
    stationaryPart (mixedRoots N i var k x f jt t kt) m =
      stationaryPart (pertRoots N i var k (Function.update x jt 1) (Function.update f jt 0)) m *
        HahnSeries.single (Pi.single t ((m.val jt : ℤ) * kt)) (1 : K) := by
  rw [stationaryPart, stationaryPart, prod_mixedRoots hjt, Finsupp.erase_ne hjt]

omit [Fintype L] [CharZero K] in
theorem aground_timeMonomial (hkt : 0 ≤ kt) (n : ℕ) :
    Aground (HahnSeries.single (Pi.single t ((n : ℤ) * kt)) (1 : K) : Puiseux L K) :=
  aground_single (Pi.single_nonneg.mpr (mul_nonneg (Int.natCast_nonneg n) hkt))

theorem based_mixedRoot (hk : 0 < k) (hkt : 0 ≤ kt) (hjt : jt ≠ i) (m : s.active c i) :
    Based ((shapeEndpoint (c := c) (i := i) var k (mixedRoots N i var k x f jt t kt)).root m) := by
  rw [shapeEndpoint_mixed_root hjt]
  exact (based_pertRoot hk N i _ _ m).mul (aground_timeMonomial hkt _)

omit [Fintype L] [DecidableEq L] [CharZero K] in
/-- The placeholder series are based where `f` is. -/
theorem based_placeholder (hf : ∀ j ≠ i, j ≠ jt → Based (f j)) :
    ∀ j ≠ i, Based (Function.update f jt 0 j) := by
  intro j hj
  by_cases hjt' : j = jt
  · subst hjt'
    rw [Function.update_self]
    exact based_zero
  · rw [Function.update_of_ne hjt']
    exact hf j hj hjt'

omit [DecidableEq L] [CharZero K] in
/-- The placeholder series cost what `f` costs. -/
theorem bill_placeholder {e : L → ℕ+} {v : Option Nat.Primes} {σ : K →+* completedAt v}
    {ρ : L → ℝ} {b : ℝ} (H : ∀ j ≠ i, j ≠ jt → Bill e v σ ρ 0 b (f j)) :
    ∀ j ≠ i, Bill e v σ ρ 0 b (Function.update f jt 0 j) := by
  intro j hj
  by_cases hjt' : j = jt
  · subst hjt'
    rw [Function.update_self]
    exact bill_zero
  · rw [Function.update_of_ne hjt']
    exact H j hj hjt'

/-- **The marked roots at the mixed endpoint satisfy the hypothesis of `stored_shapeGate`**,
for the slopes of `bill_pertRoot` with the placeholder `x_jt = 1`. -/
theorem bill_mixedRoot (e : L → ℕ+) (hk : 0 < k) (d : ℕ) [NeZero N] {B : s.Q → ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ m : s.active c i, ∀ j ≠ i, (m.val j : ℝ) ≤ m.val i * B j)
    (hf : ∀ j ≠ i, j ≠ jt → Based (f j)) {v : Option Nat.Primes} (σ : K →+* completedAt v)
    {ρ : L → ℝ} (hρ : 0 ≤ ρ) (H : ∀ j ≠ i, j ≠ jt → Bill e v σ ρ 0 (-10 * wild v N) (f j))
    {h : L → ℝ}
    (hh : rootSlope e var k N d v
      (envelope i B (Function.update x jt 1) σ + radEnvelope i B v N) + ρ ≤ h)
    (hjt : jt ≠ i) (hkt : 0 ≤ kt) (m : s.active c i) :
    Bill e v σ h 0 (rootCost v N d)
      ((shapeEndpoint (c := c) (i := i) var k (mixedRoots N i var k x f jt t kt)).root m) := by
  have hS := rootSlope_nonneg e var hk N d v
    (add_nonneg (envelope_nonneg i hB0 (Function.update x jt 1) σ) (radEnvelope_nonneg i hB0 v N))
  have h0 : 0 ≤ h := (add_nonneg hS hρ).trans hh
  have hP := bill_pertRoot e hk N d hB0 hB (Function.update x jt 1) (based_placeholder hf) σ hρ
    (bill_placeholder H) hh m
  have hT := bill_monomial (e := e) (v := v) (σ := σ) (m := 0)
    (i := Pi.single t ((m.val jt : ℤ) * kt))
    (by rw [add_zero]; exact Pi.single_nonneg.mpr (mul_nonneg (Int.natCast_nonneg _) hkt)) h0
  rw [shapeEndpoint_mixed_root hjt]
  simpa only [add_zero] using hP.mul hT

/-- The mixed endpoint carried along `φ`: the images of the chosen roots and of the series. -/
theorem map_shapeEndpoint_mixed {K' : Type} [Field K'] [CharZero K'] (φ : K →+* K')
    (N : ℕ) (i : s.Q) (var : L) (k : ℤ) (x : s.Q → K) (f : s.Q → Puiseux L K) (jt : s.Q) (t : L)
    (kt : ℤ) :
    (shapeEndpoint (c := c) (i := i) var k (mixedRoots N i var k x f jt t kt)).map φ =
      shapeEndpoint (c := c) (i := i) var k
        (mixedRoots N i var k (fun j => φ (x j)) (fun j => up φ (f j)) jt t kt) := by
  simp only [Endpoint.map, shapeEndpoint, Endpoint.mk.injEq, true_and, and_true]
  funext m
  rw [map_finsuppProd]
  refine Finsupp.prod_congr fun j _ => ?_
  rw [map_pow]
  congr 1
  by_cases hj : j = jt
  · subst hj
    rw [mixedRoots, mixedRoots, Function.update_self, Function.update_self]
    exact (up_single φ _ _).trans (by rw [map_one]; rfl)
  · rw [mixedRoots, mixedRoots, Function.update_of_ne hj, Function.update_of_ne hj]
    by_cases hji : j = i
    · simp only [pertRoots, hji, ite_true, up_single, map_one]
    · rw [pertRoots, pertRoots, ite_eq_right hji, ite_eq_right hji, map_mul, up_C]
      congr 1
      simpa only [zpow_one] using up_radical_zpow φ (f j) N 1

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The gate of a shape at the mixed endpoint is stored over every number field containing
the data**, for the budget `pertBudget` of `stored_pertGate` with the placeholder `x_jt = 1`: the
time coordinate `jt` adds no slope in `t` and no pole. The data and hypotheses are those of
`stored_pertGate` for the coordinates other than `jt`; at `jt` the marked root is
`X_t^{kₜ/e_t}` with `kₜ ≥ 0`, at both endpoints. -/
theorem stored_mixedGate [NumberField K] [NeZero N] (play : GL s.Wire (ZMod N) →* Perm Y)
    (φ : K →+* qbar) (e : L → ℕ+) (D : ℕ) {ζ : K} (hζ : IsPrimitiveRoot ζ N) {a b : L}
    (hab : a ≠ b) (hk : 0 < k) {B : s.Q → ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ m : s.active c i, ∀ j ≠ i, (m.val j : ℝ) ≤ m.val i * B j) (x : s.Q → K)
    (hf : ∀ j ≠ i, j ≠ jt → Based (f j))
    {ρ : (v : Option Nat.Primes) → (K →+* completedAt v) → L → ℝ} {Rρ : L → ℝ}
    (hρ : ∀ j, Rate K (fun v σ => ρ v σ j) (Rρ j))
    (H : ∀ v (σ : K →+* completedAt v), ∀ j ≠ i, j ≠ jt →
      Bill e v σ (ρ v σ) 0 (-10 * wild v N) (f j))
    (hjt : jt ≠ i) (t : L) (hkt : 0 ≤ kt) :
    FullRows.Stored φ (pertBudget (c := c) e D a b hk i hB0 (Function.update x jt 1) N hρ)
      (shapeUnit play e D (hζ.map_of_injective φ.injective)
        (shapeEndpoint (c := c) (i := i) a k
          (mixedRoots N i a k (fun j => φ (x j)) (fun j => up φ (f j)) jt t kt))
        (shapeEndpoint (c := c) (i := i) b k
          (mixedRoots N i b k (fun j => φ (x j)) (fun j => up φ (f j)) jt t kt))) := by
  have hρ0 : ∀ v σ, 0 ≤ ρ v σ := fun v σ j => (hρ j).nonneg v σ
  rw [← map_shapeEndpoint_mixed, ← map_shapeEndpoint_mixed]
  refine stored_shapeGate play φ e D hζ _
    (pertSlope_nonneg e a b hk i hB0 (Function.update x jt 1) N hρ0)
    (fun j => (rate_pertSlope e a b hk i hB0 (Function.update x jt 1) N hρ j).summable)
    (p := shapeEndpoint (c := c) (i := i) a k (mixedRoots N i a k x f jt t kt))
    (q := shapeEndpoint (c := c) (i := i) b k (mixedRoots N i b k x f jt t kt)) hab
    (based_mixedRoot hk hkt hjt) (based_mixedRoot hk hkt hjt) (fun v σ m => ?_)
    (fun v σ m => ?_) hk.le hk.le
  · have hS := rootSlope_nonneg e b hk N s.R v
      (add_nonneg (envelope_nonneg i hB0 (Function.update x jt 1) σ)
        (radEnvelope_nonneg i hB0 v N))
    refine bill_mixedRoot e hk s.R hB0 hB hf σ (hρ0 v σ) (H v σ) ?_ hjt hkt m
    exact add_le_add (le_add_of_nonneg_right hS) le_rfl
  · have hS := rootSlope_nonneg e a hk N s.R v
      (add_nonneg (envelope_nonneg i hB0 (Function.update x jt 1) σ)
        (radEnvelope_nonneg i hB0 v N))
    refine bill_mixedRoot e hk s.R hB0 hB hf σ (hρ0 v σ) (H v σ) ?_ hjt hkt m
    exact add_le_add (le_add_of_nonneg_left hS) le_rfl

/-! ### The evaluation side (`shapeGate_basic_of_bill`) -/

/-- The moving root at the mixed endpoint is `rampRoot var k`. -/
theorem mixedRoots_self (hjt : jt ≠ i) :
    mixedRoots N i var k x f jt t kt i = ((rampRoot var k : (Puiseux L K)ˣ) : Puiseux L K) := by
  rw [mixedRoots, Function.update_of_ne hjt.symm, pertRoots, ite_eq_left rfl]
  rfl

/-- The stationary roots do not depend on the endpoint. -/
theorem mixedRoots_of_ne (var' : L) (k' : ℤ) {j : s.Q} (hj : j ≠ i) :
    mixedRoots N i var' k' x f jt t kt j = mixedRoots N i var k x f jt t kt j := by
  by_cases hjt' : j = jt
  · subst hjt'
    rw [mixedRoots, mixedRoots, Function.update_self, Function.update_self]
  · rw [mixedRoots, mixedRoots, Function.update_of_ne hjt', Function.update_of_ne hjt',
      pertRoots, pertRoots, ite_eq_right hj, ite_eq_right hj]

/-- The stationary roots are free of an endpoint variable `a ≠ t` if the series `f` are. -/
theorem mixedRoots_mem_freeOf {a : L} (hta : t ≠ a) (hfa : ∀ j ≠ i, j ≠ jt → f j ∈ freeOf a) :
    ∀ j ≠ i, mixedRoots N i var k x f jt t kt j ∈ freeOf (K := K) a := by
  intro j hj
  by_cases hjt' : j = jt
  · subst hjt'
    rw [mixedRoots, Function.update_self]
    intro y hy
    have hy' : y = Pi.single t kt := HahnSeries.support_single_subset hy
    rw [hy', Pi.single_eq_of_ne hta.symm]
  · rw [mixedRoots, Function.update_of_ne hjt', pertRoots, ite_eq_right hj]
    exact Subring.mul_mem _ (C_mem_freeOf a _) (radical_mem_freeOf (hfa j hj hjt') N)

/-- The stationary roots have nonnegative exponents. -/
theorem aground_mixedRoots (hkt : 0 ≤ kt) :
    ∀ j ≠ i, Aground (mixedRoots N i var k x f jt t kt j) := by
  intro j hj
  by_cases hjt' : j = jt
  · subst hjt'
    rw [mixedRoots, Function.update_self]
    exact aground_single (Pi.single_nonneg.mpr hkt)
  · rw [mixedRoots, Function.update_of_ne hjt', pertRoots, ite_eq_right hj]
    exact (aground_C _).mul (by simpa using radical_aground N (f j) 1)

/-- **The stationary parts at the mixed endpoint cost what they cost with the placeholders**,
with the same slopes `h ≥ 0` and no pole: the time monomial is free. -/
theorem bill_stationaryPart_mixed {e : L → ℕ+} {v : Option Nat.Primes}
    {σ : K →+* completedAt v} {h : L → ℝ} (hh0 : 0 ≤ h) {β : ℝ} (hjt : jt ≠ i) (hkt : 0 ≤ kt)
    {m : s.active c i}
    (Hmon : Bill e v σ h 0 β
      (stationaryPart (pertRoots N i var k (Function.update x jt 1) (Function.update f jt 0)) m)) :
    Bill e v σ h 0 β (stationaryPart (mixedRoots N i var k x f jt t kt) m) := by
  classical
  have hT := bill_monomial (e := e) (v := v) (σ := σ) (m := 0)
    (i := Pi.single t ((m.val jt : ℤ) * kt))
    (by rw [add_zero]; exact Pi.single_nonneg.mpr (mul_nonneg (Int.natCast_nonneg _) hkt)) hh0
  rw [stationaryPart_mixed hjt]
  simpa only [add_zero] using Hmon.mul hT

end Shape

end

end SectionConjecture.LogBound.ScalarGates
