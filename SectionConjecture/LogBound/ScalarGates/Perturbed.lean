import SectionConjecture.LogBound.ScalarGates.RootSlope

/-!
# The ramp gate at perturbed centres

manuscript/fxgrid.tex l.78–110: "In evaluating a frame at the perturbed arguments write each
nonzero coordinate as its value at the expansion center times a series unit." At a perturbed
centre the stationary coordinate `j ≠ i` of a shape is the unit `x_j^N (1 + f_j)` of
`Puiseux L K`, with `f_j` of positive exponents (`Based`). Its marked `N`-th root is
`x_j (1 + f_j)^{1/N}` (`pertRoots`, `pertRoots_pow`), with the chosen roots `x_j` and the
binomial root `radical N f_j` of openai/math. The moving coordinate keeps its root
`X_var^{k/e_var}`.

The marked root of a monomial `m` is then `c_m X_var^{m_i k / e_var}` times the series unit
`∏_{j ≠ i} (1 + f_j)^{m_j / N}` (`shapeEndpoint_pert_root`). If every `f_j` has, at the place
`v`, offset `-10 wild_v(N)` for slopes `ρ` (the hypothesis of openai/math `Bill.radical`),
each root of a unit costs `1_∞ / N`. With `m_j ≤ m_i B_j` the unit costs at most
`m_i ∑_{j ≠ i} B_j 1_∞ / N` (`bill_pertUnit`). This is paid per ramp degree: it is reserved
in the root slope next to the constant envelope (`radEnvelope`, `bill_monoEndpoint_sub`), so
the marked roots keep the offset `rootCost` that `stored_shapeGate` asks for
(`bill_pertRoot`).

`stored_pertGate` is the resulting stored gate. The data are the centre series over `qbar`, the
images under `φ` of the chosen roots `x` and of the series `f` over `K`. The slopes are those of
`stored_constGate` plus `(e/k) ∑_{j ≠ i} B_j 1_∞ / N` in the two endpoint variables, plus the
slopes `ρ` of the `f_j`. Nothing is added in any other variable, so a variable such as `t` keeps
the slope that `ρ` gives it (zero at `p` if `ρ` vanishes there). The total slope is
`pertBudget_slopes_le`.
-/

namespace SectionConjecture.LogBound.ScalarGates

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith Real
open OAI.NumberTheory.Transcendence.PadicSchanuel FourierFrames Polylogarithm
open OAI.NumberTheory.Transcendence.LocalEstimates.Facet (Rate rate_infinity rate_sum)
open Equiv (Perm)
open scoped BigOperators

variable {L K A : Type} [Fintype L] [DecidableEq L] [Field K] [CharZero K]

omit [CharZero K] in
/-- `bill_monoEndpoint` with a part `E` of the slope reserved per degree: the marked root of
degree `l` then has offset `rootCost - l E`. -/
theorem bill_monoEndpoint_sub (e : L → ℕ+) {var : L} {k : ℤ} (hk : 0 < k) (coef : A → K)
    {deg : A → ℕ} (hdeg : ∀ a, 1 ≤ deg a) (N d : ℕ) {v : Option Nat.Primes}
    (σ : K →+* completedAt v) {C E : ℝ} (hC : ∀ a, ‖σ (coef a)‖ ≤ exp (deg a * C))
    {h : L → ℝ} (hh : rootSlope e var k N d v (C + E) ≤ h) (hh0 : 0 ≤ h) (a : A) :
    Bill e v σ h 0 (rootCost v N d - deg a * E) ((monoEndpoint var k coef deg).root a) := by
  have hdk : (0 : ℤ) < (deg a : ℤ) * k := mul_pos (by exact_mod_cast hdeg a) hk
  refine (bill_single (by rw [add_zero]; exact Pi.single_nonneg.2 hdk.le) ?_).mono hh hh0 le_rfl
    le_rfl
  rw [add_zero]
  have hdepth : depth e (rootSlope e var k N d v (C + E)) (Pi.single var ((deg a : ℤ) * k)) =
      (deg a : ℝ) * (|rootCost v N d| + (C + E)) := by
    rw [depth, Finset.sum_eq_single var]
    · simp only [rootSlope, Pi.single_eq_same, Int.cast_mul, Int.cast_natCast]
      have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
      have he : ((e var : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
    · intro j _ hj
      simp [rootSlope, Pi.single_eq_of_ne hj]
    · simp
  rw [hdepth]
  refine (hC a).trans (exp_le_exp.2 ?_)
  have h1 : (1 : ℝ) ≤ deg a := by exact_mod_cast hdeg a
  have h2 : |rootCost v N d| ≤ (deg a : ℝ) * |rootCost v N d| :=
    le_mul_of_one_le_left (abs_nonneg _) h1
  have h3 := neg_abs_le (rootCost v N d)
  nlinarith

/-! ### Shapes at perturbed centres -/

section Shape

variable {s : Shape} {c : s.Code}

/-- Marked roots at a perturbed centre: `X_var^{k/e_var}` for the moving coordinate `i`, and
`x_j (1 + f_j)^{1/N}` for a stationary coordinate `j`. -/
def pertRoots (N : ℕ) (i : s.Q) (var : L) (k : ℤ) (x : s.Q → K) (f : s.Q → Puiseux L K) :
    s.Q → Puiseux L K := fun j =>
  if j = i then HahnSeries.single (Pi.single var k) 1
  else HahnSeries.C (x j) * ((radical N (f j) : (Puiseux L K)ˣ) : Puiseux L K)

/-- The marked root of a stationary coordinate is an `N`-th root of the centre series
`x_j^N (1 + f_j)`. -/
theorem pertRoots_pow (N : ℕ) [NeZero N] {i j : s.Q} (hj : j ≠ i) (var : L) (k : ℤ)
    (x : s.Q → K) {f : s.Q → Puiseux L K} (hf : Based (f j)) :
    pertRoots N i var k x f j ^ N = HahnSeries.C (x j ^ N) * (1 + f j) := by
  rw [pertRoots, ite_eq_right hj, mul_pow, ← map_pow, radical_pow hf]

/-- The series unit `∏_{j ≠ i} (1 + f_j)^{m_j / N}` of the marked root of `m`. -/
def pertUnit (N : ℕ) {i : s.Q} (f : s.Q → Puiseux L K) (m : s.active c i) : Puiseux L K :=
  (m.val.erase i).prod fun j n => ((radical N (f j) : (Puiseux L K)ˣ) : Puiseux L K) ^ n

/-- The marked root of a monomial at a perturbed centre: the root at the constant centre
times the series unit. -/
theorem shapeEndpoint_pert_root (N : ℕ) (i : s.Q) (var : L) (k : ℤ) (x : s.Q → K)
    (f : s.Q → Puiseux L K) (m : s.active c i) :
    (shapeEndpoint (c := c) (i := i) var k (pertRoots N i var k x f)).root m =
      (monoEndpoint var k (constCoef x) (fun a : s.active c i => a.val i)).root m *
        pertUnit N f m := by
  have hi : i ∈ m.val.support := Finsupp.mem_support_iff.2 (active_ne_zero m)
  simp only [shapeEndpoint, monoEndpoint]
  rw [Finsupp.prod, ← Finset.mul_prod_erase _ _ hi]
  have hrest : ∏ j ∈ m.val.support.erase i, pertRoots N i var k x f j ^ m.val j =
      HahnSeries.C (constCoef x m) * pertUnit N f m := by
    rw [constCoef, pertUnit, Finsupp.prod, Finsupp.prod, Finsupp.support_erase, map_prod,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    rw [pertRoots, ite_eq_right hji, Finsupp.erase_ne hji, mul_pow, map_pow]
  have hexp : (m.val i • Pi.single var k : L → ℤ) = Pi.single var ((m.val i : ℤ) * k) := by
    funext j
    by_cases hj : j = var
    · subst hj
      simp
    · simp [Pi.single_eq_of_ne hj]
  rw [hrest, ← mul_assoc, pertRoots, ite_eq_left rfl, HahnSeries.single_pow, one_pow,
    HahnSeries.C_apply, HahnSeries.single_mul_single, add_zero, one_mul, hexp]

theorem based_pertRoot {var : L} {k : ℤ} (hk : 0 < k) (N : ℕ) (i : s.Q) (x : s.Q → K)
    (f : s.Q → Puiseux L K) (m : s.active c i) :
    Based ((shapeEndpoint (c := c) (i := i) var k (pertRoots N i var k x f)).root m) := by
  have hdeg : ∀ m : s.active c i, 1 ≤ m.val i := fun m =>
    Nat.one_le_iff_ne_zero.2 (active_ne_zero m)
  rw [shapeEndpoint_pert_root]
  refine (based_monoEndpoint hk _ hdeg m).mul (aground_prod fun j _ => Aground.pow ?_ _)
  simpa using radical_aground N (f j) 1

/-- The offsets `1_∞ / N` of the roots of the series units, per degree. -/
def radEnvelope (i : s.Q) (B : s.Q → ℝ) (v : Option Nat.Primes) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, B j / N * infinity v

omit [Fintype L] [DecidableEq L] in
theorem radEnvelope_nonneg (i : s.Q) {B : s.Q → ℝ} (hB0 : 0 ≤ B) (v : Option Nat.Primes)
    (N : ℕ) : 0 ≤ radEnvelope i B v N :=
  Finset.sum_nonneg fun j _ =>
    mul_nonneg (div_nonneg (hB0 j) (Nat.cast_nonneg _)) (infinity_nonneg v)

omit [Fintype L] [DecidableEq L] [CharZero K] in
theorem rate_radEnvelope [NumberField K] (i : s.Q) {B : s.Q → ℝ} (hB0 : 0 ≤ B) (N : ℕ) :
    Rate K (fun v _ => radEnvelope i B v N) (∑ j ∈ Finset.univ.erase i, B j / N * 1) := by
  simpa only [radEnvelope] using
    rate_sum (s := Finset.univ.erase i) fun j _ =>
      (rate_infinity K).scale (div_nonneg (hB0 j) (Nat.cast_nonneg N))

omit [DecidableEq L] in
/-- The series unit of the marked root of `m` costs at most `m_i` times `radEnvelope`. -/
theorem bill_pertUnit {e : L → ℕ+} {v : Option Nat.Primes} {σ : K →+* completedAt v}
    {h : L → ℝ} (N : ℕ) [NeZero N] {i : s.Q} {B : s.Q → ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ m : s.active c i, ∀ j ≠ i, (m.val j : ℝ) ≤ m.val i * B j)
    {f : s.Q → Puiseux L K} (hf : ∀ j ≠ i, Based (f j))
    (H : ∀ j ≠ i, Bill e v σ h 0 (-10 * wild v N) (f j)) (m : s.active c i) :
    Bill e v σ h 0 ((m.val i : ℝ) * radEnvelope i B v N) (pertUnit N f m) := by
  have hmem : ∀ j ∈ (m.val.erase i).support, j ≠ i := fun j hj => by
    rw [Finsupp.support_erase] at hj
    exact Finset.ne_of_mem_erase hj
  have H1 := bill_prod (s := (m.val.erase i).support)
    (F := fun j => ((radical N (f j) : (Puiseux L K)ˣ) : Puiseux L K) ^ (m.val.erase i) j)
    (r := fun _ => 0) (p := fun j => ((m.val.erase i) j : ℝ) * (infinity v / N))
    fun j hj => by
      simpa only [smul_zero] using
        ((H j (hmem j hj)).radical (hf j (hmem j hj))).pow ((m.val.erase i) j)
  simp only [Finset.sum_const_zero] at H1
  unfold pertUnit Finsupp.prod
  refine H1.mono_b ?_
  rw [radEnvelope, Finset.mul_sum]
  have hsub : (m.val.erase i).support ⊆ Finset.univ.erase i := by
    rw [Finsupp.support_erase]
    exact Finset.erase_subset_erase _ (Finset.subset_univ _)
  have hinf : 0 ≤ infinity v / N := div_nonneg (infinity_nonneg v) (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum fun j hj => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => ?_)
  · rw [Finsupp.erase_ne (hmem j hj)]
    have h1 := mul_le_mul_of_nonneg_right (hB m j (hmem j hj)) hinf
    have h2 : (m.val i : ℝ) * B j * (infinity v / N) = m.val i * (B j / N * infinity v) := by
      ring
    linarith
  · exact mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (div_nonneg (hB0 j) (Nat.cast_nonneg _)) (infinity_nonneg v))

/-- **The marked roots at a perturbed centre satisfy the hypothesis of `stored_shapeGate`**,
for the slope `rootSlope (envelope + radEnvelope) + ρ`. -/
theorem bill_pertRoot (e : L → ℕ+) {var : L} {k : ℤ} (hk : 0 < k) (N d : ℕ) [NeZero N] {i : s.Q}
    {B : s.Q → ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ m : s.active c i, ∀ j ≠ i, (m.val j : ℝ) ≤ m.val i * B j) (x : s.Q → K)
    {f : s.Q → Puiseux L K} (hf : ∀ j ≠ i, Based (f j)) {v : Option Nat.Primes}
    (σ : K →+* completedAt v) {ρ : L → ℝ} (hρ : 0 ≤ ρ)
    (H : ∀ j ≠ i, Bill e v σ ρ 0 (-10 * wild v N) (f j)) {h : L → ℝ}
    (hh : rootSlope e var k N d v (envelope i B x σ + radEnvelope i B v N) + ρ ≤ h)
    (m : s.active c i) :
    Bill e v σ h 0 (rootCost v N d)
      ((shapeEndpoint (c := c) (i := i) var k (pertRoots N i var k x f)).root m) := by
  have hdeg : ∀ m : s.active c i, 1 ≤ m.val i := fun m =>
    Nat.one_le_iff_ne_zero.2 (active_ne_zero m)
  have hS := rootSlope_nonneg e var hk N d v
    (add_nonneg (envelope_nonneg i hB0 x σ) (radEnvelope_nonneg i hB0 v N))
  have h0 : 0 ≤ h := (add_nonneg hS hρ).trans hh
  have hA := bill_monoEndpoint_sub e hk (constCoef (c := c) x) hdeg N d σ
    (C := envelope i B x σ) (E := radEnvelope i B v N) (norm_constCoef_le hB0 hB x σ)
    ((le_add_of_nonneg_right hρ).trans hh) h0 m
  have hU := bill_pertUnit N hB0 hB hf
    (fun j hj => (H j hj).mono ((le_add_of_nonneg_left hS).trans hh) h0 le_rfl le_rfl) m
  rw [shapeEndpoint_pert_root]
  simpa only [add_zero, sub_add_cancel] using hA.mul hU

/-- The gate over `K'` of the data carried along `φ` is the gate of the images of the chosen
roots and of the series. -/
theorem map_shapeEndpoint_pert {K' : Type} [Field K'] [CharZero K'] (φ : K →+* K') (N : ℕ)
    (i : s.Q) (var : L) (k : ℤ) (x : s.Q → K) (f : s.Q → Puiseux L K) :
    (shapeEndpoint (c := c) (i := i) var k (pertRoots N i var k x f)).map φ =
      shapeEndpoint (c := c) (i := i) var k
        (pertRoots N i var k (fun j => φ (x j)) (fun j => up φ (f j))) := by
  simp only [Endpoint.map, shapeEndpoint, Endpoint.mk.injEq, true_and, and_true]
  funext m
  rw [map_finsuppProd]
  refine Finsupp.prod_congr fun j _ => ?_
  rw [map_pow]
  congr 1
  by_cases hj : j = i
  · simp only [pertRoots, hj, ite_true, up_single, map_one]
  · rw [pertRoots, pertRoots, ite_eq_right hj, ite_eq_right hj, map_mul, up_C]
    congr 1
    simpa only [zpow_one] using up_radical_zpow φ (f j) N 1

/-! ### The budget and the stored gate -/

/-- The slopes of the gate at a perturbed centre. -/
def pertSlope (e : L → ℕ+) (a b : L) (k : ℤ) (i : s.Q) (B : s.Q → ℝ) (x : s.Q → K) (N : ℕ)
    (ρ : (v : Option Nat.Primes) → (K →+* completedAt v) → L → ℝ) (v : Option Nat.Primes)
    (σ : K →+* completedAt v) : L → ℝ :=
  rootSlope e a k N s.R v (envelope i B x σ + radEnvelope i B v N) +
    rootSlope e b k N s.R v (envelope i B x σ + radEnvelope i B v N) + ρ v σ

omit [Fintype L] [CharZero K] in
theorem pertSlope_nonneg (e : L → ℕ+) (a b : L) {k : ℤ} (hk : 0 < k) (i : s.Q)
    {B : s.Q → ℝ} (hB0 : 0 ≤ B) (x : s.Q → K) (N : ℕ)
    {ρ : (v : Option Nat.Primes) → (K →+* completedAt v) → L → ℝ} (hρ : ∀ v σ, 0 ≤ ρ v σ)
    (v : Option Nat.Primes) (σ : K →+* completedAt v) :
    0 ≤ pertSlope (s := s) e a b k i B x N ρ v σ := by
  have hC := add_nonneg (envelope_nonneg i hB0 x σ) (radEnvelope_nonneg i hB0 v N)
  exact add_nonneg (add_nonneg (rootSlope_nonneg e a hk N s.R v hC)
    (rootSlope_nonneg e b hk N s.R v hC)) (hρ v σ)

omit [Fintype L] in
theorem rate_pertSlope [NumberField K] (e : L → ℕ+) (a b : L) {k : ℤ} (hk : 0 < k)
    (i : s.Q) {B : s.Q → ℝ} (hB0 : 0 ≤ B) (x : s.Q → K) (N : ℕ) [NeZero N]
    {ρ : (v : Option Nat.Primes) → (K →+* completedAt v) → L → ℝ} {Rρ : L → ℝ}
    (hρ : ∀ j, Rate K (fun v σ => ρ v σ j) (Rρ j)) (j : L) :
    Rate K (fun v σ => pertSlope (s := s) e a b k i B x N ρ v σ j)
      ((if j = a then (e a : ℝ) / k * ((2 / N) * 1 + (4 * s.R / N) * (1 + log N) +
          (∑ j ∈ Finset.univ.erase i, B j * (2 * height (x j)) +
            ∑ j ∈ Finset.univ.erase i, B j / N * 1)) else 0) +
        (if j = b then (e b : ℝ) / k * ((2 / N) * 1 + (4 * s.R / N) * (1 + log N) +
          (∑ j ∈ Finset.univ.erase i, B j * (2 * height (x j)) +
            ∑ j ∈ Finset.univ.erase i, B j / N * 1)) else 0) + Rρ j) := by
  have hC := (rate_envelope i hB0 x).add (rate_radEnvelope (K := K) i hB0 N)
  simpa only [pertSlope, Pi.add_apply] using
    ((rate_rootSlope e a hk N s.R hC j).add (rate_rootSlope e b hk N s.R hC j)).add (hρ j)

/-- The budget of the gate at a perturbed centre. -/
def pertBudget [NumberField K] (e : L → ℕ+) (D : ℕ) (a b : L) {k : ℤ} (hk : 0 < k)
    (i : s.Q) {B : s.Q → ℝ} (hB0 : 0 ≤ B) (x : s.Q → K) (N : ℕ) [NeZero N]
    {ρ : (v : Option Nat.Primes) → (K →+* completedAt v) → L → ℝ} {Rρ : L → ℝ}
    (hρ : ∀ j, Rate K (fun v σ => ρ v σ j) (Rρ j)) : GrowthBudget K e :=
  rampBudget (N := N) K e (pertSlope (s := s) e a b k i B x N ρ)
    (pertSlope_nonneg e a b hk i hB0 x N fun v σ j => (hρ j).nonneg v σ)
    (fun j => (rate_pertSlope e a b hk i hB0 x N hρ j).summable) (s.active c i) D a b k k
    hk.le hk.le

/-- **The total slope at a perturbed centre**: that of `constBudget`, plus
`((e_a + e_b)/k) ∑_{j ≠ i} B_j / N` for the roots of the series units, plus the rates of the
slopes `ρ` of the series. -/
theorem pertBudget_slopes_le [NumberField K] (e : L → ℕ+) (D : ℕ) (a b : L) {k : ℤ}
    (hk : 0 < k) (i : s.Q) {B : s.Q → ℝ} (hB0 : 0 ≤ B) (x : s.Q → K) (N : ℕ) [NeZero N]
    {ρ : (v : Option Nat.Primes) → (K →+* completedAt v) → L → ℝ} {Rρ : L → ℝ}
    (hρ : ∀ j, Rate K (fun v σ => ρ v σ j) (Rρ j)) :
    ∑ j, ∑' v, 𝔼 σ, (pertBudget (c := c) e D a b hk i hB0 x N hρ).h v σ j ≤
      2 + ((e a : ℝ) + e b) / k * ((2 / N) * 1 + (4 * s.R / N) * (1 + log N) +
        (∑ j ∈ Finset.univ.erase i, B j * (2 * height (x j)) +
          ∑ j ∈ Finset.univ.erase i, B j / N * 1)) + ∑ j, Rρ j := by
  refine (rampBudget_slopes_le (N := N) K e _ _ _ (s.active c i) D a b k k hk.le hk.le
    (rate_pertSlope e a b hk i hB0 x N hρ)).trans (le_of_eq ?_)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

variable {N : ℕ} [NeZero N] {Y : Type} [Fintype Y] [DecidableEq Y]
  (play : GL s.Wire (ZMod N) →* Perm Y)

/-- **The gate of a shape at a perturbed centre is stored over every number field containing
the data.** Take a number field `K`, `φ : K →+* qbar` and a primitive `N`-th root of unity
`ζ ∈ K`. Take chosen roots `x` and series `f` over `K` with `Based (f j)` for `j ≠ i`, whose
`Bill`s at every place have offset `-10 wild_v(N)` for slopes `ρ` with rates `Rρ`. Take a
per-degree majorant `B ≥ 0` with `m_j ≤ m_i B_j` (`j ≠ i`). The gate over `qbar` at the
perturbed centre has the coordinate roots `φ x_j (1 + up φ f_j)^{1/N}`. Between the endpoint
variables `a ≠ b` it is stored over `K` with the budget `pertBudget`:
* pole `N k + 2 D e` in `a` and in `b`;
* slopes `(e/k)(|rootCost| + ∑_{j ≠ i} B_j (|log ‖σ x_j‖| + 1_∞ / N)) + infinity` in `a` and
  `b`, plus `ρ` in every variable;
* offsets `unitCost`. -/
theorem stored_pertGate [NumberField K] (φ : K →+* qbar) (e : L → ℕ+) (D : ℕ) {ζ : K}
    (hζ : IsPrimitiveRoot ζ N) {a b : L} (hab : a ≠ b) {k : ℤ} (hk : 0 < k) {i : s.Q}
    {B : s.Q → ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ m : s.active c i, ∀ j ≠ i, (m.val j : ℝ) ≤ m.val i * B j) (x : s.Q → K)
    {f : s.Q → Puiseux L K} (hf : ∀ j ≠ i, Based (f j))
    {ρ : (v : Option Nat.Primes) → (K →+* completedAt v) → L → ℝ} {Rρ : L → ℝ}
    (hρ : ∀ j, Rate K (fun v σ => ρ v σ j) (Rρ j))
    (H : ∀ v (σ : K →+* completedAt v), ∀ j ≠ i, Bill e v σ (ρ v σ) 0 (-10 * wild v N) (f j)) :
    FullRows.Stored φ (pertBudget (c := c) e D a b hk i hB0 x N hρ)
      (shapeUnit play e D (hζ.map_of_injective φ.injective)
        (shapeEndpoint (c := c) (i := i) a k
          (pertRoots N i a k (fun j => φ (x j)) (fun j => up φ (f j))))
        (shapeEndpoint (c := c) (i := i) b k
          (pertRoots N i b k (fun j => φ (x j)) (fun j => up φ (f j))))) := by
  have hρ0 : ∀ v σ, 0 ≤ ρ v σ := fun v σ j => (hρ j).nonneg v σ
  rw [← map_shapeEndpoint_pert, ← map_shapeEndpoint_pert]
  refine stored_shapeGate play φ e D hζ _ (pertSlope_nonneg e a b hk i hB0 x N hρ0)
    (fun j => (rate_pertSlope e a b hk i hB0 x N hρ j).summable)
    (p := shapeEndpoint (c := c) (i := i) a k (pertRoots N i a k x f))
    (q := shapeEndpoint (c := c) (i := i) b k (pertRoots N i b k x f)) hab
    (based_pertRoot hk N i x f) (based_pertRoot hk N i x f) (fun v σ m => ?_)
    (fun v σ m => ?_) hk.le hk.le
  · have hS := rootSlope_nonneg e b hk N s.R v
      (add_nonneg (envelope_nonneg i hB0 x σ) (radEnvelope_nonneg i hB0 v N))
    refine bill_pertRoot e hk N s.R hB0 hB x hf σ (hρ0 v σ) (H v σ) ?_ m
    exact add_le_add (le_add_of_nonneg_right hS) le_rfl
  · have hS := rootSlope_nonneg e a hk N s.R v
      (add_nonneg (envelope_nonneg i hB0 x σ) (radEnvelope_nonneg i hB0 v N))
    refine bill_pertRoot e hk N s.R hB0 hB x hf σ (hρ0 v σ) (H v σ) ?_ m
    exact add_le_add (le_add_of_nonneg_left hS) le_rfl

end Shape

end

end SectionConjecture.LogBound.ScalarGates
