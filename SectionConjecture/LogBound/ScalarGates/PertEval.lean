import SectionConjecture.LogBound.ScalarGates.MixedArch

/-!
# The evaluated ramp step at perturbed centres on the common side

The ordinary counterpart of `mixedGate_eq_relPort` and `mixedGate_eq_relPort_arch` (`#542`): the
gate of a shape between the endpoints `X_var^{k/e_var}` and `X_var'^{k'/e_var'}` whose stationary
coordinates all carry the perturbed roots `pertRoots`, `x_j (1 + f_j)^{1/N}`. On the common side
the time coordinate is one of them, with `x_j^N = θ` and `f_j = 0`: its root is the constant
`x_j` (`pertRoots_of_eq_zero`). (Setting `kₜ = 0` in `mixedRoots` would put `1` there instead.)

* `pertRoots_self`, `pertRoots_of_ne`, `pertRoots_mem_freeOf`, `aground_pertRoots`: the shape
  data of `shapeGate_basic_of_bill` for these endpoints.
* `rho_le_of_slope`, `pert_pricing`: the cost hypotheses of `shapeGate_basic_of_bill` at every
  place, for slopes above those of `pertBudget` (unmodified: `rampBudget` over `pertSlope`, with
  the envelope of the roots `x` themselves). The stationary parts cost `m_i C` by
  `bill_stationaryPart_pert`, both moving roots `-(|rootCost| + C + 1_∞/N)` by
  `bill_rampRoot_of_slope`, and the marked roots `-m_i |rootCost| ≤ rootCost` by
  `ramp_offset_le`, as in `mixed_pricing`.
* `pertGate_eq_relPort`: at a tame place the evaluated gate is the relative port
  `relPort A A.left A.right`.
* `pertGate_eq_relPort_arch`: the same at infinity, with the perturbed roots identified through
  their principal branches `σ(x_j) · exp(log(1 + f_j(z))/N)` (`ArcGates.eval_radical_arch`).

The marked endpoint data stay explicit hypotheses: the generator, the moving roots `z_var^k`,
`z_var'^{k'}` and the stationary roots of the left vertex of `A`.
-/

namespace SectionConjecture.LogBound.ScalarGates

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith Real
open OAI.NumberTheory.Transcendence.PadicSchanuel FourierFrames Polylogarithm
open OAI.NumberTheory.Transcendence.PolyAction (monoEval)
open ArcGates
open Equiv (Perm)
open scoped Kronecker

set_option autoImplicit false

/-! ### The shape data at perturbed endpoints -/

section Roots

variable {L K : Type} [Fintype L] [DecidableEq L] [Field K] [CharZero K] {s : Shape} {i : s.Q}
  {N : ℕ} {var : L} {k : ℤ} {x : s.Q → K} {f : s.Q → Puiseux L K}

/-- The moving root at a perturbed endpoint is `rampRoot var k`. -/
theorem pertRoots_self :
    pertRoots N i var k x f i = ((rampRoot var k : (Puiseux L K)ˣ) : Puiseux L K) := by
  rw [pertRoots, ite_eq_left rfl]
  rfl

/-- The stationary roots do not depend on the endpoint. -/
theorem pertRoots_of_ne (var' : L) (k' : ℤ) {j : s.Q} (hj : j ≠ i) :
    pertRoots N i var' k' x f j = pertRoots N i var k x f j := by
  rw [pertRoots, pertRoots, ite_eq_right hj, ite_eq_right hj]

/-- A stationary coordinate without a series (the common time coordinate) has the constant
root `x_j`. -/
theorem pertRoots_of_eq_zero {j : s.Q} (hj : j ≠ i) (hf0 : f j = 0) :
    pertRoots N i var k x f j = HahnSeries.C (x j) := by
  rw [pertRoots, ite_eq_right hj, hf0, radical_zero_val, mul_one]

/-- The stationary roots are free of a variable `a` if the series are. -/
theorem pertRoots_mem_freeOf {a : L} (hfa : ∀ j ≠ i, f j ∈ freeOf a) :
    ∀ j ≠ i, pertRoots N i var k x f j ∈ freeOf (K := K) a := by
  intro j hj
  rw [pertRoots, ite_eq_right hj]
  exact Subring.mul_mem _ (C_mem_freeOf a _) (radical_mem_freeOf (hfa j hj) N)

/-- The stationary roots have nonnegative exponents. -/
theorem aground_pertRoots : ∀ j ≠ i, Aground (pertRoots N i var k x f j) := by
  intro j hj
  rw [pertRoots, ite_eq_right hj]
  exact (aground_C _).mul (by simpa using radical_aground N (f j) 1)

end Roots

/-! ### The offsets at every place -/

section Pricing

variable {L K : Type} [Fintype L] [DecidableEq L] [Field K] [CharZero K] {s : Shape}
  {c : s.Code} {i : s.Q}

omit [Fintype L] in
/-- Slopes above those of `rampBudget` over the root slopes are above the slopes `ρ` of the
series. -/
theorem rho_le_of_slope {e : L → ℕ+} {v : Option Nat.Primes} {n : ℕ} [NeZero n] (d : ℕ)
    {var var' : L} {k k' : ℤ} (hk : (n : ℤ) * k = e var) (hk' : (n : ℤ) * k' = e var') {C : ℝ}
    (hC0 : 0 ≤ C) {ρ h : L → ℝ}
    (hh : rootSlope e var k n d v C + rootSlope e var' k' n d v C + ρ +
      infinity v • (Pi.single var 1 + Pi.single var' 1) ≤ h) : ρ ≤ h := by
  refine le_trans ?_ hh
  have hn0 : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hk0 : 0 < k := pos_of_mul_pos_right (hk.symm ▸ by positivity) hn0.le
  have hk0' : 0 < k' := pos_of_mul_pos_right (hk'.symm ▸ by positivity) hn0.le
  have hS := rootSlope_nonneg e var hk0 n d v hC0
  have hS' := rootSlope_nonneg e var' hk0' n d v hC0
  have hI : (0 : L → ℝ) ≤ infinity v • ((Pi.single var 1 : L → ℝ) + Pi.single var' 1) :=
    smul_nonneg (infinity_nonneg v)
      (add_nonneg (Pi.single_nonneg.2 zero_le_one) (Pi.single_nonneg.2 zero_le_one))
  exact (le_add_of_nonneg_left (add_nonneg hS hS')).trans (le_add_of_nonneg_right hI)

/-- **The cost hypotheses of `shapeGate_basic_of_bill` at perturbed endpoints, at every place**,
from the slopes of `pertBudget` (`rampBudget` over `pertSlope`): `rootSlope` at both endpoints
for `C = envelope + radEnvelope`, plus the slopes `ρ` of the series, plus `1_∞` in each endpoint
variable. The stationary parts cost `β m = m_i C`, both moving roots
`-(|rootCost| + C + 1_∞/N)`, and the marked roots then cost `-m_i |rootCost| ≤ rootCost`. -/
theorem pert_pricing {e : L → ℕ+} {v : Option Nat.Primes} {σ : K →+* completedAt v} {n : ℕ}
    [NeZero n] (d : ℕ) {var var' : L} {k k' : ℤ} (hk : (n : ℤ) * k = e var)
    (hk' : (n : ℤ) * k' = e var') {x : s.Q → K} {f : s.Q → Puiseux L K}
    (hf : ∀ j ≠ i, Based (f j)) {B : s.Q → ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ m : s.active c i, ∀ j ≠ i, (m.val j : ℝ) ≤ m.val i * B j) {ρ : L → ℝ} (hρ : 0 ≤ ρ)
    (H : ∀ j ≠ i, Bill e v σ ρ 0 (-10 * wild v n) (f j)) {h : L → ℝ}
    (hh : rootSlope e var k n d v (envelope i B x σ + radEnvelope i B v n) +
      rootSlope e var' k' n d v (envelope i B x σ + radEnvelope i B v n) + ρ +
      infinity v • (Pi.single var 1 + Pi.single var' 1) ≤ h) :
    (∀ a : s.active c i, Bill e v σ h 0
      ((a.val i : ℝ) * (envelope i B x σ + radEnvelope i B v n))
      (stationaryPart (pertRoots n i var k x f) a)) ∧
    Bill e v σ h 0 (-(|rootCost v n d| + (envelope i B x σ + radEnvelope i B v n) +
        infinity v / n)) ((rampRoot var k : (Puiseux L K)ˣ) : Puiseux L K) ∧
    Bill e v σ h 0 (-(|rootCost v n d| + (envelope i B x σ + radEnvelope i B v n) +
        infinity v / n)) ((rampRoot var' k' : (Puiseux L K)ˣ) : Puiseux L K) ∧
    ∀ a : s.active c i,
      (a.val i : ℝ) * (envelope i B x σ + radEnvelope i B v n) +
        (a.val i : ℕ) * (-(|rootCost v n d| + (envelope i B x σ + radEnvelope i B v n) +
          infinity v / n) + infinity v / n) ≤ rootCost v n d := by
  set C := envelope i B x σ + radEnvelope i B v n with hC
  have hC0 : 0 ≤ C := add_nonneg (envelope_nonneg i hB0 x σ) (radEnvelope_nonneg i hB0 v n)
  have hn0 : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hk0 : 0 < k := pos_of_mul_pos_right (hk.symm ▸ by positivity) hn0.le
  have hk0' : 0 < k' := pos_of_mul_pos_right (hk'.symm ▸ by positivity) hn0.le
  have hS := rootSlope_nonneg e var hk0 n d v hC0
  have hS' := rootSlope_nonneg e var' hk0' n d v hC0
  have hρh := rho_le_of_slope d hk hk' hC0 hh
  have Hh : ∀ j ≠ i, Bill e v σ h 0 (-10 * wild v n) (f j) :=
    fun j hj => (H j hj).mono hρh (hρ.trans hρh) le_rfl le_rfl
  have hp : rootSlope e var k n d v C var + infinity v ≤ h var := by
    have h1 := hh var
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_add,
      mul_one] at h1
    have h2 : (0 : ℝ) ≤ (Pi.single var' 1 : L → ℝ) var :=
      (Pi.single_nonneg.2 zero_le_one : (0 : L → ℝ) ≤ Pi.single var' 1) var
    have a1 : (0 : ℝ) ≤ rootSlope e var' k' n d v C var := hS' var
    have a2 : (0 : ℝ) ≤ ρ var := hρ var
    linarith [mul_nonneg (infinity_nonneg v) h2]
  have hq : rootSlope e var' k' n d v C var' + infinity v ≤ h var' := by
    have h1 := hh var'
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_add,
      mul_one] at h1
    have h2 : (0 : ℝ) ≤ (Pi.single var 1 : L → ℝ) var' :=
      (Pi.single_nonneg.2 zero_le_one : (0 : L → ℝ) ≤ Pi.single var 1) var'
    have a1 : (0 : ℝ) ≤ rootSlope e var k n d v C var' := hS var'
    have a2 : (0 : ℝ) ≤ ρ var' := hρ var'
    linarith [mul_nonneg (infinity_nonneg v) h2]
  exact ⟨fun a => bill_stationaryPart_pert n var k hB0 hB x hf Hh a,
    bill_rampRoot_of_slope hk hp, bill_rampRoot_of_slope hk' hq,
    fun a => ramp_offset_le d C (Nat.one_le_iff_ne_zero.2 (active_ne_zero a))⟩

end Pricing

/-! ### The evaluated gate -/

section Gate

open TorusActions TorusCovariance

variable {L K : Type} [Fintype L] [DecidableEq L] [Field K] [CharZero K] {S : Shape} {n : ℕ}
  [NeZero n] {Λ : Type} [Fintype Λ] [DecidableEq Λ] (pc : GL S.Wire (ZMod n) →* Perm Λ)
  {c : S.Code} {i : S.Q} {y y' : S.Q → ℂˣ} {ν : AbsoluteValue ℂ ℝ}

/-- **At a tame place the evaluated gate between perturbed endpoints is the relative port**
`relPort A A.left A.right`. The series `f_j` are based and free of both endpoint variables (on
the common side the time coordinate has `f_j = 0`). The slopes `h` lie above those of
`pert_pricing` (for `k = k'` and `d = S.R` the slopes `h v σ` of `pertBudget`, the budget of
`stored_pertGate`); `z` lies strictly inside their polydisc, off both endpoint variables. The
evaluations are separate hypotheses: the moving roots `z_var^k`, `z_var'^{k'}` and the perturbed
roots `σ(x_j) · (1 + f_j)^{1/N}(z)`, which identify the left vertex of `A`. -/
theorem pertGate_eq_relPort {v : Option Nat.Primes} {σ : K →+* completedAt v}
    {z : L → completedAt v} (ι : completedAt v →+* ℂ) (hw : wild v n = 0)
    (hν : ∀ x, ν (ι x) = ‖x‖) (hνa : IsNonarchimedean ν) (D : ℕ) (A : Route n i y y') {ζ : K}
    (hζn : IsPrimitiveRoot ζ n) (d : ℕ) {e : L → ℕ+} {var var' : L} {k k' : ℤ}
    (hk : (n : ℤ) * k = e var) (hk' : (n : ℤ) * k' = e var') {x : S.Q → K}
    {f : S.Q → Puiseux L K} (hf : ∀ j ≠ i, Based (f j)) (hfv : ∀ j ≠ i, f j ∈ freeOf var)
    (hfv' : ∀ j ≠ i, f j ∈ freeOf var') {B : S.Q → ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ m : S.active c i, ∀ j ≠ i, (m.val j : ℝ) ≤ m.val i * B j) {ρ : L → ℝ} (hρ : 0 ≤ ρ)
    (H : ∀ j ≠ i, Bill e v σ ρ 0 (-10 * wild v n) (f j)) {h : L → ℝ}
    (hh : rootSlope e var k n d v (envelope i B x σ + radEnvelope i B v n) +
      rootSlope e var' k' n d v (envelope i B x σ + radEnvelope i B v n) + ρ +
      infinity v • (Pi.single var 1 + Pi.single var' 1) ≤ h)
    (hz : ∀ j, ‖z j‖ < rad e h j) (hzp : z var ≠ 0) (hzq : z var' ≠ 0)
    (hζ : ι (σ ζ) = A.left.ζ) (hra : ι (z var ^ k) = A.left.r i)
    (hrb : ι (z var' ^ k') = A.right.r i)
    (hrj : ∀ j ≠ i,
      ι (σ (x j) * eval σ z ((radical n (f j) : (Puiseux L K)ˣ) : Puiseux L K)) = A.left.r j) :
    ((evalM σ z (shapeGate pc e D ζ
        (shapeEndpoint (c := c) (i := i) var k (pertRoots n i var k x f))
        (shapeEndpoint (c := c) (i := i) var' k' (pertRoots n i var' k' x f)))).map
        ι).reindex (Equiv.prodComm Λ (Fin D)) (Equiv.prodComm Λ (Fin D)) =
      (A.relPort pc ν c D A.left A.right : Matrix (Fin D × Λ) (Fin D × Λ) ℂ) := by
  obtain ⟨Hmon, Hp, Hq, hβ⟩ := pert_pricing d hk hk' hf hB0 hB hρ H hh
  have hρh := rho_le_of_slope d hk hk'
    (add_nonneg (envelope_nonneg i hB0 x σ) (radEnvelope_nonneg i hB0 v n)) hh
  have Hh : ∀ j ≠ i, Bill e v σ h 0 (-10 * wild v n) (f j) :=
    fun j hj => (H j hj).mono hρh (hρ.trans hρh) le_rfl le_rfl
  have hrad : ∀ j ≠ i, Absolute σ z ((radical n (f j) : (Puiseux L K)ˣ) : Puiseux L K) :=
    fun j hj => absoluteM_of_lt ((Hh j hj).radical (hf j hj)).quote hz () ()
  have habs : ∀ j, j ≠ i → Absolute σ z (pertRoots n i var k x f j) := fun j hj => by
    rw [pertRoots, ite_eq_right hj]
    exact (absolute_C _).mul (hrad j hj)
  have hev : ∀ j, j ≠ i → ι (eval σ z (pertRoots n i var k x f j)) = (A.left.r j : ℂ) :=
    fun j hj => by
      rw [pertRoots, ite_eq_right hj, eval_mul (absolute_C _) (hrad j hj), eval_C]
      exact hrj j hj
  refine eq_relPort_of_basic pc A ?_
  exact shapeGate_basic_of_bill (e := fun o => o.elim 1 e) (h := fun o => o.elim 0 h) (z := z) ι
    pc hw hν hνa D A hζn d hk hk' pertRoots_self pertRoots_self
    (fun j hj => pertRoots_of_ne var' k' hj) (pertRoots_mem_freeOf hfv)
    (pertRoots_mem_freeOf hfv') aground_pertRoots Hmon Hp Hq hβ hβ (by simp [hw]) hz hzp hzq
    hζ (by rw [eval_rampRoot]; exact hra) (by rw [eval_rampRoot]; exact hrb)
    (map_eval_stationaryPart ι habs hev)

/-- **At infinity the evaluated gate between perturbed endpoints is the relative port**
`relPort A A.left A.right`: `pertGate_eq_relPort` for the archimedean absolute value, with the
cost hypotheses of `pert_pricing` at `v = none`. The perturbed roots are identified through
their principal branches: the value of `(1 + f_j)^{1/N}` is `exp(log(1 + f_j(z))/N)`
(`ArcGates.eval_radical_arch`). -/
theorem pertGate_eq_relPort_arch {σ : K →+* completedAt none} {z : L → completedAt none}
    (hν : ∀ x, ν x = ‖x‖) (D : ℕ) (A : Route n i y y') {ζ : K} (hζn : IsPrimitiveRoot ζ n)
    (d : ℕ) {e : L → ℕ+} {var var' : L} {k k' : ℤ} (hk : (n : ℤ) * k = e var)
    (hk' : (n : ℤ) * k' = e var') {x : S.Q → K} {f : S.Q → Puiseux L K}
    (hf : ∀ j ≠ i, Based (f j)) (hfv : ∀ j ≠ i, f j ∈ freeOf var)
    (hfv' : ∀ j ≠ i, f j ∈ freeOf var') {B : S.Q → ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ m : S.active c i, ∀ j ≠ i, (m.val j : ℝ) ≤ m.val i * B j) {ρ : L → ℝ} (hρ : 0 ≤ ρ)
    (H : ∀ j ≠ i, Bill e none σ ρ 0 (-10 * wild none n) (f j)) {h : L → ℝ}
    (hh : rootSlope e var k n d none (envelope i B x σ + radEnvelope i B none n) +
      rootSlope e var' k' n d none (envelope i B x σ + radEnvelope i B none n) + ρ +
      infinity none • (Pi.single var 1 + Pi.single var' 1) ≤ h)
    (hz : ∀ j, ‖z j‖ < rad e h j) (hzp : z var ≠ 0) (hzq : z var' ≠ 0)
    (hζ : σ ζ = A.left.ζ) (hra : z var ^ k = A.left.r i) (hrb : z var' ^ k' = A.right.r i)
    (hrj : ∀ j ≠ i, σ (x j) * Complex.exp (Complex.log (1 + eval σ z (f j)) / n) = A.left.r j) :
    (evalM σ z (shapeGate pc e D ζ
        (shapeEndpoint (c := c) (i := i) var k (pertRoots n i var k x f))
        (shapeEndpoint (c := c) (i := i) var' k' (pertRoots n i var' k' x f)))).reindex
        (Equiv.prodComm Λ (Fin D)) (Equiv.prodComm Λ (Fin D)) =
      (A.relPort pc ν c D A.left A.right : Matrix (Fin D × Λ) (Fin D × Λ) ℂ) := by
  obtain ⟨Hmon, Hp, Hq, hβ⟩ := pert_pricing d hk hk' hf hB0 hB hρ H hh
  have hρh := rho_le_of_slope d hk hk'
    (add_nonneg (envelope_nonneg i hB0 x σ) (radEnvelope_nonneg i hB0 none n)) hh
  have Hh : ∀ j ≠ i, Bill e none σ h 0 (-10 * wild none n) (f j) :=
    fun j hj => (H j hj).mono hρh (hρ.trans hρh) le_rfl le_rfl
  have hb : -10 * wild none n < 0 := by rw [wild_none]; norm_num
  have hrad : ∀ j ≠ i, Absolute σ z ((radical n (f j) : (Puiseux L K)ˣ) : Puiseux L K) :=
    fun j hj => absoluteM_of_lt ((Hh j hj).radical (hf j hj)).quote hz () ()
  have habs : ∀ j, j ≠ i → Absolute σ z (pertRoots n i var k x f j) := fun j hj => by
    rw [pertRoots, ite_eq_right hj]
    exact (absolute_C _).mul (hrad j hj)
  have hev : ∀ j, j ≠ i → eval σ z (pertRoots n i var k x f j) = (A.left.r j : ℂ) :=
    fun j hj => by
      rw [pertRoots, ite_eq_right hj, eval_mul (absolute_C _) (hrad j hj), eval_C,
        eval_radical_arch (N := n) (Hh j hj) hb (hf j hj) fun l => (hz l).le]
      exact hrj j hj
  refine eq_relPort_of_basic pc A ?_
  exact shapeGate_basic_of_bill_arch (e := fun o => o.elim 1 e) (h := fun o => o.elim 10 h)
    (z := z) pc hν D A hζn d hk hk' pertRoots_self pertRoots_self
    (fun j hj => pertRoots_of_ne var' k' hj) (pertRoots_mem_freeOf hfv)
    (pertRoots_mem_freeOf hfv') aground_pertRoots Hmon Hp Hq hβ hβ (by simp) hz hzp hzq
    hζ (by rw [eval_rampRoot]; exact hra) (by rw [eval_rampRoot]; exact hrb)
    (map_eval_stationaryPart (RingHom.id ℂ) habs hev)

end Gate

end

end SectionConjecture.LogBound.ScalarGates
