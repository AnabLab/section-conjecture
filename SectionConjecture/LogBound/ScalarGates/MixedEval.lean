import SectionConjecture.LogBound.ScalarGates.MixedRoots
import SectionConjecture.LogBound.ScalarGates.ArcEval

/-!
# The evaluated shared ramp step with a stationary monomial coordinate

The interface of `shapeGate_basic_of_bill` (`ArcEval.lean`) at a tame place, for the gate of a
shape between the mixed endpoints of `MixedRoots.lean` (`#542`, the shared ramp step of the last
gate). The cost hypotheses come from the same slopes as `stored_mixedGate`, and the evaluation of
the stationary parts from the evaluations of the single stationary roots.

* Tame places: `rootCost_of_wild`, `infinity_of_wild` (both vanish).
* Shared with the ordinary perturbed case: `stationaryPart_pertRoots` (the stationary part at a
  perturbed centre is `constCoef x m · pertUnit N f m`), `bill_stationaryPart_pert` (it costs
  `m_i (envelope + radEnvelope)`), `bill_rampRoot_of_le` (the moving root `X_var^{k/e_var}` has
  offset `-C` at slopes above `rootSlope … C`), `absolute_eval_prod` and
  `map_eval_stationaryPart` (the evaluated stationary part is the monomial of the evaluated
  stationary roots).
* The time coordinate: `eval_rampRoot` (`X_t^{kₜ/e_t}` evaluates to `z_t^{kₜ}`) and
  `eval_rampRoot_pow` (its `N`-th power is `z_t^{e_t}` when `N kₜ = e_t`). This identification is
  a separate hypothesis of the gate lemma: it is not derived from the costs.
* `absolute_mixedRoots`: the stationary roots converge strictly inside the polydisc of the slopes.
* `mixedGate_eq_relPort`: at a tame place the evaluated gate between the mixed endpoints is the
  relative port `relPort A A.left A.right`, for slopes `h` above those of `stored_mixedGate`
  (`rootSlope` at both endpoints for `C = envelope + radEnvelope` with the placeholder `x_jt = 1`,
  plus the slopes `ρ` of the series). Both inequalities `hβ` of `shapeGate_basic_of_bill` hold
  with equality: `β m = m_i C` and `bp = bq = -C`.
-/

namespace SectionConjecture.LogBound.ScalarGates

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith Real
open OAI.NumberTheory.Transcendence.PadicSchanuel FourierFrames Polylogarithm
open OAI.NumberTheory.Transcendence.PolyAction (monoEval)
open ArcGates
open Equiv (Perm)
open scoped BigOperators Kronecker

/-! ### Tame places -/

/-- At a tame place the offset of the marked roots vanishes. -/
theorem rootCost_of_wild {v : Option Nat.Primes} {N : ℕ} (hw : wild v N = 0) (d : ℕ) :
    rootCost v N d = 0 := by
  rw [rootCost, ite_eq_right (ne_none_of_wild_eq_zero hw), hw]
  simp

/-- A tame place is finite. -/
theorem infinity_of_wild {v : Option Nat.Primes} {N : ℕ} (hw : wild v N = 0) :
    infinity v = 0 := by
  rw [infinity, ite_eq_right (ne_none_of_wild_eq_zero hw)]

/-! ### The stationary parts and the moving root -/

section Stationary

variable {L K : Type} [Fintype L] [DecidableEq L] [Field K] [CharZero K] {s : Shape}
  {c : s.Code} {i : s.Q}

/-- **The stationary part at a perturbed centre** is the constant coefficient times the series
unit. -/
theorem stationaryPart_pertRoots (N : ℕ) (var : L) (k : ℤ) (x : s.Q → K)
    (f : s.Q → Puiseux L K) (m : s.active c i) :
    stationaryPart (pertRoots N i var k x f) m = HahnSeries.C (constCoef x m) * pertUnit N f m := by
  have hmem : ∀ j ∈ (m.val.erase i).support, j ≠ i := fun j hj => by
    rw [Finsupp.support_erase] at hj
    exact Finset.ne_of_mem_erase hj
  rw [stationaryPart, constCoef, pertUnit, map_finsuppProd, ← Finsupp.prod_mul]
  refine Finsupp.prod_congr fun j hj => ?_
  rw [pertRoots, ite_eq_right (hmem j hj), mul_pow, map_pow]

/-- **The stationary part at a perturbed centre costs `m_i (envelope + radEnvelope)`**, at the
slopes of the series: the constant coefficient by `norm_constCoef_le`, the series unit by
`bill_pertUnit`. -/
theorem bill_stationaryPart_pert {e : L → ℕ+} {v : Option Nat.Primes}
    {σ : K →+* completedAt v} {h : L → ℝ} (N : ℕ) [NeZero N] (var : L) (k : ℤ) {B : s.Q → ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ m : s.active c i, ∀ j ≠ i, (m.val j : ℝ) ≤ m.val i * B j)
    (x : s.Q → K) {f : s.Q → Puiseux L K} (hf : ∀ j ≠ i, Based (f j))
    (H : ∀ j ≠ i, Bill e v σ h 0 (-10 * wild v N) (f j)) (m : s.active c i) :
    Bill e v σ h 0 ((m.val i : ℝ) * (envelope i B x σ + radEnvelope i B v N))
      (stationaryPart (pertRoots N i var k x f) m) := by
  rw [stationaryPart_pertRoots, mul_add]
  simpa only [add_zero] using
    (bill_C (h := h) (norm_constCoef_le hB0 hB x σ m)).mul (bill_pertUnit N hB0 hB hf H m)

omit [CharZero K] in
/-- **The moving root `X_var^{k/e_var}` has offset `-C`** at slopes above `rootSlope … C`: its
depth is at least `|rootCost| + C`. -/
theorem bill_rampRoot_of_le {e : L → ℕ+} {v : Option Nat.Primes} {σ : K →+* completedAt v}
    {h : L → ℝ} {var : L} {k : ℤ} (hk : 0 < k) {N d : ℕ} {C : ℝ}
    (hh : rootSlope e var k N d v C ≤ h) :
    Bill e v σ h 0 (-C) ((rampRoot var k : (Puiseux L K)ˣ) : Puiseux L K) := by
  have he : (0 : ℝ) < ((e var : ℕ) : ℝ) := by positivity
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hv := hh var
  rw [rootSlope, Pi.single_eq_same] at hv
  have hd : depth e h (Pi.single var k + 0) = h var / ((e var : ℕ) : ℝ) * k := by
    rw [add_zero, depth, Finset.sum_eq_single var]
    · rw [Pi.single_eq_same]
    · intro b _ hb
      rw [Pi.single_eq_of_ne hb, Int.cast_zero, mul_zero]
    · intro hv'
      exact absurd (Finset.mem_univ var) hv'
  have hle : |rootCost v N d| + C ≤ h var / ((e var : ℕ) : ℝ) * k := by
    rw [div_mul_eq_mul_div, le_div_iff₀ he]
    have h2 := mul_le_mul_of_nonneg_right hv hk'.le
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_cancel_right₀ _ hk'.ne'] at h2
    linarith
  refine bill_single (by rw [add_zero]; exact Pi.single_nonneg.mpr hk.le) ?_
  rw [hd, map_one, norm_one, ← exp_zero, exp_le_exp]
  linarith [abs_nonneg (rootCost v N d)]

end Stationary

/-! ### Evaluation of the stationary parts -/

section Eval

variable {L K : Type} [Fintype L] [Field K] {W : Type} [NormedField W] [CompleteSpace W]
  {σ : K →+* W} {z : L → W}

/-- A product of powers of convergent series converges to the product of the powers of the
values. -/
theorem absolute_eval_prod {Q : Type} {r : Q → Puiseux L K} (g : Q → ℕ) (T : Finset Q)
    (hr : ∀ j ∈ T, Absolute σ z (r j)) :
    Absolute σ z (∏ j ∈ T, r j ^ g j) ∧
      eval σ z (∏ j ∈ T, r j ^ g j) = ∏ j ∈ T, eval σ z (r j) ^ g j := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    obtain ⟨h1, h2⟩ := ih fun j hj => hr j (Finset.mem_insert_of_mem hj)
    have hra := hr a (Finset.mem_insert_self a T)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact ⟨(absolute_pow hra (g a)).mul h1,
      by rw [eval_mul (absolute_pow hra (g a)) h1, h2, eval_pow' hra]⟩

omit [CompleteSpace W] in
/-- The value of `X_t^{kₜ/e_t}` is `z_t^{kₜ}`. -/
theorem eval_rampRoot [DecidableEq L] (t : L) (kt : ℤ) :
    eval σ z ((rampRoot t kt : (Puiseux L K)ˣ) : Puiseux L K) = z t ^ kt := by
  show eval σ z (HahnSeries.single (Pi.single t kt) (1 : K)) = _
  rw [eval_single, map_one, one_mul, mon, Finset.prod_eq_single t]
  · rw [Pi.single_eq_same]
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, zpow_zero]
  · intro h
    exact absurd (Finset.mem_univ t) h

omit [Fintype L] [CompleteSpace W] in
/-- If `N kₜ = e_t`, the `N`-th power of `z_t^{kₜ}` is `z_t^{e_t}`. -/
theorem eval_rampRoot_pow {N : ℕ} {kt : ℤ} {et : ℕ+} (hN : (N : ℤ) * kt = et) (w : W) :
    (w ^ kt) ^ N = w ^ (et : ℕ) := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm kt, hN, zpow_natCast]

end Eval

section EvalShape

variable {L K : Type} [Fintype L] [DecidableEq L] [Field K] [CharZero K] {s : Shape}
  {c : s.Code} {i : s.Q} {v : Option Nat.Primes} {σ : K →+* completedAt v}
  {z : L → completedAt v}

omit [DecidableEq L] [CharZero K] in
/-- **The evaluated stationary part is the monomial of the evaluated stationary roots**, if each
stationary root converges. -/
theorem map_eval_stationaryPart (ι : completedAt v →+* ℂ) {r : s.Q → Puiseux L K}
    {w : s.Q → ℂ} (habs : ∀ j, j ≠ i → Absolute σ z (r j))
    (hev : ∀ j, j ≠ i → ι (eval σ z (r j)) = w j) (a : s.active c i) :
    ι (eval σ z (stationaryPart r a)) = monoEval a.val (Function.update w i 1) := by
  have hmem : ∀ j ∈ (a.val.erase i).support, j ≠ i := fun j hj => by
    rw [Finsupp.support_erase] at hj
    exact Finset.ne_of_mem_erase hj
  have hi : i ∈ a.val.support := Finsupp.mem_support_iff.2 (active_ne_zero a)
  rw [stationaryPart, Finsupp.prod,
    (absolute_eval_prod _ _ fun j hj => habs j (hmem j hj)).2, map_prod, monoEval,
    Finsupp.prod, ← Finset.prod_erase_mul _ _ hi, Function.update_self, one_pow, mul_one,
    Finsupp.support_erase]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hji := Finset.ne_of_mem_erase hj
  rw [Finsupp.erase_ne hji, map_pow, hev j hji, Function.update_of_ne hji]

variable {N : ℕ} {jt : s.Q} {var : L} {k : ℤ} {x : s.Q → K} {f : s.Q → Puiseux L K} {t : L}
  {kt : ℤ}

/-- The stationary roots at the mixed endpoint converge strictly inside the polydisc of the
slopes of the series: the radicals by openai/math `Bill.radical`, the time monomial since
`kₜ ≥ 0`. -/
theorem absolute_mixedRoots [NeZero N] {e : L → ℕ+} {h : L → ℝ}
    (hz : ∀ j, ‖z j‖ < rad e h j) (hf : ∀ j ≠ i, j ≠ jt → Based (f j))
    (H : ∀ j ≠ i, j ≠ jt → Bill e v σ h 0 (-10 * wild v N) (f j)) (hkt : 0 ≤ kt) :
    ∀ j, j ≠ i → Absolute σ z (mixedRoots N i var k x f jt t kt j) := by
  intro j hj
  by_cases hjt' : j = jt
  · subst hjt'
    rw [mixedRoots, Function.update_self]
    exact absolute_single 1 fun l _ => (Pi.single_nonneg.mpr hkt : (0 : L → ℤ) ≤ Pi.single t kt) l
  · rw [mixedRoots, Function.update_of_ne hjt', pertRoots, ite_eq_right hj]
    exact (absolute_C _).mul
      (absoluteM_of_lt ((H j hj hjt').radical (hf j hj hjt')).quote hz () ())

end EvalShape

/-! ### The evaluated gate -/

section Gate

open TorusActions TorusCovariance

variable {L K : Type} [Fintype L] [DecidableEq L] [Field K] [CharZero K] {v : Option Nat.Primes}
  {σ : K →+* completedAt v} {z : L → completedAt v} (ι : completedAt v →+* ℂ)
  {ν : AbsoluteValue ℂ ℝ} {S : Shape} {n : ℕ} [NeZero n] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  (pc : GL S.Wire (ZMod n) →* Perm Λ) {c : S.Code} {i : S.Q} {y y' : S.Q → ℂˣ}

/-- **At a tame place the evaluated gate between the mixed endpoints is the relative port**
`relPort A A.left A.right`. The endpoints carry the stationary roots `mixedRoots` (the time
coordinate `jt ≠ i` with root `X_t^{kₜ/e_t}`, `kₜ ≥ 0`, `t` neither endpoint variable), the
series `f_j` being based and free of both endpoint variables. The slopes `h` lie above those
of `stored_mixedGate`: `rootSlope` at both endpoints for `C = envelope + radEnvelope` with the
placeholder `x_jt = 1`, plus the slopes `ρ` of the series (for `k = k'` and `d = S.R` this is
`pertSlope … ≤ h`); `z` lies strictly inside their polydisc, off both endpoint variables. The
evaluations are separate hypotheses: the moving roots `z_var^k`, `z_var'^{k'}`, the time root
`z_t^{kₜ}` (`eval_rampRoot`; its `N`-th power is `z_t^{e_t}` by `eval_rampRoot_pow`), and the
perturbed roots `σ(x_j) · (1 + f_j)^{1/N}(z)`, which identify the left vertex of `A`. -/
theorem mixedGate_eq_relPort (hw : wild v n = 0) (hν : ∀ x, ν (ι x) = ‖x‖)
    (hνa : IsNonarchimedean ν) (D : ℕ) (A : Route n i y y') {ζ : K} (hζn : IsPrimitiveRoot ζ n)
    (d : ℕ) {e : L → ℕ+} {var var' : L} {k k' : ℤ} (hk : (n : ℤ) * k = e var)
    (hk' : (n : ℤ) * k' = e var') {jt : S.Q} (hjt : jt ≠ i) {t : L} (htv : t ≠ var)
    (htv' : t ≠ var') {kt : ℤ} (hkt : 0 ≤ kt) {x : S.Q → K} {f : S.Q → Puiseux L K}
    (hf : ∀ j ≠ i, j ≠ jt → Based (f j)) (hfv : ∀ j ≠ i, j ≠ jt → f j ∈ freeOf var)
    (hfv' : ∀ j ≠ i, j ≠ jt → f j ∈ freeOf var') {B : S.Q → ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ m : S.active c i, ∀ j ≠ i, (m.val j : ℝ) ≤ m.val i * B j) {ρ : L → ℝ} (hρ : 0 ≤ ρ)
    (H : ∀ j ≠ i, j ≠ jt → Bill e v σ ρ 0 (-10 * wild v n) (f j)) {h : L → ℝ}
    (hh : rootSlope e var k n d v
        (envelope i B (Function.update x jt 1) σ + radEnvelope i B v n) +
      rootSlope e var' k' n d v
        (envelope i B (Function.update x jt 1) σ + radEnvelope i B v n) + ρ ≤ h)
    (hz : ∀ j, ‖z j‖ < rad e h j) (hzp : z var ≠ 0) (hzq : z var' ≠ 0)
    (hζ : ι (σ ζ) = A.left.ζ) (hra : ι (z var ^ k) = A.left.r i)
    (hrb : ι (z var' ^ k') = A.right.r i) (hrt : ι (z t ^ kt) = A.left.r jt)
    (hrj : ∀ j ≠ i, j ≠ jt →
      ι (σ (x j) * eval σ z ((radical n (f j) : (Puiseux L K)ˣ) : Puiseux L K)) = A.left.r j) :
    ((evalM σ z (shapeGate pc e D ζ
        (shapeEndpoint (c := c) (i := i) var k (mixedRoots n i var k x f jt t kt))
        (shapeEndpoint (c := c) (i := i) var' k' (mixedRoots n i var' k' x f jt t kt)))).map
        ι).reindex (Equiv.prodComm Λ (Fin D)) (Equiv.prodComm Λ (Fin D)) =
      (A.relPort pc ν c D A.left A.right : Matrix (Fin D × Λ) (Fin D × Λ) ℂ) := by
  set C := envelope i B (Function.update x jt 1) σ + radEnvelope i B v n with hC
  have hC0 : 0 ≤ C :=
    add_nonneg (envelope_nonneg i hB0 (Function.update x jt 1) σ) (radEnvelope_nonneg i hB0 v n)
  have hn0 : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hk0 : 0 < k := pos_of_mul_pos_right (hk.symm ▸ by positivity) hn0.le
  have hk0' : 0 < k' := pos_of_mul_pos_right (hk'.symm ▸ by positivity) hn0.le
  have hS := rootSlope_nonneg e var hk0 n d v hC0
  have hS' := rootSlope_nonneg e var' hk0' n d v hC0
  have hhp : rootSlope e var k n d v C ≤ h :=
    ((le_add_of_nonneg_right hS').trans (le_add_of_nonneg_right hρ)).trans hh
  have hhq : rootSlope e var' k' n d v C ≤ h :=
    ((le_add_of_nonneg_left hS).trans (le_add_of_nonneg_right hρ)).trans hh
  have hρh : ρ ≤ h := (le_add_of_nonneg_left (add_nonneg hS hS')).trans hh
  have h0 : 0 ≤ h := hρ.trans hρh
  have Hh : ∀ j ≠ i, j ≠ jt → Bill e v σ h 0 (-10 * wild v n) (f j) :=
    fun j hj hj' => (H j hj hj').mono hρh h0 le_rfl le_rfl
  have Hmon : ∀ a : S.active c i, Bill e v σ h 0 ((a.val i : ℝ) * C)
      (stationaryPart (mixedRoots n i var k x f jt t kt) a) := fun a =>
    bill_stationaryPart_mixed h0 hjt hkt (bill_stationaryPart_pert n var k hB0 hB
      (Function.update x jt 1) (based_placeholder hf) (bill_placeholder Hh) a)
  have hβ : ∀ a : S.active c i,
      (a.val i : ℝ) * C + (a.val i : ℕ) * (-C + infinity v / n) ≤ rootCost v n d := fun a => by
    rw [rootCost_of_wild hw, infinity_of_wild hw, zero_div, add_zero]
    exact le_of_eq (by ring)
  have habs := absolute_mixedRoots (var := var) (k := k) (x := x) (t := t) hz hf Hh hkt
  have hev : ∀ j, j ≠ i →
      ι (eval σ z (mixedRoots n i var k x f jt t kt j)) = (A.left.r j : ℂ) := by
    intro j hj
    by_cases hjt' : j = jt
    · subst hjt'
      rw [mixedRoots, Function.update_self, eval_rampRoot]
      exact hrt
    · have hrad : Absolute σ z ((radical n (f j) : (Puiseux L K)ˣ) : Puiseux L K) :=
        absoluteM_of_lt ((Hh j hj hjt').radical (hf j hj hjt')).quote hz () ()
      rw [mixedRoots, Function.update_of_ne hjt', pertRoots, ite_eq_right hj,
        eval_mul (absolute_C _) hrad, eval_C]
      exact hrj j hj hjt'
  refine eq_relPort_of_basic pc A ?_
  exact shapeGate_basic_of_bill (e := fun o => o.elim 1 e) (h := fun o => o.elim 0 h) (z := z) ι
    pc hw hν hνa D A hζn d hk hk' (mixedRoots_self hjt) (mixedRoots_self hjt)
    (fun j hj => mixedRoots_of_ne var' k' hj) (mixedRoots_mem_freeOf htv hfv)
    (mixedRoots_mem_freeOf htv' hfv') (aground_mixedRoots hkt) Hmon
    (bill_rampRoot_of_le hk0 hhp) (bill_rampRoot_of_le hk0' hhq) hβ hβ (by simp [hw]) hz hzp hzq
    hζ (by rw [eval_rampRoot]; exact hra) (by rw [eval_rampRoot]; exact hrb)
    (map_eval_stationaryPart ι habs hev)

end Gate

end

end SectionConjecture.LogBound.ScalarGates
