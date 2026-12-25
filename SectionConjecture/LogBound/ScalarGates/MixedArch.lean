import SectionConjecture.LogBound.ScalarGates.MixedEval
import SectionConjecture.LogBound.ArcGates.PrincipalArch

/-!
# The evaluated shared ramp step at infinity

The archimedean counterpart of `shapeGate_basic_of_bill` (`ArcEval.lean`) and of
`mixedGate_eq_relPort` (`MixedEval.lean`), `#542`. At infinity the tame arguments fail in three
places, each replaced here:

* Convergence (`arcRootsConverge_ramp_arch`): a single sheet radical is paid for through the
  cyclic radical products (`ArcGates.bill_radical_arch`, offset `cycCost`) since the marked
  roots have offset `rootCost none = -2/N` only. The centre `X_a^{k/e_a}` has a Laurent inverse,
  which converges off `z_a = 0` (as in `arcRootsConverge_ramp`), and the marked roots are based
  after the displacement (`based_arcRoot_ramp`).
* Small arguments (`small_of_bill_arch`): the sheet argument `mon u · γ^{u_i}` has offset
  `β u + u_i bc ≤ -2/N - u_i/N` (`bill_sheetBase_arch`), so its value, the active monomial at
  the roots of the endpoint, has norm `≤ exp(-2/N) < 1` on the closed polydisc
  (`ArcGates.absolute_norm_eval_le_of_bill_arch`); the `N`th power is the monomial at the
  endpoint.
* Principal branches: the evaluated sheet radicals are `Radicals.branchRoot` for the
  archimedean absolute value (`ArcGates.eval_sheetRoot_eq_branchRoot_arch`) at the common
  offset `-2/N`.

Then `shapeGate_basic_of_bill_arch` is the evaluated gate of a shape at infinity, and
`mixedGate_eq_relPort_arch` the evaluated mixed step, with the cost hypotheses of
`mixed_pricing` at `v = none` (the extra `1_∞` of `rampBudget` in the endpoint variables). The
perturbed stationary roots are identified through their principal branches
`σ(x_j) · exp(log(1 + f_j(z))/N)` (`ArcGates.eval_radical_arch`). As at a tame place, `z` lies
strictly inside the polydisc of the slopes and off both endpoint variables.
-/

namespace SectionConjecture.LogBound.ScalarGates

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith Real
open OAI.NumberTheory.Transcendence.PadicSchanuel FourierFrames Polylogarithm
open OAI.NumberTheory.Transcendence.PolyAction (monoEval monoEval_prod)
open ArcGates
open HahnSeries (C)
open Equiv (Perm)
open scoped Kronecker

set_option autoImplicit false

/-! ### The sheet arguments and the frame roots at infinity -/

section Converge

variable {L K : Type} [Fintype L] [Field K] [CharZero K] {N : ℕ} [NeZero N] {A : Type}
  {mon : A → Puiseux L K} {deg : A → ℕ} {β : A → ℝ} {bc : ℝ}

omit [CharZero K] in
/-- **At infinity the sheet arguments `mon a · c^{deg a}` have offset `-2/N`**, under the
per-place bounds of the arc frame: `hβ` leaves `deg a / N ≥ 0` to spare. -/
theorem bill_sheetBase_arch {eL : L → ℕ+} {σ : K →+* completedAt none} {hL : L → ℝ}
    {c : (Puiseux L K)ˣ} (d : ℕ) (Hmon : ∀ a, Bill eL none σ hL 0 (β a) (mon a))
    (Hc : Bill eL none σ hL 0 bc (c : Puiseux L K))
    (hβ : ∀ a, β a + deg a * (bc + infinity none / N) ≤ rootCost none N d) (a : A) :
    Bill eL none σ hL 0 (-2 / N) (mon a * (c : Puiseux L K) ^ deg a) := by
  have H := (Hmon a).mul (Hc.pow (deg a))
  rw [smul_zero, add_zero] at H
  refine H.mono_b ?_
  have h1 := hβ a
  simp only [infinity_none, rootCost, ↓reduceIte] at h1
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h2 : (0 : ℝ) ≤ deg a * (1 / N) := by positivity
  have h3 : (deg a : ℝ) * (bc + 1 / N) = deg a * bc + deg a * (1 / N) := by ring
  linarith

variable [DecidableEq L] {e : Option L → ℕ+} {σ : K →+* completedAt none} {h : Option L → ℝ}
  {z : L → completedAt none} {ζ : K}

/-- **The roots of the ramp frame converge at infinity**, under the per-place costs of the
marked roots, strictly inside the polydisc of the slopes and off `z_a = 0`. -/
theorem arcRootsConverge_ramp_arch (hζ : IsPrimitiveRoot ζ N) (d : ℕ) {a : L} {k : ℤ}
    (hk : (N : ℤ) * k = e (some a)) (hmon : ∀ b, Aground (mon b)) (hdeg : ∀ b, 0 < deg b)
    (Hmon : ∀ b, Bill (fun j => e (some j)) none σ (fun j => h (some j)) 0 (β b) (mon b))
    (Hc : Bill (fun j => e (some j)) none σ (fun j => h (some j)) 0 bc
      ((rampRoot a k : (Puiseux L K)ˣ) : Puiseux L K))
    (hβ : ∀ b, β b + deg b * (bc + infinity none / N) ≤ rootCost none N d)
    (hy : 10 * wild none N ≤ h none / (e none : ℕ))
    (hz : ∀ j, ‖z j‖ < rad (fun j => e (some j)) (fun j => h (some j)) j) (hza : z a ≠ 0) :
    ArcRootsConverge σ z N ζ (rampRoot a k) mon deg := by
  have HA : ∀ b, Bill e none σ h 0 (-2 / N) (arcRoot N (rampRoot a k) mon deg b) := fun b => by
    simpa [rootCost] using bill_arcRoot d Hmon Hc hβ hy b
  have hA : ∀ b, Based (arcRoot N (rampRoot a k) mon deg b) :=
    based_arcRoot_ramp (e := fun j => e (some j)) hk hmon hdeg
  have HS : ∀ s : A × ZMod N, Bill e none σ h 0 (cycCost none N)
      (sheetRoot N ζ (arcRoot N (rampRoot a k) mon deg) s : Puiseux (Option L) K) := fun s => by
    have H1 := bill_radical_arch (HA s.1) (hA s.1) hζ s.2 (k := 1) (by norm_num)
    rwa [zpow_one] at H1
  have HS' : ∀ s : A × ZMod N, Bill e none σ h 0 (cycCost none N)
      (↑(sheetRoot N ζ (arcRoot N (rampRoot a k) mon deg) s)⁻¹ : Puiseux (Option L) K) :=
    fun s => by
      have H1 := bill_radical_arch (HA s.1) (hA s.1) hζ s.2 (k := -1) (by norm_num)
      rwa [zpow_neg_one] at H1
  exact
    { root := mem_yAbsRing_of_bill (by simpa using bill_zAt_pow hy Hc 1) hz
      root_inv := by
        rw [zAt_inv_val]
        refine Subring.mul_mem _ (lift_mem_yAbsRing σ z ?_) (yRoot_inv_mem_yAbsRing hy hz)
        rw [rampRoot, monomial_inv]
        refine absolute_single 1 fun j hj => ?_
        by_cases hja : j = a
        · exact absurd (hja ▸ hj) hza
        · simp [Pi.single_eq_of_ne hja]
      sheet := fun s => mem_yAbsRing_of_bill (HS s) hz
      sheet_inv := fun s => mem_yAbsRing_of_bill (HS' s) hz
      marked := fun b => absoluteM_of_lt (Hmon b) hz () () }

end Converge

/-! ### Small arguments at infinity -/

section Small

open TorusActions TorusCovariance

variable {L K : Type} [Fintype L] [Field K] [CharZero K] {e : Option L → ℕ+}
  {σ : K →+* completedAt none} {h : Option L → ℝ} {z : L → completedAt none}
  {ν : AbsoluteValue ℂ ℝ} {S : Shape} {n : ℕ} [NeZero n] {c : S.Code} {i : S.Q}
  {y : S.Q → ℂˣ} {γ : (Puiseux L K)ˣ} {mon : S.active c i → Puiseux L K}
  {deg : S.active c i → ℕ} {β : S.active c i → ℝ} {bc : ℝ}

/-- **Small arguments at infinity from the costs.** The endpoint whose moving root and marked
monomials are the evaluated ones has small arguments for the active monomials, for the
archimedean absolute value. -/
theorem small_of_bill_arch (hν : ∀ x, ν x = ‖x‖) (d : ℕ)
    (Hmon : ∀ a, Bill (fun j => e (some j)) none σ (fun j => h (some j)) 0 (β a) (mon a))
    (Hc : Bill (fun j => e (some j)) none σ (fun j => h (some j)) 0 bc (γ : Puiseux L K))
    (hβ : ∀ a, β a + deg a * (bc + infinity none / n) ≤ rootCost none n d)
    (hdeg : ∀ a, deg a = a.val i)
    (hz : ∀ j, ‖z j‖ < rad (fun j => e (some j)) (fun j => h (some j)) j)
    (a : TorusActions.Endpoint n y) (hr : eval σ z γ = a.r i)
    (hm : ∀ u, eval σ z (mon u) = monoEval u.val (Function.update (fun j => (a.r j : ℂ)) i 1)) :
    Small ν c i y := by
  intro u hu
  have hγ : Absolute σ z (γ : Puiseux L K) := absoluteM_of_lt Hc hz () ()
  have hmarked : ∀ u, Absolute σ z (mon u) := fun u => absoluteM_of_lt (Hmon u) hz () ()
  have H1 : Bill (fun j => e (some j)) none σ (fun j => h (some j)) 0 0
      (C (-((1 : K) ^ (-(0 : ZMod n)).val)) : Puiseux L K) := by
    refine bill_C ?_
    simp
  have HB := H1.mul (bill_sheetBase_arch d Hmon Hc hβ ⟨u, hu⟩)
  simp only [zero_add] at HB
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hs := (absolute_norm_eval_le_of_bill_arch HB fun j => (hz j).le).2.trans_lt
    (Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos (by norm_num) hn))
  have hrise := map_eval_sheetArg (ζ := 1) (RingHom.id ℂ) hγ hmarked hdeg hr hm
    (⟨u, hu⟩, (0 : ZMod n))
  rw [RingHom.id_apply] at hrise
  rw [hrise] at hs
  simp only [rise, neg_zero, ZMod.val_zero, pow_zero, one_mul, norm_neg] at hs
  have he : monoEval u (fun j => (y j : ℂ)) = monoEval u (fun j => (a.r j : ℂ)) ^ n := by
    rw [monoEval_prod, monoEval_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← a.power j]
    simp only [Units.val_pow_eq_pow_val]
    ring
  rw [hν, he, norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) hs (NeZero.ne n)

end Small

/-! ### The evaluated gate of a shape at infinity -/

section Basic

open TorusActions TorusCovariance

variable {L K : Type} [Fintype L] [DecidableEq L] [Field K] [CharZero K] {e : Option L → ℕ+}
  {σ : K →+* completedAt none} {h : Option L → ℝ} {z : L → completedAt none}
  {ν : AbsoluteValue ℂ ℝ} {S : Shape} {n : ℕ} [NeZero n] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  (pc : GL S.Wire (ZMod n) →* Perm Λ) {c : S.Code} {i : S.Q} {y y' : S.Q → ℂˣ}

/-- **At infinity the evaluated gate of a shape is the step `Route.basic`**, rescaled on its
fresh modes by the moving coordinate at the two vertices: `shapeGate_basic_of_bill` for the
archimedean absolute value. The convergence, the principal branches and the small arguments
come from the per-place costs of the marked roots, strictly inside the polydisc of the slopes
and off the endpoint variables' zeros. -/
theorem shapeGate_basic_of_bill_arch (hν : ∀ x, ν x = ‖x‖) (D : ℕ) (A : Route n i y y') {ζ : K}
    (hζn : IsPrimitiveRoot ζ n) (d : ℕ) {var var' : L} {k k' : ℤ}
    (hk : (n : ℤ) * k = e (some var)) (hk' : (n : ℤ) * k' = e (some var'))
    {r r' : S.Q → Puiseux L K} (hri : r i = ((rampRoot var k : (Puiseux L K)ˣ) : Puiseux L K))
    (hri' : r' i = ((rampRoot var' k' : (Puiseux L K)ˣ) : Puiseux L K))
    (hr : ∀ j, j ≠ i → r' j = r j) (hfree : ∀ j, j ≠ i → r j ∈ freeOf var)
    (hfree' : ∀ j, j ≠ i → r j ∈ freeOf var') (hag : ∀ j, j ≠ i → Aground (r j))
    {β : S.active c i → ℝ} {bp bq : ℝ}
    (Hmon : ∀ a, Bill (fun j => e (some j)) none σ (fun j => h (some j)) 0 (β a)
      (stationaryPart r a))
    (Hp : Bill (fun j => e (some j)) none σ (fun j => h (some j)) 0 bp
      ((rampRoot var k : (Puiseux L K)ˣ) : Puiseux L K))
    (Hq : Bill (fun j => e (some j)) none σ (fun j => h (some j)) 0 bq
      ((rampRoot var' k' : (Puiseux L K)ˣ) : Puiseux L K))
    (hβp : ∀ a, β a + (a.val i : ℕ) * (bp + infinity none / n) ≤ rootCost none n d)
    (hβq : ∀ a, β a + (a.val i : ℕ) * (bq + infinity none / n) ≤ rootCost none n d)
    (hy0 : 10 * wild none n ≤ h none / (e none : ℕ))
    (hz : ∀ j, ‖z j‖ < rad (fun j => e (some j)) (fun j => h (some j)) j)
    (hzp : z var ≠ 0) (hzq : z var' ≠ 0) (hζ : σ ζ = A.left.ζ)
    (hra : eval σ z ((rampRoot var k : (Puiseux L K)ˣ) : Puiseux L K) = A.left.r i)
    (hrb : eval σ z ((rampRoot var' k' : (Puiseux L K)ˣ) : Puiseux L K) = A.right.r i)
    (hma : ∀ a : S.active c i, eval σ z (stationaryPart r a) =
      monoEval a.val (Function.update (fun j => (A.left.r j : ℂ)) i 1)) :
    (evalM σ z (shapeGate pc (fun j => e (some j)) D ζ
        (shapeEndpoint (c := c) (i := i) var k r)
        (shapeEndpoint (c := c) (i := i) var' k' r'))).reindex
        (Equiv.prodComm Λ (Fin D)) (Equiv.prodComm Λ (Fin D)) *
        (modeScale D (y i : ℂ) ⊗ₖ (1 : Matrix Λ Λ ℂ)) =
      (modeScale D (y' i : ℂ) ⊗ₖ (1 : Matrix Λ Λ ℂ)) *
        (Route.basic pc ν c D A : Matrix (Fin D × Λ) (Fin D × Λ) ℂ) := by
  have hmon := aground_stationaryPart (c := c) hag
  have hdeg : ∀ a : S.active c i, 0 < a.val i := fun a => active_pos a
  have hpc := arcRootsConverge_ramp_arch hζn d hk hmon hdeg Hmon Hp hβp hy0 hz hzp
  have hqc := arcRootsConverge_ramp_arch hζn d hk' hmon hdeg Hmon Hq hβq hy0 hz hzq
  have hB0p := based_rampMarked (e := fun j => e (some j)) hk hmon hdeg
  have hB0q := based_rampMarked (e := fun j => e (some j)) hk' hmon hdeg
  have hmb : ∀ a : S.active c i, eval σ z (stationaryPart r a) =
      monoEval a.val (Function.update (fun j => (A.right.r j : ℂ)) i 1) :=
    fun a => (hma a).trans (congrArg _ (update_left_eq_right A))
  have hn : (-2 : ℝ) / n < 0 :=
    div_neg_of_neg_of_pos (by norm_num) (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n))
  have hzc : ∀ j, ‖z j‖ ≤ rad (fun j => e (some j)) (fun j => h (some j)) j := fun j => (hz j).le
  have hwa : ∀ s, (RingHom.id ℂ) (eval σ z (sheetRoot n ζ
      (fun a => stationaryPart r a * ((rampRoot var k : (Puiseux L K)ˣ) : Puiseux L K) ^ a.val i)
      s : Puiseux L K)) = (actual ν c i A.left).w s := fun s => by
    have hs := map_eval_sheetArg (ζ := ζ) (r := fun j => (A.left.r j : ℂ)) (RingHom.id ℂ)
      hpc.absolute_root hpc.marked (fun _ => rfl) hra hma s
    rw [RingHom.id_apply, RingHom.id_apply] at hs
    rw [RingHom.id_apply, eval_sheetRoot_eq_branchRoot_arch hν hζn hB0p
      (bill_sheetBase_arch d Hmon Hp hβp) hn hzc s, hs, hζ]
    rfl
  have hwb : ∀ s, (RingHom.id ℂ) (eval σ z (sheetRoot n ζ
      (fun a => stationaryPart r a * ((rampRoot var' k' : (Puiseux L K)ˣ) : Puiseux L K) ^ a.val i)
      s : Puiseux L K)) = (actual ν c i A.right).w s := fun s => by
    have hs := map_eval_sheetArg (ζ := ζ) (r := fun j => (A.right.r j : ℂ)) (RingHom.id ℂ)
      hqc.absolute_root hqc.marked (fun _ => rfl) hrb hmb s
    rw [RingHom.id_apply, RingHom.id_apply] at hs
    rw [RingHom.id_apply, eval_sheetRoot_eq_branchRoot_arch hν hζn hB0q
      (bill_sheetBase_arch d Hmon Hq hβq) hn hzc s, hs, hζ, A.gen]
    rfl
  have key := arcGate_basic_of_units (RingHom.id ℂ) pc ν c D A
    (based_arcRoot_ramp (e := fun j => e (some j)) hk hmon hdeg)
    (based_arcRoot_ramp (e := fun j => e (some j)) hk' hmon hdeg) hpc hqc (fun _ => rfl)
    (Or.inl hν)
    (small_of_bill_arch hν d Hmon Hp hβp (fun _ => rfl) hz A.left hra hma)
    (small_of_bill_arch hν d Hmon Hq hβq (fun _ => rfl) hz A.right hrb hmb) hζ hra hrb
    hma hwa hwb
  rw [shapeGate_eq_arc pc (fun j => e (some j)) D ζ hk hk' hri hri' hr hfree hfree' hag]
  simpa only [RingHom.coe_id, Matrix.map_id] using key

end Basic

/-! ### The evaluated mixed step at infinity -/

section Gate

open TorusActions TorusCovariance

variable {L K : Type} [Fintype L] [DecidableEq L] [Field K] [CharZero K]
  {σ : K →+* completedAt none} {z : L → completedAt none} {ν : AbsoluteValue ℂ ℝ} {S : Shape}
  {n : ℕ} [NeZero n] {Λ : Type} [Fintype Λ] [DecidableEq Λ] (pc : GL S.Wire (ZMod n) →* Perm Λ)
  {c : S.Code} {i : S.Q} {y y' : S.Q → ℂˣ}

/-- **At infinity the evaluated gate between the mixed endpoints is the relative port**
`relPort A A.left A.right`: `mixedGate_eq_relPort` for the archimedean absolute value, with the
same endpoints and the cost hypotheses of `mixed_pricing` at `v = none` (the slopes of
`pertBudget` include the extra `1` of `rampBudget` in both endpoint variables). The perturbed
stationary roots are identified through their principal branches: the value of
`(1 + f_j)^{1/N}` is `exp(log(1 + f_j(z))/N)` (`ArcGates.eval_radical_arch`). -/
theorem mixedGate_eq_relPort_arch (hν : ∀ x, ν x = ‖x‖) (D : ℕ) (A : Route n i y y') {ζ : K}
    (hζn : IsPrimitiveRoot ζ n) (d : ℕ) {e : L → ℕ+} {var var' : L} {k k' : ℤ}
    (hk : (n : ℤ) * k = e var) (hk' : (n : ℤ) * k' = e var') {jt : S.Q} (hjt : jt ≠ i) {t : L}
    (htv : t ≠ var) (htv' : t ≠ var') {kt : ℤ} (hkt : 0 ≤ kt) {x : S.Q → K}
    {f : S.Q → Puiseux L K} (hf : ∀ j ≠ i, j ≠ jt → Based (f j))
    (hfv : ∀ j ≠ i, j ≠ jt → f j ∈ freeOf var) (hfv' : ∀ j ≠ i, j ≠ jt → f j ∈ freeOf var')
    {B : S.Q → ℝ} (hB0 : 0 ≤ B) (hB : ∀ m : S.active c i, ∀ j ≠ i, (m.val j : ℝ) ≤ m.val i * B j)
    {ρ : L → ℝ} (hρ : 0 ≤ ρ) (H : ∀ j ≠ i, j ≠ jt → Bill e none σ ρ 0 (-10 * wild none n) (f j))
    {h : L → ℝ}
    (hh : rootSlope e var k n d none
        (envelope i B (Function.update x jt 1) σ + radEnvelope i B none n) +
      rootSlope e var' k' n d none
        (envelope i B (Function.update x jt 1) σ + radEnvelope i B none n) + ρ +
      infinity none • (Pi.single var 1 + Pi.single var' 1) ≤ h)
    (hz : ∀ j, ‖z j‖ < rad e h j) (hzp : z var ≠ 0) (hzq : z var' ≠ 0)
    (hζ : σ ζ = A.left.ζ) (hra : z var ^ k = A.left.r i) (hrb : z var' ^ k' = A.right.r i)
    (hrt : z t ^ kt = A.left.r jt)
    (hrj : ∀ j ≠ i, j ≠ jt →
      σ (x j) * Complex.exp (Complex.log (1 + eval σ z (f j)) / n) = A.left.r j) :
    (evalM σ z (shapeGate pc e D ζ
        (shapeEndpoint (c := c) (i := i) var k (mixedRoots n i var k x f jt t kt))
        (shapeEndpoint (c := c) (i := i) var' k' (mixedRoots n i var' k' x f jt t kt)))).reindex
        (Equiv.prodComm Λ (Fin D)) (Equiv.prodComm Λ (Fin D)) =
      (A.relPort pc ν c D A.left A.right : Matrix (Fin D × Λ) (Fin D × Λ) ℂ) := by
  obtain ⟨Hmon, Hp, Hq, hβ⟩ := mixed_pricing d hk hk' hjt hkt hf hB0 hB hρ H hh
  have hρh : ρ ≤ h := by
    refine le_trans ?_ hh
    have hC0 := add_nonneg (envelope_nonneg i hB0 (Function.update x jt 1) σ)
      (radEnvelope_nonneg i hB0 none n)
    have hn0 : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
    have hk0 : 0 < k := pos_of_mul_pos_right (hk.symm ▸ by positivity) hn0.le
    have hk0' : 0 < k' := pos_of_mul_pos_right (hk'.symm ▸ by positivity) hn0.le
    have hS := rootSlope_nonneg e var hk0 n d none hC0
    have hS' := rootSlope_nonneg e var' hk0' n d none hC0
    have hI : (0 : L → ℝ) ≤ infinity none • ((Pi.single var 1 : L → ℝ) + Pi.single var' 1) :=
      smul_nonneg (infinity_nonneg none)
        (add_nonneg (Pi.single_nonneg.2 zero_le_one) (Pi.single_nonneg.2 zero_le_one))
    exact (le_add_of_nonneg_left (add_nonneg hS hS')).trans (le_add_of_nonneg_right hI)
  have Hh : ∀ j ≠ i, j ≠ jt → Bill e none σ h 0 (-10 * wild none n) (f j) :=
    fun j hj hj' => (H j hj hj').mono hρh (hρ.trans hρh) le_rfl le_rfl
  have hb : -10 * wild none n < 0 := by rw [wild_none]; norm_num
  have habs := absolute_mixedRoots (var := var) (k := k) (x := x) (t := t) hz hf Hh hkt
  have hev : ∀ j, j ≠ i → eval σ z (mixedRoots n i var k x f jt t kt j) = (A.left.r j : ℂ) := by
    intro j hj
    by_cases hjt' : j = jt
    · subst hjt'
      rw [mixedRoots, Function.update_self, eval_rampRoot]
      exact hrt
    · have hrad : Absolute σ z ((radical n (f j) : (Puiseux L K)ˣ) : Puiseux L K) :=
        absoluteM_of_lt ((Hh j hj hjt').radical (hf j hj hjt')).quote hz () ()
      rw [mixedRoots, Function.update_of_ne hjt', pertRoots, ite_eq_right hj,
        eval_mul (absolute_C _) hrad, eval_C,
        eval_radical_arch (N := n) (Hh j hj hjt') hb (hf j hj hjt') fun l => (hz l).le]
      exact hrj j hj hjt'
  refine eq_relPort_of_basic pc A ?_
  exact shapeGate_basic_of_bill_arch (e := fun o => o.elim 1 e) (h := fun o => o.elim 10 h)
    (z := z) pc hν D A hζn d hk hk' (mixedRoots_self hjt) (mixedRoots_self hjt)
    (fun j hj => mixedRoots_of_ne var' k' hj) (mixedRoots_mem_freeOf htv hfv)
    (mixedRoots_mem_freeOf htv' hfv') (aground_mixedRoots hkt) Hmon
    Hp Hq hβ hβ (by simp) hz hzp hzq
    hζ (by rw [eval_rampRoot]; exact hra) (by rw [eval_rampRoot]; exact hrb)
    (map_eval_stationaryPart (RingHom.id ℂ) habs hev)

end Gate

end

end SectionConjecture.LogBound.ScalarGates
