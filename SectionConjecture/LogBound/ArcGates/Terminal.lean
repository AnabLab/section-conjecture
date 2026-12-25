import SectionConjecture.LogBound.ArcGates.Principal
import SectionConjecture.LogBound.TerminalFrames.Unit

/-!
# The evaluated arc gates are the terminal steps

Bridge item M5 for the arc gates (`#542`, R5): the evaluated arc gates in the form used by
`TerminalFrames` (`Route.basic`, `pair`, `cancel`, `expansion`).

* `arcGate_basic`: for a stationary route `A` (`TorusCovariance.Route`) whose endpoints carry
  the evaluated data (generator `ι (σ ζ)`, moving roots the evaluated centre roots, the other
  roots read off the marked monomials, sheet roots the evaluated sheet radicals), the evaluated
  arc gate with its ports reordered is `Route.basic` (openai/math's `rootTransport` at the
  `actual` endpoint roots), after rescaling the jets by `diag((y_i)^k)` at each end.
* `arcGate_basic_of_bill`: at a tame place (`wild v N = 0`, as at the receiver), the
  convergence, the principal branches and the small-argument conditions all follow from the
  per-place cost bounds of the frames, strictly inside the polydisc of the slopes. What is
  left is the alignment of the data: generator, moving roots and marked monomials.
* `small_of_bill`: the small-argument condition `TorusCovariance.Small` at an endpoint, from
  the same bounds.
-/

namespace SectionConjecture.LogBound.ArcGates

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith Real
open OAI.NumberTheory.Transcendence.PadicSchanuel
open OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames
open OAI.NumberTheory.Transcendence.PolyAction (monoEval monoEval_prod)
open HahnSeries (C)
open ScalarGates
open TorusActions TorusCovariance
open Equiv (Perm)
open scoped Kronecker

set_option autoImplicit false

/-! ### The general identification -/

section General

variable {L K : Type} [Fintype L] [Field K] [CharZero K] {W : Type} [NormedField W]
  [CompleteSpace W] {σ : K →+* W} {z : L → W} (ι : W →+* ℂ)
  {S : Polylogarithm.Shape} {n : ℕ} [NeZero n] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  (pc : Matrix.GeneralLinearGroup S.Wire (ZMod n) →* Perm Λ) (ν : AbsoluteValue ℂ ℝ)
  (c : S.Code) {i : S.Q} {y y' : S.Q → ℂˣ}

omit [Fintype L] [CharZero K] [CompleteSpace W] [NeZero n] in
/-- The marked monomials of a stationary route agree at both ends. -/
theorem update_left_eq_right (A : Route n i y y') :
    Function.update (fun j => (A.left.r j : ℂ)) i 1 =
      Function.update (fun j => (A.right.r j : ℂ)) i 1 := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [Function.update_of_ne hj, A.fixed j hj]

omit [Fintype L] [CharZero K] [CompleteSpace W] [NeZero n] in
/-- The moving root of an endpoint has `N`th power the moving coordinate. -/
theorem actual_pow (a : Endpoint n y) : (actual ν c i a).r i ^ n = (y i : ℂ) := by
  change (a.r i : ℂ) ^ n = _
  rw [← Units.val_pow_eq_pow_val, a.power]

/-- `arcGate_basic` for centre roots `γp, γq` that are only units, assuming only that the
marked roots `arcRoot` at each end are based (for instance `γ = X^{1/N}` at a monomial centre,
with a constant stationary part), with the gate written out as a `centreGate`. -/
theorem arcGate_basic_of_units (D : ℕ) (A : Route n i y y') {ζ : K}
    {mon : S.active c i → Puiseux L K} {deg : S.active c i → ℕ} {γp γq : (Puiseux L K)ˣ}
    (hBp : ∀ e, Based (arcRoot n γp mon deg e)) (hBq : ∀ e, Based (arcRoot n γq mon deg e))
    (hp : ArcRootsConverge σ z n ζ γp mon deg) (hq : ArcRootsConverge σ z n ζ γq mon deg)
    (hdeg : ∀ e, deg e = e.val i)
    (hv : Radicals.Tame n ν) (hy : Small ν c i y) (hy' : Small ν c i y')
    (hζ : ι (σ ζ) = A.left.ζ)
    (hra : ι (eval σ z γp) = A.left.r i) (hrb : ι (eval σ z γq) = A.right.r i)
    (hma : ∀ e, ι (eval σ z (mon e)) =
      monoEval e.val (Function.update (fun j => (A.left.r j : ℂ)) i 1))
    (hwa : ∀ e, ι (eval σ z (sheetRoot n ζ (fun e => mon e * (γp : Puiseux L K) ^ deg e) e :
      Puiseux L K)) = (actual ν c i A.left).w e)
    (hwb : ∀ e, ι (eval σ z (sheetRoot n ζ (fun e => mon e * (γq : Puiseux L K) ^ deg e) e :
      Puiseux L K)) = (actual ν c i A.right).w e) :
    ((evalM σ z (centreGate D (arcPhi ζ (sheetAction pc c i) (translationAction pc i) γq mon deg)
        (arcPsi ζ (sheetAction pc c i) (translationAction pc i) γp mon deg)
        (γp ^ n) (γq ^ n))).map ι).reindex (Equiv.prodComm Λ (Fin D)) (Equiv.prodComm Λ (Fin D)) *
        (modeScale D (y i : ℂ) ⊗ₖ (1 : Matrix Λ Λ ℂ)) =
      (modeScale D (y' i : ℂ) ⊗ₖ (1 : Matrix Λ Λ ℂ)) *
        (Route.basic pc ν c D A : Matrix (Fin D × Λ) (Fin D × Λ) ℂ) := by
  have hζ' : IsPrimitiveRoot (A.left.ζ : ℂ) n :=
    IsPrimitiveRoot.coe_units_iff.mpr A.left.primitive
  have ha : (actual ν c i A.left).Good (ι (σ ζ)) := by
    rw [hζ]
    exact (settled ν c i A.left hv hy).good
  have hb : (actual ν c i A.right).Good (ι (σ ζ)) := by
    rw [hζ, A.gen]
    exact (settled ν c i A.right hv hy').good
  have key := arcGate_transition_of_units pc ι D hBp hBq hp hq hdeg ha hb hra hrb hma
    (fun e => (hma e).trans (congrArg _ (update_left_eq_right A))) hwa hwb
  rw [actual_pow, actual_pow, hζ] at key
  rw [key, Route.basic, Vertex.leg, rootTransport_val D pc hζ']

/-- **The evaluated arc gate is the terminal step `Route.basic`.** -/
theorem arcGate_basic (D : ℕ) (A : Route n i y y') {ζ : K} {mon : S.active c i → Puiseux L K}
    {deg : S.active c i → ℕ} {p q : ArcCentre L K}
    (hp : ArcRootsConverge σ z n ζ p.root mon deg) (hq : ArcRootsConverge σ z n ζ q.root mon deg)
    (hmon : ∀ e, Based (mon e)) (hdeg : ∀ e, deg e = e.val i)
    (hv : Radicals.Tame n ν) (hy : Small ν c i y) (hy' : Small ν c i y')
    (hζ : ι (σ ζ) = A.left.ζ)
    (hra : ι (eval σ z p.root) = A.left.r i) (hrb : ι (eval σ z q.root) = A.right.r i)
    (hma : ∀ e, ι (eval σ z (mon e)) =
      monoEval e.val (Function.update (fun j => (A.left.r j : ℂ)) i 1))
    (hwa : ∀ e, ι (eval σ z (sheetRoot n ζ (fun e => mon e * (p.root : Puiseux L K) ^ deg e) e :
      Puiseux L K)) = (actual ν c i A.left).w e)
    (hwb : ∀ e, ι (eval σ z (sheetRoot n ζ (fun e => mon e * (q.root : Puiseux L K) ^ deg e) e :
      Puiseux L K)) = (actual ν c i A.right).w e) :
    ((evalM σ z (arcGate D ζ (sheetAction pc c i) (translationAction pc i) mon deg p q)).map
        ι).reindex (Equiv.prodComm Λ (Fin D)) (Equiv.prodComm Λ (Fin D)) *
        (modeScale D (y i : ℂ) ⊗ₖ (1 : Matrix Λ Λ ℂ)) =
      (modeScale D (y' i : ℂ) ⊗ₖ (1 : Matrix Λ Λ ℂ)) *
        (Route.basic pc ν c D A : Matrix (Fin D × Λ) (Fin D × Λ) ℂ) :=
  arcGate_basic_of_units ι pc ν c D A (based_arcRoot hmon p.aground) (based_arcRoot hmon q.aground)
    hp hq hdeg hv hy hy' hζ hra hrb hma
    hwa hwb

end General

/-! ### At a tame place -/

section Tame

variable {L K : Type} [Fintype L] [Field K] [CharZero K] {e : Option L → ℕ+}
  {v : Option Nat.Primes} {σ : K →+* completedAt v} {h : Option L → ℝ}
  {z : L → completedAt v} (ι : completedAt v →+* ℂ) {ν : AbsoluteValue ℂ ℝ}
  {S : Polylogarithm.Shape} {n : ℕ} [NeZero n] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  (pc : Matrix.GeneralLinearGroup S.Wire (ZMod n) →* Perm Λ)
  {c : S.Code} {i : S.Q} {y y' : S.Q → ℂˣ}

omit [CharZero K] [NeZero n] in
/-- The evaluated argument of a sheet radical is openai/math's `rise`. -/
theorem map_eval_sheetArg {ζ : K} {γ : (Puiseux L K)ˣ} {mon : S.active c i → Puiseux L K}
    {deg : S.active c i → ℕ} (hγ : Absolute σ z (γ : Puiseux L K))
    (hmarked : ∀ e, Absolute σ z (mon e)) (hdeg : ∀ e, deg e = e.val i) {r : S.Q → ℂ}
    (hr : ι (eval σ z γ) = r i)
    (hm : ∀ e, ι (eval σ z (mon e)) = monoEval e.val (Function.update r i 1))
    (s : S.Sheet c i (ZMod n)) :
    ι (eval σ z (C (-(ζ ^ (-s.2).val)) * (mon s.1 * (γ : Puiseux L K) ^ deg s.1))) =
      rise (ι (σ ζ)) r s := by
  rw [eval_mul (absolute_C _) ((hmarked s.1).mul (absolute_pow hγ _)),
    eval_mul (hmarked s.1) (absolute_pow hγ _), eval_pow' hγ, eval_C, map_mul, map_mul,
    map_pow, hr, hm, hdeg, rise, monoEval_eq_update s.1.val r i]
  simp only [map_neg, map_pow]
  ring

variable {N : ℕ} [NeZero N] {ζ : K} {γ : (Puiseux L K)ˣ} {mon : S.active c i → Puiseux L K}
  {deg : S.active c i → ℕ} {β : S.active c i → ℝ} {bc bc' : ℝ}

/-- **Small arguments from the costs.** At a tame place, the endpoint whose moving root and
marked monomials are the evaluated ones has small arguments for the active monomials. -/
theorem small_of_bill (hw : wild v n = 0) (hν : ∀ x, ν (ι x) = ‖x‖) (hνa : IsNonarchimedean ν)
    (d : ℕ) (hB0 : ∀ e, Based (mon e * (γ : Puiseux L K) ^ deg e))
    (Hmon : ∀ a, Bill (fun j => e (some j)) v σ (fun j => h (some j)) 0 (β a) (mon a))
    (Hc : Bill (fun j => e (some j)) v σ (fun j => h (some j)) 0 bc (γ : Puiseux L K))
    (hβ : ∀ a, β a + deg a * (bc + infinity v / n) ≤ rootCost v n d)
    (hdeg : ∀ e, deg e = e.val i)
    (hz : ∀ j, ‖z j‖ < rad (fun j => e (some j)) (fun j => h (some j)) j)
    (a : Endpoint n y) (hr : ι (eval σ z γ) = a.r i)
    (hm : ∀ e, ι (eval σ z (mon e)) = monoEval e.val (Function.update (fun j => (a.r j : ℂ)) i 1)) :
    Small ν c i y := by
  intro u hu
  have hγ : Absolute σ z (γ : Puiseux L K) := absoluteM_of_lt Hc hz () ()
  have hmarked : ∀ e, Absolute σ z (mon e) := fun e => absoluteM_of_lt (Hmon e) hz () ()
  have Hf := bill_sheetBase hw d Hmon Hc hβ
  have H1 : Bill (fun j => e (some j)) v σ (fun j => h (some j)) 0 0
      (C (-((1 : K) ^ (-(0 : ZMod n)).val)) : Puiseux L K) := by
    refine bill_C ?_
    simp
  have HB := H1.mul (Hf ⟨u, hu⟩)
  rw [zero_add, zero_add] at HB
  have hB := branch_eval_radical (N := n) ι hw hν hνa HB
    ((hB0 ⟨u, hu⟩).mul_left (aground_C _)) hz
  have hs := hB.small
  rw [map_eval_sheetArg (ζ := 1) ι hγ hmarked hdeg hr hm (⟨u, hu⟩, 0)] at hs
  simp only [rise, neg_zero, ZMod.val_zero, pow_zero, one_mul, AbsoluteValue.map_neg] at hs
  have he : monoEval u (fun j => (y j : ℂ)) = monoEval u (fun j => (a.r j : ℂ)) ^ n := by
    rw [monoEval_prod, monoEval_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← a.power j]
    simp only [Units.val_pow_eq_pow_val]
    ring
  rw [he, map_pow]
  exact pow_lt_one₀ (ν.nonneg _) hs (NeZero.ne n)

/-- **At a tame place the evaluated arc gate is `Route.basic`.** The convergence of the frame
roots, the principal branches of the sheet radicals and the small-argument conditions at both
ends come from the per-place costs of the frames (`quote_arcFrame`), strictly inside the
polydisc of the slopes. The remaining hypotheses align the data: the generator, the moving
roots at the two centres and the marked monomials. -/
theorem arcGate_basic_of_bill (hw : wild v n = 0) (hν : ∀ x, ν (ι x) = ‖x‖)
    (hνa : IsNonarchimedean ν) (D : ℕ) (A : Route n i y y') {ζ : K} (hζn : IsPrimitiveRoot ζ n)
    (d : ℕ) {mon : S.active c i → Puiseux L K} {deg : S.active c i → ℕ}
    {β : S.active c i → ℝ} {p q : ArcCentre L K} {bp bp' bq bq' : ℝ}
    (hmon : ∀ e, Based (mon e)) (hdeg : ∀ e, deg e = e.val i)
    (Hmon : ∀ a, Bill (fun j => e (some j)) v σ (fun j => h (some j)) 0 (β a) (mon a))
    (Hp : Bill (fun j => e (some j)) v σ (fun j => h (some j)) 0 bp (p.root : Puiseux L K))
    (Hp' : Bill (fun j => e (some j)) v σ (fun j => h (some j)) 0 bp'
      ((p.root⁻¹ : (Puiseux L K)ˣ) : Puiseux L K))
    (Hq : Bill (fun j => e (some j)) v σ (fun j => h (some j)) 0 bq (q.root : Puiseux L K))
    (Hq' : Bill (fun j => e (some j)) v σ (fun j => h (some j)) 0 bq'
      ((q.root⁻¹ : (Puiseux L K)ˣ) : Puiseux L K))
    (hβp : ∀ a, β a + deg a * (bp + infinity v / n) ≤ rootCost v n d)
    (hβq : ∀ a, β a + deg a * (bq + infinity v / n) ≤ rootCost v n d)
    (hy0 : 10 * wild v n ≤ h none / (e none : ℕ))
    (hz : ∀ j, ‖z j‖ < rad (fun j => e (some j)) (fun j => h (some j)) j)
    (hζ : ι (σ ζ) = A.left.ζ)
    (hra : ι (eval σ z p.root) = A.left.r i) (hrb : ι (eval σ z q.root) = A.right.r i)
    (hma : ∀ e, ι (eval σ z (mon e)) =
      monoEval e.val (Function.update (fun j => (A.left.r j : ℂ)) i 1)) :
    ((evalM σ z (arcGate D ζ (sheetAction pc c i) (translationAction pc i) mon deg p q)).map
        ι).reindex (Equiv.prodComm Λ (Fin D)) (Equiv.prodComm Λ (Fin D)) *
        (modeScale D (y i : ℂ) ⊗ₖ (1 : Matrix Λ Λ ℂ)) =
      (modeScale D (y' i : ℂ) ⊗ₖ (1 : Matrix Λ Λ ℂ)) *
        (Route.basic pc ν c D A : Matrix (Fin D × Λ) (Fin D × Λ) ℂ) := by
  have hN : ν (n : ℂ) = 1 := by rw [← map_natCast ι, hν, norm_natCast_of_wild (σ := σ) hw]
  have hpc := arcRootsConverge_of_bill hw hζn d hmon Hmon Hp Hp' hβp hy0 hz
  have hqc := arcRootsConverge_of_bill hw hζn d hmon Hmon Hq Hq' hβq hy0 hz
  have hmb : ∀ e, ι (eval σ z (mon e)) =
      monoEval e.val (Function.update (fun j => (A.right.r j : ℂ)) i 1) :=
    fun e => (hma e).trans (congrArg _ (update_left_eq_right A))
  refine arcGate_basic ι pc ν c D A hpc hqc hmon hdeg (Or.inr ⟨hνa, hN⟩)
    (small_of_bill ι hw hν hνa d (fun a => (hmon a).mul (p.aground.pow _)) Hmon Hp hβp hdeg hz
      A.left hra hma)
    (small_of_bill ι hw hν hνa d (fun a => (hmon a).mul (q.aground.pow _)) Hmon Hq hβq hdeg hz
      A.right hrb hmb) hζ hra hrb hma
    (fun s => ?_) (fun s => ?_)
  · rw [eval_sheetRoot_eq_branchRoot ι hw hν hνa hζn
      (fun a => (hmon a).mul (p.aground.pow _)) (bill_sheetBase hw d Hmon Hp hβp) hz s,
      map_eval_sheetArg (r := fun j => (A.left.r j : ℂ)) ι hpc.absolute_root hpc.marked hdeg
        hra hma s, hζ]
    rfl
  · rw [eval_sheetRoot_eq_branchRoot ι hw hν hνa hζn
      (fun a => (hmon a).mul (q.aground.pow _)) (bill_sheetBase hw d Hmon Hq hβq) hz s,
      map_eval_sheetArg (r := fun j => (A.right.r j : ℂ)) ι hqc.absolute_root hqc.marked hdeg
        hrb hmb s, hζ, A.gen]
    rfl

end Tame

/-! ### The two terminal steps at `t = θ` -/

section Pair

variable {S : Polylogarithm.Shape} {n : ℕ} [NeZero n] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  (p : Matrix.GeneralLinearGroup S.Wire (ZMod n) →* Perm Λ) (ν : AbsoluteValue ℂ ℝ)
  {i : S.Q} {x z : S.Q → ℂˣ} (c c' : S.Code) (D E : ℕ)
  (A A' : Route n i x z) (B : Route n i z z) (b : Endpoint n z)

omit [NeZero n] in
/-- Products of the jet rescalings. -/
theorem modeScale_mul (a a' : ℂ) : modeScale D a * modeScale D a' = modeScale D (a * a') := by
  simp only [modeScale, Matrix.diagonal_mul_diagonal, mul_pow]

omit [NeZero n] in
/-- The trivial jet rescaling. -/
theorem modeScale_one : modeScale D (1 : ℂ) = 1 := by
  simp [modeScale]

/-- **The pair of terminal steps with matching markings.** When the auxiliary routes `A'`
and `B` start and end at the reference endpoints of `A` and meet at `b`, the composite of
`TerminalFrames` is the product of the two steps in common stationary coordinates. -/
theorem pair_eq_basic (h1 : A'.left = A.left) (h2 : A'.right = b) (h3 : B.left = b)
    (h4 : B.right = A.right) :
    TerminalFrames.pair p c D c' E A A' B b ν =
      Route.basic (extend p D) ν c' E B * keep E (Route.basic p ν c D A') := by
  simp only [TerminalFrames.pair, Route.port, h1, h2, h3, h4, extra, same, map_one, one_mul,
    mul_one, inv_one]

/-- **The evaluated terminal steps at `t = θ`.** If the first step `T₁` (cutoff `D`, code
`c`) agrees with `Route.basic` along `A'` up to the jet rescaling `diag((x_i)^k)` at its first
end, and the second step `T₂` (fresh cutoff `E`, code `c'`, labels `Fin D × Λ`) agrees with
`Route.basic` along `B` (both of its ends have `z_i = 1`), then the composite `T₂ (1 ⊗ T₁)`
is the cancelled first step `keep E (Route.basic A)` followed by the residual rescaling
`diag((x_i)^{-k})` on the first modes. The two mode registers stay separate. -/
theorem evaluated_pair (hv : Radicals.Tame n ν) (hx : Small ν c i x) (hz : Small ν c i z)
    (hz' : Small ν c' i z) (h1 : A'.left = A.left) (h2 : A'.right = b) (h3 : B.left = b)
    (h4 : B.right = A.right) {T₁ : Matrix (Fin D × Λ) (Fin D × Λ) ℂ}
    {T₂ : Matrix (Fin E × Fin D × Λ) (Fin E × Fin D × Λ) ℂ}
    (hT₁ : T₁ * (modeScale D (x i : ℂ) ⊗ₖ (1 : Matrix Λ Λ ℂ)) =
      (Route.basic p ν c D A' : Matrix (Fin D × Λ) (Fin D × Λ) ℂ))
    (hT₂ : T₂ = (Route.basic (extend p D) ν c' E B :
      Matrix (Fin E × Fin D × Λ) (Fin E × Fin D × Λ) ℂ)) :
    T₂ * ((1 : Matrix (Fin E) (Fin E) ℂ) ⊗ₖ T₁) =
      (keep E (Route.basic p ν c D A) : Matrix (Fin E × Fin D × Λ) (Fin E × Fin D × Λ) ℂ) *
        ((1 : Matrix (Fin E) (Fin E) ℂ) ⊗ₖ
          (modeScale D (x i : ℂ)⁻¹ ⊗ₖ (1 : Matrix Λ Λ ℂ))) := by
  have hT : T₁ = (Route.basic p ν c D A' : Matrix (Fin D × Λ) (Fin D × Λ) ℂ) *
      (modeScale D (x i : ℂ)⁻¹ ⊗ₖ (1 : Matrix Λ Λ ℂ)) := by
    rw [← hT₁, mul_assoc, ← Matrix.mul_kronecker_mul, modeScale_mul,
      mul_inv_cancel₀ (x i).ne_zero, modeScale_one, mul_one, Matrix.one_kronecker_one, mul_one]
  have hc := TerminalFrames.cancel p c D c' E A A' B b hv hx hz hz'
  rw [pair_eq_basic p ν c c' D E A A' B b h1 h2 h3 h4] at hc
  have hk : (1 : Matrix (Fin E) (Fin E) ℂ) ⊗ₖ
      (Route.basic p ν c D A' : Matrix (Fin D × Λ) (Fin D × Λ) ℂ) =
      (keep E (Route.basic p ν c D A') : Matrix (Fin E × Fin D × Λ) (Fin E × Fin D × Λ) ℂ) :=
    rfl
  rw [hT, hT₂, ← one_mul (1 : Matrix (Fin E) (Fin E) ℂ), Matrix.mul_kronecker_mul, ← mul_assoc,
    one_mul, hk, ← Units.val_mul, hc]

end Pair

/-! ### The collected expansion at the receiver -/

section Collected

open LocalWeights LocalWeights.UltrametricAbsoluteValue LocalTaylor

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {D E : ℕ}

omit [DecidableEq Λ] in
/-- The pinned order of the tensor factors is multiplicative. -/
theorem slots_mul (M M' : Matrix (Fin E × Fin D × Λ) (Fin E × Fin D × Λ) ℂ) :
    TerminalFrames.slots D E (M * M') =
      TerminalFrames.slots D E M * TerminalFrames.slots D E M' := by
  change (M * M').submatrix TerminalFrames.order TerminalFrames.order =
    M.submatrix TerminalFrames.order TerminalFrames.order *
      M'.submatrix TerminalFrames.order TerminalFrames.order
  rw [Matrix.submatrix_mul_equiv]

omit [Fintype Λ] in
/-- An operation on the first modes alone, in the pinned order. -/
theorem slots_modes (U : Matrix (Fin D) (Fin D) ℂ) :
    TerminalFrames.slots D E ((1 : Matrix (Fin E) (Fin E) ℂ) ⊗ₖ (U ⊗ₖ (1 : Matrix Λ Λ ℂ))) =
      (1 : Matrix Λ Λ ℂ) ⊗ₖ ((1 : Matrix (Fin E) (Fin E) ℂ) ⊗ₖ U) := by
  ext ⟨l, k, d⟩ ⟨l', k', d'⟩
  simp only [TerminalFrames.slots, Matrix.submatrix_apply, Matrix.kronecker_apply]
  ring

variable [UltrametricAbsoluteValue ℂ]

/-- A collected expansion stays collected after an integral operation on the modes on the
right. -/
theorem collected_mul_modes {X Γ Z : Type} [DecidableEq X] [Fintype X] [Group Γ] [Fintype Γ]
    [Fintype Z] {ρ : Γ →* Perm X} {M : Matrix (X × Z) (X × Z) ℂ} (hM : Collected ρ M)
    {U : Matrix Z Z ℂ} (hU : EntrywiseNormBound U 1) :
    Collected ρ (M * ((1 : Matrix X X ℂ) ⊗ₖ U)) := by
  obtain ⟨B, rfl, hB⟩ := hM
  refine ⟨fun g => B g * U, ?_, fun g => by simpa using (hB g).mul hU⟩
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Matrix.mul_kronecker_mul, mul_one]

/-- A collected expansion stays collected after an integral operation on the modes on the
left. -/
theorem collected_modes_mul {X Γ Z : Type} [DecidableEq X] [Fintype X] [Group Γ] [Fintype Γ]
    [Fintype Z] {ρ : Γ →* Perm X} {M : Matrix (X × Z) (X × Z) ℂ} (hM : Collected ρ M)
    {U : Matrix Z Z ℂ} (hU : EntrywiseNormBound U 1) :
    Collected ρ (((1 : Matrix X X ℂ) ⊗ₖ U) * M) := by
  obtain ⟨B, rfl, hB⟩ := hM
  refine ⟨fun g => U * B g, ?_, fun g => by simpa using hU.mul (hB g)⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Matrix.mul_kronecker_mul, one_mul]

omit [Fintype Λ] [DecidableEq Λ] in
/-- The jet rescaling by a unit of `ν` is integral. -/
theorem entrywise_modeScale {a : ℂ} (ha : ν a = 1) :
    EntrywiseNormBound ((1 : Matrix (Fin E) (Fin E) ℂ) ⊗ₖ modeScale D a) 1 := by
  unfold modeScale
  simpa using (EntrywiseNormBound.one (F := ℂ) (X := Fin E)).kronecker
    (EntrywiseNormBound.diagonal (fun k : Fin D => a ^ (k : ℕ)) zero_le_one
      (fun k => by rw [map_pow, ha, one_pow]))

variable {S : Polylogarithm.Shape} {k : ℕ}
  (p : Matrix.GeneralLinearGroup S.Wire (ZMod (2 ^ k)) →* Perm Λ)
  {i : S.Q} {x z : S.Q → ℂˣ} (c c' : S.Code)
  (A A' : Route (2 ^ k) i x z) (B : Route (2 ^ k) i z z) (b : Endpoint (2 ^ k) z)

open scoped Classical in
/-- **The evaluated terminal steps have a collected expansion** at the receiver (`ν 2 = 1`,
`x_i = 2`, `z_i = 1`): the composite `T₂ (1 ⊗ T₁)` of the evaluated steps and its inverse are
`Collected` over the returns of the first code. This is `TerminalFrames.expansion` for the
cancelled step, followed by the residual rescaling `diag(2^{-k})` on the first modes, which is
integral and has integral inverse because `ν 2 = 1`. -/
theorem collected_evaluated_pair (h₂ : ν (2 : ℂ) = 1) (hx : Small ν c i x)
    (hz : Small ν c i z) (hz' : Small ν c' i z) (ha : (x i : ℂ) = 2) (hb : (z i : ℂ) = 1)
    (h1 : A'.left = A.left) (h2 : A'.right = b) (h3 : B.left = b) (h4 : B.right = A.right)
    {T₁ : Matrix (Fin D × Λ) (Fin D × Λ) ℂ}
    {T₂ : Matrix (Fin E × Fin D × Λ) (Fin E × Fin D × Λ) ℂ}
    (hT₁ : T₁ * (modeScale D (x i : ℂ) ⊗ₖ (1 : Matrix Λ Λ ℂ)) =
      (Route.basic p ν c D A' : Matrix (Fin D × Λ) (Fin D × Λ) ℂ))
    (hT₂ : T₂ = (Route.basic (extend p D) ν c' E B :
      Matrix (Fin E × Fin D × Λ) (Fin E × Fin D × Λ) ℂ)) :
    Collected (IntegralFrames.action p c i)
        (TerminalFrames.slots D E (T₂ * ((1 : Matrix (Fin E) (Fin E) ℂ) ⊗ₖ T₁))) ∧
      Collected (IntegralFrames.action p c i)
        (TerminalFrames.slots D E (T₂ * ((1 : Matrix (Fin E) (Fin E) ℂ) ⊗ₖ T₁))⁻¹) := by
  have hv : Radicals.Tame (2 ^ k) ν := Or.inr ⟨ultrametric, IntegralFrames.tame k h₂⟩
  have hE := TerminalFrames.expansion p c D c' E A A' B b h₂ hx hz hz'
    (by rw [ha]) (by rw [hb])
  have hc := TerminalFrames.cancel p c D c' E A A' B b hv hx hz hz'
  rw [hc] at hE
  have hM := evaluated_pair p ν c c' D E A A' B b hv hx hz hz' h1 h2 h3 h4 hT₁ hT₂
  rw [ha] at hM
  set g := keep E (Route.basic p ν c D A)
  have hinv : (T₂ * ((1 : Matrix (Fin E) (Fin E) ℂ) ⊗ₖ T₁))⁻¹ =
      ((1 : Matrix (Fin E) (Fin E) ℂ) ⊗ₖ (modeScale D (2 : ℂ) ⊗ₖ (1 : Matrix Λ Λ ℂ))) *
        (g⁻¹ : Matrix.GeneralLinearGroup (Fin E × Fin D × Λ) ℂ) := by
    have hS : ((1 : Matrix (Fin E) (Fin E) ℂ) ⊗ₖ
        (modeScale D (2 : ℂ)⁻¹ ⊗ₖ (1 : Matrix Λ Λ ℂ))) *
        ((1 : Matrix (Fin E) (Fin E) ℂ) ⊗ₖ (modeScale D (2 : ℂ) ⊗ₖ (1 : Matrix Λ Λ ℂ))) = 1 := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, modeScale_mul,
        inv_mul_cancel₀ two_ne_zero, modeScale_one, one_mul, one_mul, Matrix.one_kronecker_one,
        Matrix.one_kronecker_one]
    rw [hM]
    refine Matrix.inv_eq_right_inv ?_
    rw [mul_assoc, ← mul_assoc _ _ (Units.val g⁻¹), hS, one_mul, ← Units.val_mul,
      mul_inv_cancel, Units.val_one]
  have h2' : ν (2 : ℂ)⁻¹ = 1 := by rw [map_inv₀, h₂, inv_one]
  constructor
  · rw [hM, slots_mul, slots_modes]
    exact collected_mul_modes hE.1 (entrywise_modeScale h2')
  · rw [hinv, slots_mul, slots_modes]
    exact collected_modes_mul hE.2 (entrywise_modeScale h₂)

end Collected

end

end SectionConjecture.LogBound.ArcGates
