import SectionConjecture.LogBound.ArcGates.Centre
import SectionConjecture.LogBound.ScalarGates.Ramp

/-!
# The arc frame at a centre and its expansion

[S] eq:frames-ramp (l.9568–9577) with the moving coordinate `w₀` of the arc gates
(`pocode.tex` §18.6, l.20–21 and 336–343): `F(w₀) = (∏_m W_m) F_tr(w₀)` with
`F_tr = z^{[T]}`, `z = w₀^{1/N}`. The extra monomials have positive degree in `w₀`, so at a
centre `α` the marked root of a monomial `m` is its `w₀`-free part `mon m` times `z^{deg m}`.
Unlike the ramp gate (`ScalarGates/RampGate.lean`), the centres are values, so the frame is
taken at `w₀ = α(1+y)` with the displacement `y` (`Centre.lean`), `z = c (1+y)^{1/N}` with
`c^N = α`, and expanded in `y` (`Expand.lean`).

* `arcRoot`, `arcFrame`, `arcFrameInv` with `arcFrame_mul_inv`, `arcFrameInv_mul`.
* `arcPhi`, `arcPsi`: the expansions in `y`, inverse to each other (`arcPhi_mul_arcPsi`,
  `arcPsi_mul_arcPhi`), as `ScalarGates.taylorGate_trans` needs.
* `quote_charMatrix_unit`: `z^{[T]}` for any `z` whose powers below `N` have a common offset.
* `quote_arcFrame`, `quote_arcFrameInv`: if the `w₀`-free parts `mon m` and the root `c` have
  offsets with `offset(mon m) + deg m · (offset(c) + 𝟙_{v|∞}/N) ≤ rootCost v N d` (the rule
  of `quote_charMatrix_sheetRoot`), the frame and its inverse have the same slopes, no pole and
  offset `frameCost + zCost + transCost`.
* `quote_arcPhi`, `quote_arcPsi`: the first `D` coefficients of the expansions, with the slope at
  `y` adding `h_y · D` to the offset.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ArcGates

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith Real
open OAI.NumberTheory.Transcendence.PadicSchanuel
open ScalarGates
open Equiv (Perm)

variable {L K : Type} [Fintype L] [Field K] [CharZero K] {N : ℕ} [NeZero N]
  {A Λ : Type} [Fintype A] [DecidableEq A] [Fintype Λ] [DecidableEq Λ]

/-! ### Entries without negative exponents -/

omit [Fintype L] [CharZero K] [Fintype A] [DecidableEq A] in
theorem charMatrix_mem {J M : Type} [Fintype J] [DecidableEq J] [Fintype M]
    [DecidableEq M] {I : Type} (ζ : K) (P : (J → ZMod N) → Perm M)
    {w : J → Puiseux I K} (hw : ∀ k, w k ∈ agroundRing I K) (x y : M) :
    charMatrix ζ P w x y ∈ agroundRing I K := by
  unfold charMatrix
  rw [Matrix.sum_apply]
  refine Subring.sum_mem _ fun j _ => ?_
  rw [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  exact Subring.mul_mem _ (Subring.prod_mem _ fun k _ => Subring.pow_mem _ (hw k) _)
    (algebraMap_mem_agroundRing _)

omit [Fintype L] [CharZero K] [NeZero N] [Fintype A] [DecidableEq A] [DecidableEq Λ] in
theorem mul_mem_agroundRing {I : Type} {M M' : Matrix Λ Λ (Puiseux I K)}
    (hM : ∀ x y, M x y ∈ agroundRing I K) (hM' : ∀ x y, M' x y ∈ agroundRing I K) (x y : Λ) :
    (M * M') x y ∈ agroundRing I K := by
  rw [Matrix.mul_apply]
  exact Subring.sum_mem _ fun k _ => Subring.mul_mem _ (hM x k) (hM' k y)

omit [Fintype L] [NeZero N] [Fintype A] [DecidableEq A] in
theorem sheetRoot_zpow_mem {I : Type} [Fintype I] (ζ : K) (f : A → Puiseux I K)
    (s : A × ZMod N) (j : ℤ) :
    ((sheetRoot N ζ f s ^ j : (Puiseux I K)ˣ) : Puiseux I K) ∈ agroundRing I K :=
  radical_aground N _ j

/-! ### The frame -/

/-- The marked root `m^{1/N}` of the monomial `a` at `w₀ = α(1+y)`, where `c^N = α`: its
`w₀`-free part times `z^{deg a}`. -/
def arcRoot (N : ℕ) (c : (Puiseux L K)ˣ) (mon : A → Puiseux L K) (deg : A → ℕ) (a : A) :
    Puiseux (Option L) K :=
  lift (mon a) * (zAt N c : Puiseux (Option L) K) ^ deg a

/-- `F = (∏_m W_m) F_tr` at `w₀ = α(1+y)`. -/
def arcFrame (ζ : K) (P : (A × ZMod N → ZMod N) → Perm Λ) (T : (Unit → ZMod N) → Perm Λ)
    (c : (Puiseux L K)ˣ) (mon : A → Puiseux L K) (deg : A → ℕ) :
    Matrix Λ Λ (Puiseux (Option L) K) :=
  monomialFrame ζ P (arcRoot N c mon deg) *
    charMatrix ζ T (fun _ => (zAt N c : Puiseux (Option L) K))

/-- `F⁻¹ = F_tr⁻¹ (∏_m W_m)⁻¹` at `w₀ = α(1+y)`. -/
def arcFrameInv (ζ : K) (P : (A × ZMod N → ZMod N) → Perm Λ) (T : (Unit → ZMod N) → Perm Λ)
    (c : (Puiseux L K)ˣ) (mon : A → Puiseux L K) (deg : A → ℕ) :
    Matrix Λ Λ (Puiseux (Option L) K) :=
  charMatrix ζ T (fun _ => (↑(zAt N c)⁻¹ : Puiseux (Option L) K)) *
    monomialFrameInv ζ P (arcRoot N c mon deg)

section Algebra

variable {ζ : K} (hζ : IsPrimitiveRoot ζ N)
  {P : (A × ZMod N → ZMod N) → Perm Λ} (hP : ∀ d d', P (d + d') = P d * P d')
  {T : (Unit → ZMod N) → Perm Λ} (hT : ∀ d d', T (d + d') = T d * T d')
include hζ hP hT

theorem arcFrame_mul_inv (c : (Puiseux L K)ˣ) (mon : A → Puiseux L K) (deg : A → ℕ) :
    arcFrame ζ P T c mon deg * arcFrameInv ζ P T c mon deg = 1 := by
  have h1 := charMatrix_mul_inv hζ hT (fun _ : Unit => zAt N c)
  rw [arcFrame, arcFrameInv, Matrix.mul_assoc, ← Matrix.mul_assoc (charMatrix _ _ _), h1,
    Matrix.one_mul, monomialFrame_mul_inv hζ hP]

theorem arcFrameInv_mul (c : (Puiseux L K)ˣ) (mon : A → Puiseux L K) (deg : A → ℕ) :
    arcFrameInv ζ P T c mon deg * arcFrame ζ P T c mon deg = 1 := by
  have h1 := charMatrix_inv_mul hζ hT (fun _ : Unit => zAt N c)
  rw [arcFrame, arcFrameInv, Matrix.mul_assoc, ← Matrix.mul_assoc (monomialFrameInv _ _ _),
    monomialFrameInv_mul hζ hP, Matrix.one_mul, h1]

end Algebra

section Entries

variable (ζ : K) (P : (A × ZMod N → ZMod N) → Perm Λ) (T : (Unit → ZMod N) → Perm Λ)
  {c : (Puiseux L K)ˣ} (hc : Aground (c : Puiseux L K))
  (hc' : Aground ((c⁻¹ : (Puiseux L K)ˣ) : Puiseux L K)) (mon : A → Puiseux L K) (deg : A → ℕ)

include hc in
theorem arcFrame_mem (x y : Λ) : arcFrame ζ P T c mon deg x y ∈ agroundRing (Option L) K := by
  refine mul_mem_agroundRing (fun x y => charMatrix_mem ζ P (fun s => ?_) x y)
    (fun x y => charMatrix_mem ζ T (fun _ => by simpa using zAt_pow_mem N hc 1) x y) x y
  simpa using sheetRoot_zpow_mem ζ (arcRoot N c mon deg) s 1

include hc' in
theorem arcFrameInv_mem (x y : Λ) :
    arcFrameInv ζ P T c mon deg x y ∈ agroundRing (Option L) K := by
  refine mul_mem_agroundRing
    (fun x y => charMatrix_mem ζ T (fun _ => by simpa using zAt_inv_pow_mem N hc' 1) x y)
    (fun x y => charMatrix_mem ζ P (fun s => ?_) x y) x y
  simpa using sheetRoot_zpow_mem ζ (arcRoot N c mon deg) s (-1)

end Entries

/-! ### The expansions -/

/-- The expansion of the frame at `w₀ = α(1+y)` in powers of `y`. -/
def arcPhi (ζ : K) (P : (A × ZMod N → ZMod N) → Perm Λ) (T : (Unit → ZMod N) → Perm Λ)
    (c : (Puiseux L K)ˣ) (mon : A → Puiseux L K) (deg : A → ℕ) :
    Matrix Λ Λ (PowerSeries (Puiseux L K)) :=
  (arcFrame ζ P T c mon deg).map yExpand

/-- The expansion of the inverse frame at `w₀ = α(1+x)` in powers of `x`. -/
def arcPsi (ζ : K) (P : (A × ZMod N → ZMod N) → Perm Λ) (T : (Unit → ZMod N) → Perm Λ)
    (c : (Puiseux L K)ˣ) (mon : A → Puiseux L K) (deg : A → ℕ) :
    Matrix Λ Λ (PowerSeries (Puiseux L K)) :=
  (arcFrameInv ζ P T c mon deg).map yExpand

section Algebra

variable {ζ : K} (hζ : IsPrimitiveRoot ζ N)
  {P : (A × ZMod N → ZMod N) → Perm Λ} (hP : ∀ d d', P (d + d') = P d * P d')
  {T : (Unit → ZMod N) → Perm Λ} (hT : ∀ d d', T (d + d') = T d * T d')
  {c : (Puiseux L K)ˣ} (hc : Aground (c : Puiseux L K))
  (hc' : Aground ((c⁻¹ : (Puiseux L K)ˣ) : Puiseux L K)) (mon : A → Puiseux L K) (deg : A → ℕ)
include hζ hP hT hc hc'

theorem arcPhi_mul_arcPsi : arcPhi ζ P T c mon deg * arcPsi ζ P T c mon deg = 1 :=
  map_yExpand_mul_eq_one (fun x y => yNonneg_of_mem (arcFrame_mem ζ P T hc mon deg x y))
    (fun x y => yNonneg_of_mem (arcFrameInv_mem ζ P T hc' mon deg x y))
    (arcFrame_mul_inv hζ hP hT c mon deg)

theorem arcPsi_mul_arcPhi : arcPsi ζ P T c mon deg * arcPhi ζ P T c mon deg = 1 :=
  map_yExpand_mul_eq_one (fun x y => yNonneg_of_mem (arcFrameInv_mem ζ P T hc' mon deg x y))
    (fun x y => yNonneg_of_mem (arcFrame_mem ζ P T hc mon deg x y))
    (arcFrameInv_mul hζ hP hT c mon deg)

end Algebra

/-! ### Costs -/

/-- The offset of the powers `z^n`, `n < N`, of the moving root, for a root `c` of offset `b`. -/
def zCost (v : Option Nat.Primes) (N : ℕ) (b : ℝ) : ℝ :=
  N * max 0 (b + infinity v / N)

theorem zCost_nonneg (v : Option Nat.Primes) (N : ℕ) (b : ℝ) : 0 ≤ zCost v N b :=
  mul_nonneg (Nat.cast_nonneg N) (le_max_left _ _)

theorem le_zCost (v : Option Nat.Primes) {N n : ℕ} (hn : n < N) (b : ℝ) :
    n * (b + infinity v / N) ≤ zCost v N b := by
  rw [zCost]
  have h1 : (n : ℝ) ≤ N := by exact_mod_cast hn.le
  calc (n : ℝ) * (b + infinity v / N) ≤ n * max 0 (b + infinity v / N) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg n)
    _ ≤ N * max 0 (b + infinity v / N) :=
        mul_le_mul_of_nonneg_right h1 (le_max_left _ _)

omit [Fintype L] [Fintype A] [DecidableEq A] in
/-- `z^{[T]}` for any `z` whose powers below `N` have a common offset `B`. -/
theorem quote_charMatrix_unit {I : Type} [Fintype I] {e : I → ℕ+} {v : Option Nat.Primes}
    {σ : K →+* completedAt v} {h : I → ℝ} {ζ : K} (hζ : IsPrimitiveRoot ζ N)
    (T : (Unit → ZMod N) → Perm Λ) {z : Puiseux I K} {B : ℝ}
    (hz : ∀ n < N, Bill e v σ h 0 B (z ^ n)) :
    Quote e v σ h 0 (B + transCost v N) (charMatrix ζ T (fun _ => z)) := by
  unfold charMatrix
  have hterm : ∀ j : Unit → ZMod N, Quote e v σ h 0 (B + projCost v N Unit)
      ((∏ u, z ^ (j u).val) • (projector ζ T j).map (algebraMap K (Puiseux I K))) := by
    intro j
    rw [Fintype.prod_unique, map_algebraMap_eq_map_C]
    simpa using (hz _ (ZMod.val_lt (j default))).smul (quote_projector σ hζ T j)
  refine quote_sum (p := fun _ => B + projCost v N Unit) (fun j _ => hterm j) (fun hv => ?_)
    (fun hv j _ => ?_)
  · subst v
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, transCost, infinity_none, one_mul,
      ← add_assoc, exp_add (B + projCost none N Unit), mul_comm]
    refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (exp_pos _).le
    rw [Fintype.card_fun, ZMod.card, Fintype.card_unit, pow_one,
      exp_log (by exact_mod_cast NeZero.pos N)]
  · simp [transCost, infinity, hv]

omit [Fintype L] [CharZero K] [NeZero N] [Fintype A] [DecidableEq A] [Fintype Λ]
  [DecidableEq Λ] in
theorem aground_of_bill {I : Type} [Fintype I] {e' : I → ℕ+} {v : Option Nat.Primes}
    {σ : K →+* completedAt v} {h' : I → ℝ} {b : ℝ} {f : Puiseux I K}
    (H : Bill e' v σ h' 0 b f) : Aground f := fun i hi => by
  simpa using pole_iff.mp H.pole () () i hi

section Roots

variable {e : Option L → ℕ+} {v : Option Nat.Primes} {σ : K →+* completedAt v}
  {h : Option L → ℝ} {c : (Puiseux L K)ˣ} {mon : A → Puiseux L K} {deg : A → ℕ}
  {β : A → ℝ} {bc : ℝ}

omit [NeZero N] [DecidableEq A] [Fintype A] in
theorem based_arcRoot (hmon : ∀ a, Based (mon a)) (hca : Aground (c : Puiseux L K)) (a : A) :
    Based (arcRoot N c mon deg a) := by
  refine Based.mul ?_ (zAt_pow_mem N hca (deg a))
  intro i hi
  rw [lift, support_rename] at hi
  obtain ⟨j, hj, rfl⟩ := hi
  have := hmon a j hj
  exact lt_of_le_of_ne ((pad_nonneg _ j).mpr this.le)
    (fun h0 => this.ne ((pad_injective (someEmb L)) (h0.symm.trans (map_zero _).symm)).symm)

omit [DecidableEq A] [Fintype A] in
theorem bill_arcRoot (d : ℕ)
    (Hmon : ∀ a, Bill (fun j => e (some j)) v σ (fun j => h (some j)) 0 (β a) (mon a))
    (Hc : Bill (fun j => e (some j)) v σ (fun j => h (some j)) 0 bc (c : Puiseux L K))
    (hβ : ∀ a, β a + deg a * (bc + infinity v / N) ≤ rootCost v N d)
    (hy : 10 * wild v N ≤ h none / (e none : ℕ)) (a : A) :
    Bill e v σ h 0 (rootCost v N d) (arcRoot N c mon deg a) := by
  have H := (bill_lift (Hmon a)).mul (bill_zAt_pow hy Hc (deg a))
  rw [withY_zero, zero_add] at H
  exact H.mono_b (hβ a)

end Roots

section Cost

variable {e : Option L → ℕ+} {v : Option Nat.Primes} {σ : K →+* completedAt v}
  {h : Option L → ℝ} {ζ : K} (hζ : IsPrimitiveRoot ζ N) {P : (A × ZMod N → ZMod N) → Perm Λ}
  (d : ℕ) (hdiff : ∀ χ, projector ζ P χ ≠ 0 →
    ∀ a, Radicals.cyclicDifference^[d] (fun b => χ (a, b)) = 0)
  (T : (Unit → ZMod N) → Perm Λ) {c : (Puiseux L K)ˣ} {mon : A → Puiseux L K} {deg : A → ℕ}
  (hmon : ∀ a, Based (mon a)) {β : A → ℝ} {bc : ℝ}
  (Hmon : ∀ a, Bill (fun j => e (some j)) v σ (fun j => h (some j)) 0 (β a) (mon a))
  (Hc : Bill (fun j => e (some j)) v σ (fun j => h (some j)) 0 bc (c : Puiseux L K))
  (hβ : ∀ a, β a + deg a * (bc + infinity v / N) ≤ rootCost v N d)
  (hy : 10 * wild v N ≤ h none / (e none : ℕ))
include hζ hdiff hmon Hmon Hc hβ hy

theorem quote_monomialFrame_arc (sgn : ℤ) (hs : sgn = 1 ∨ sgn = -1) :
    Quote e v σ h 0 (frameCost v N A)
      (charMatrix ζ P (fun s => (((sheetRoot N ζ (arcRoot N c mon deg) s) ^ sgn :
        (Puiseux (Option L) K)ˣ) : Puiseux (Option L) K))) :=
  quote_charMatrix_sheetRoot hζ d hdiff (based_arcRoot hmon (aground_of_bill Hc))
    (bill_arcRoot d Hmon Hc hβ hy) sgn hs

/-- The cost of the frame at the place `v`. -/
theorem quote_arcFrame :
    Quote e v σ h 0 (frameCost v N A + (zCost v N bc + transCost v N))
      (arcFrame ζ P T c mon deg) := by
  have H1 : Quote e v σ h 0 (frameCost v N A) (monomialFrame ζ P (arcRoot N c mon deg)) := by
    unfold monomialFrame
    simpa only [zpow_one] using
      quote_monomialFrame_arc hζ d hdiff hmon Hmon Hc hβ hy 1 (Or.inl rfl)
  have H2 := quote_charMatrix_unit (e := e) (σ := σ) (h := h) hζ T
    (z := (zAt N c : Puiseux (Option L) K)) (B := zCost v N bc)
    (fun n hn => (bill_zAt_pow hy Hc n).mono_b (le_zCost v hn bc))
  have H := H1.mul H2
  rwa [zero_add] at H

/-- The cost of the inverse frame at the place `v`. -/
theorem quote_arcFrameInv {bc' : ℝ}
    (Hc' : Bill (fun j => e (some j)) v σ (fun j => h (some j)) 0 bc'
      ((c⁻¹ : (Puiseux L K)ˣ) : Puiseux L K)) :
    Quote e v σ h 0 ((zCost v N bc' + transCost v N) + frameCost v N A)
      (arcFrameInv ζ P T c mon deg) := by
  have H1 : Quote e v σ h 0 (frameCost v N A) (monomialFrameInv ζ P (arcRoot N c mon deg)) := by
    unfold monomialFrameInv
    simpa only [zpow_neg, zpow_one] using
      quote_monomialFrame_arc hζ d hdiff hmon Hmon Hc hβ hy (-1) (Or.inr rfl)
  have H2 := quote_charMatrix_unit (e := e) (σ := σ) (h := h) hζ T
    (z := (↑(zAt N c)⁻¹ : Puiseux (Option L) K)) (B := zCost v N bc')
    (fun n hn => (bill_zAt_inv_pow hy Hc' n).mono_b (le_zCost v hn bc'))
  have H := H2.mul H1
  rwa [zero_add] at H

/-- The first `D` coefficients of the expansion of the frame. -/
theorem quote_arcPhi (hh : 0 ≤ h none) {D k : ℕ} (hk : k < D) :
    Quote (fun j => e (some j)) v σ (fun j => h (some j)) 0
      (frameCost v N A + (zCost v N bc + transCost v N) + h none / (e none : ℕ) * D)
      ((arcPhi ζ P T c mon deg).map (PowerSeries.coeff k)) := by
  have H := quote_yExpand_lt (quote_arcFrame hζ d hdiff T hmon Hmon Hc hβ hy) hh hk
  simp only [Pi.zero_apply, Int.cast_zero, add_zero] at H
  exact H

/-- The first `D` coefficients of the expansion of the inverse frame. -/
theorem quote_arcPsi {bc' : ℝ}
    (Hc' : Bill (fun j => e (some j)) v σ (fun j => h (some j)) 0 bc'
      ((c⁻¹ : (Puiseux L K)ˣ) : Puiseux L K)) (hh : 0 ≤ h none) {D k : ℕ} (hk : k < D) :
    Quote (fun j => e (some j)) v σ (fun j => h (some j)) 0
      ((zCost v N bc' + transCost v N) + frameCost v N A + h none / (e none : ℕ) * D)
      ((arcPsi ζ P T c mon deg).map (PowerSeries.coeff k)) := by
  have H := quote_yExpand_lt (quote_arcFrameInv hζ d hdiff T hmon Hmon Hc hβ hy Hc') hh hk
  simp only [Pi.zero_apply, Int.cast_zero, add_zero] at H
  exact H

end Cost

end

end SectionConjecture.LogBound.ArcGates
