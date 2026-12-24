import SectionConjecture.LogBound.ArcGates.Frame
import SectionConjecture.LogBound.ScalarGates.Taylor

/-!
# The arc gate between two centres

[S] eq:energy-gate and eq:energy-reexpand (l.9244–9267) for the arc frame of `Frame.lean`.
A centre is a unit `c` with nonnegative exponents (and so is `c⁻¹`), the value of `w₀` being
`c^N` (`ArcCentre`). The gate `T_{pq} = U_q U_p⁻¹` (`arcGate`) is helper-2's `centreGate` with
the expansion of `F` at `c_q^N (1+y)` and that of `F⁻¹` at `c_p^N (1+x)`.

* `arcGate_trans`: `T_{qr} T_{pq} = T_{pr}` for one fixed frame (code `P`, `mon`, `deg` and mode
  register `Λ`), and `arcGate_inv`: the gate back is the inverse.
* `quote_arcGate`: at every place, the gate has the slopes `h` of the variables of `L`, no
  pole, and the offset `arcGateCost`: twice the frame offsets, `h_y · D` from each expansion
  (with `h_y ≥ 10 · wild v N`, so `O(D)` at infinity, `O(D log N)` at the dyadic place and `0` at
  the other finite places), and the powers below `D` of the ratio `s = (c_q / c_p)^N` and of
  `s - 1`.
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

/-- A centre of the arc gates: the value of `w₀` is `root ^ N`. -/
structure ArcCentre (L K : Type) [Field K] where
  root : (Puiseux L K)ˣ
  aground : Aground (root : Puiseux L K)
  aground_inv : Aground ((root⁻¹ : (Puiseux L K)ˣ) : Puiseux L K)

/-- The arc gate `T_{pq} = U_q U_p⁻¹`, with `D` modes, from `w₀ = c_p^N` to `w₀ = c_q^N`. -/
def arcGate (D : ℕ) (ζ : K) (P : (A × ZMod N → ZMod N) → Perm Λ)
    (T : (Unit → ZMod N) → Perm Λ) (mon : A → Puiseux L K) (deg : A → ℕ)
    (p q : ArcCentre L K) : Matrix (Λ × Fin D) (Λ × Fin D) (Puiseux L K) :=
  centreGate D (arcPhi ζ P T q.root mon deg) (arcPsi ζ P T p.root mon deg)
    (p.root ^ N) (q.root ^ N)

section Algebra

variable (D : ℕ) {ζ : K} (hζ : IsPrimitiveRoot ζ N)
  {P : (A × ZMod N → ZMod N) → Perm Λ} (hP : ∀ d d', P (d + d') = P d * P d')
  {T : (Unit → ZMod N) → Perm Λ} (hT : ∀ d d', T (d + d') = T d * T d')
  (mon : A → Puiseux L K) (deg : A → ℕ)
include hζ hP hT

/-- `T_{qr} T_{pq} = T_{pr}`. -/
theorem arcGate_trans (p q r : ArcCentre L K) :
    arcGate D ζ P T mon deg q r * arcGate D ζ P T mon deg p q = arcGate D ζ P T mon deg p r :=
  centreGate_trans D (arcPsi_mul_arcPhi hζ hP hT q.aground q.aground_inv mon deg) _ _ _

/-- The gate back is the inverse. -/
theorem arcGate_inv (p q : ArcCentre L K) :
    arcGate D ζ P T mon deg q p * arcGate D ζ P T mon deg p q = 1 :=
  centreGate_inv D (arcPhi_mul_arcPsi hζ hP hT p.aground p.aground_inv mon deg)
    (arcPsi_mul_arcPhi hζ hP hT q.aground q.aground_inv mon deg) _ _

end Algebra

/-! ### Cost -/

/-- The offset of `s - 1` for a ratio `s` of offset `b`. -/
def gapCost (v : Option Nat.Primes) (b : ℝ) : ℝ :=
  if v = none then log (exp b + 1) else max b 0

theorem gapCost_nonneg (v : Option Nat.Primes) (b : ℝ) : 0 ≤ gapCost v b := by
  unfold gapCost
  split_ifs
  · exact log_nonneg (by linarith [exp_pos b])
  · exact le_max_right _ _

/-- The offset of the arc gate: the two frames, `h_y · D` from each expansion, the powers of
the ratio of the centres and of its difference with `1`, and `O(D)` at infinity. -/
def arcGateCost (v : Option Nat.Primes) (N : ℕ) [NeZero N] (A : Type) [Fintype A] (D : ℕ)
    (hy bp' bq : ℝ) : ℝ :=
  (frameCost v N A + (zCost v N bq + transCost v N) + hy * D) +
    (D * gapCost v (N * (bq + bp')) + D * max (N * (bq + bp')) 0) +
    ((zCost v N bp' + transCost v N) + frameCost v N A + hy * D) + infinity v * (7 * D)

/-- The orders and slopes on `Option L`: the displacement `y` has root order `1` and slope
`hy`. -/
def yOrders (e : L → ℕ+) : Option L → ℕ+ := fun o => o.elim 1 e

/-- See `yOrders`. -/
def ySlopes (hy : ℝ) (h : L → ℝ) : Option L → ℝ := fun o => o.elim hy h

section Cost

variable {e : L → ℕ+} {v : Option Nat.Primes} {σ : K →+* completedAt v} {h : L → ℝ}

omit [CharZero K] [NeZero N] [Fintype A] [DecidableEq A] [Fintype Λ] [DecidableEq Λ] in
/-- The ratio `s = (c_q / c_p)^N` of the centres, its powers and those of `s - 1`. -/
theorem bill_ratio {p q : ArcCentre L K} {bp' bq : ℝ}
    (Hp' : Bill e v σ h 0 bp' ((p.root⁻¹ : (Puiseux L K)ˣ) : Puiseux L K))
    (Hq : Bill e v σ h 0 bq (q.root : Puiseux L K)) {D k : ℕ} (hk : k < D) :
    Bill e v σ h 0 (D * max (N * (bq + bp')) 0)
        (((q.root ^ N * (p.root ^ N)⁻¹ : (Puiseux L K)ˣ) : Puiseux L K) ^ k) ∧
      Bill e v σ h 0 (D * gapCost v (N * (bq + bp')))
        ((((q.root ^ N * (p.root ^ N)⁻¹ : (Puiseux L K)ˣ) : Puiseux L K) - 1) ^ k) := by
  have hkD : (k : ℝ) ≤ D := by exact_mod_cast hk.le
  have Hs : Bill e v σ h 0 (N * (bq + bp'))
      ((q.root ^ N * (p.root ^ N)⁻¹ : (Puiseux L K)ˣ) : Puiseux L K) := by
    have := (Hq.pow N).mul (Hp'.pow N)
    rw [smul_zero, add_zero, ← mul_add] at this
    simpa [← inv_pow, Units.val_pow_eq_pow_val] using this
  refine ⟨?_, ?_⟩
  · have := Hs.pow k
    rw [smul_zero] at this
    refine this.mono_b ?_
    calc (k : ℝ) * (N * (bq + bp')) ≤ k * max (N * (bq + bp')) 0 :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg k)
      _ ≤ D * max (N * (bq + bp')) 0 := mul_le_mul_of_nonneg_right hkD (le_max_right _ _)
  · have Hg : Bill e v σ h 0 (gapCost v (N * (bq + bp')))
        (((q.root ^ N * (p.root ^ N)⁻¹ : (Puiseux L K)ˣ) : Puiseux L K) - 1) := by
      rw [sub_eq_add_neg]
      refine Hs.add (bill_one (e := e) (v := v) (σ := σ) (h := h)).neg (fun hv => ?_)
        (fun hv => ?_)
      · simp only [gapCost, hv, ↓reduceIte, exp_zero]
        rw [exp_log (by linarith [exp_pos (N * (bq + bp'))])]
      · simp only [gapCost, hv, ↓reduceIte, le_refl]
    have := Hg.pow k
    rw [smul_zero] at this
    exact this.mono_b (mul_le_mul_of_nonneg_right hkD (gapCost_nonneg v _))

variable {ζ : K} (hζ : IsPrimitiveRoot ζ N) {P : (A × ZMod N → ZMod N) → Perm Λ}
  (d : ℕ) (hdiff : ∀ χ, projector ζ P χ ≠ 0 →
    ∀ a, Radicals.cyclicDifference^[d] (fun b => χ (a, b)) = 0)
  (T : (Unit → ZMod N) → Perm Λ) (D : ℕ) {mon : A → Puiseux L K} {deg : A → ℕ}
  (hmon : ∀ a, Based (mon a)) {β : A → ℝ} (Hmon : ∀ a, Bill e v σ h 0 (β a) (mon a))
  {hy : ℝ} (hyw : 10 * wild v N ≤ hy)
include hζ hdiff hmon Hmon hyw

/-- **The cost of the arc gate at the place `v`.** If the `w₀`-free parts of the marked roots
and the roots of both centres have offsets with
`offset(mon m) + deg m · (offset(c) + 𝟙_{v|∞}/N) ≤ rootCost v N d`, the gate has the slopes `h`,
no pole and the offset `arcGateCost` (with any slope `h_y ≥ 10 · wild v N` at the
displacement). -/
theorem quote_arcGate {p q : ArcCentre L K} {bp bp' bq : ℝ}
    (Hp : Bill e v σ h 0 bp (p.root : Puiseux L K))
    (Hp' : Bill e v σ h 0 bp' ((p.root⁻¹ : (Puiseux L K)ˣ) : Puiseux L K))
    (Hq : Bill e v σ h 0 bq (q.root : Puiseux L K))
    (hβp : ∀ a, β a + deg a * (bp + infinity v / N) ≤ rootCost v N d)
    (hβq : ∀ a, β a + deg a * (bq + infinity v / N) ≤ rootCost v N d) :
    Quote e v σ h 0 (arcGateCost v N A D hy bp' bq) (arcGate D ζ P T mon deg p q) := by
  have hy' : 10 * wild v N ≤ ySlopes hy h none / ((yOrders e none : ℕ+) : ℕ) := by
    simpa [ySlopes, yOrders] using hyw
  have hy0 : 0 ≤ ySlopes hy h none := (mul_nonneg (by norm_num) (wild_nonneg v N)).trans hyw
  have HΦ := fun k (hk : k < D) => quote_arcPhi (e := yOrders e) (h := ySlopes hy h) hζ d hdiff
    T hmon Hmon Hq hβq hy' hy0 hk
  have HΨ := fun k (hk : k < D) => quote_arcPsi (e := yOrders e) (h := ySlopes hy h) hζ d hdiff
    T hmon Hmon Hp hβp hy' Hp' hy0 hk
  have H := quote_taylorGate HΦ HΨ (fun k hk => (bill_ratio (N := N) Hp' Hq hk).2)
    (fun k hk => (bill_ratio (N := N) Hp' Hq hk).1)
  simp only [add_zero, ySlopes, yOrders, Option.elim, PNat.one_coe, Nat.cast_one,
    div_one] at H
  rw [arcGate, centreGate]
  refine H.mono_b (le_of_eq ?_)
  rw [arcGateCost]

end Cost

end

end SectionConjecture.LogBound.ArcGates
