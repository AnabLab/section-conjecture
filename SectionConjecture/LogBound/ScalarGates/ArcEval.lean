import SectionConjecture.LogBound.ScalarGates.ArcForm
import SectionConjecture.LogBound.ArcGates.Terminal

/-!
# The evaluated ramp gates

By `ArcForm.lean` the ramp gate between split endpoints is the arc gate at the monomial
centres `γ = X_a^{k/e_a}`. Here the evaluation hypotheses of the arc gates (`ArcGates`) are
checked for these centres.

* `arcRootsConverge_ramp`: at a tame place, strictly inside the polydisc of the slopes and
  with `z_a ≠ 0`, the roots of the frame at `γ` converge. Unlike an `ArcCentre`, `γ⁻¹` has a
  pole in `a`; its `y`-slices are monomials, so they converge wherever `z_a ≠ 0`.
-/

namespace SectionConjecture.LogBound.ScalarGates

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith Real
open OAI.NumberTheory.Transcendence.PadicSchanuel
open ArcGates
open HahnSeries (C)

/-! ### Convergence of the frame roots -/

section Converge

variable {L K : Type} [Fintype L] [DecidableEq L] [Field K] [CharZero K] {e : Option L → ℕ+}
  {v : Option Nat.Primes} {σ : K →+* completedAt v} {h : Option L → ℝ}
  {z : L → completedAt v} {N : ℕ} [NeZero N] {A : Type} {ζ : K} {mon : A → Puiseux L K}
  {deg : A → ℕ} {β : A → ℝ} {bc : ℝ}

omit [DecidableEq L] in
/-- `(1+y)^{-1/N}` converges in `y` at every point strictly inside the polydisc. -/
theorem yRoot_inv_mem_yAbsRing (hy : 10 * wild v N ≤ h none / (e none : ℕ))
    (hz : ∀ j, ‖z j‖ < rad (fun j => e (some j)) (fun j => h (some j)) j) :
    (↑(yRoot (L := L) (K := K) N)⁻¹ : Puiseux (Option L) K) ∈ yAbsRing σ z := by
  have H1 : Bill (fun j => e (some j)) v σ (fun j => h (some j)) 0 0
      (((1 : (Puiseux L K)ˣ)⁻¹ : (Puiseux L K)ˣ) : Puiseux L K) := by
    simpa using (bill_one : Bill (fun j => e (some j)) v σ (fun j => h (some j)) 0 0
      (1 : Puiseux L K))
  have H := mem_yAbsRing_of_bill (bill_zAt_inv_pow hy H1 1) hz
  have e1 : zAt N (1 : (Puiseux L K)ˣ) = yRoot N := by simp [zAt]
  rwa [pow_one, e1] at H

/-- **The roots of the ramp frame converge at a tame place**, under the per-place costs of the
marked roots, strictly inside the polydisc of the slopes and off `z_a = 0`. -/
theorem arcRootsConverge_ramp (hw : wild v N = 0) (hζ : IsPrimitiveRoot ζ N) (d : ℕ)
    {a : L} {k : ℤ} (hk : (N : ℤ) * k = e (some a)) (hmon : ∀ b, Aground (mon b))
    (hdeg : ∀ b, 0 < deg b)
    (Hmon : ∀ b, Bill (fun j => e (some j)) v σ (fun j => h (some j)) 0 (β b) (mon b))
    (Hc : Bill (fun j => e (some j)) v σ (fun j => h (some j)) 0 bc
      ((rampRoot a k : (Puiseux L K)ˣ) : Puiseux L K))
    (hβ : ∀ b, β b + deg b * (bc + infinity v / N) ≤ rootCost v N d)
    (hy : 10 * wild v N ≤ h none / (e none : ℕ))
    (hz : ∀ j, ‖z j‖ < rad (fun j => e (some j)) (fun j => h (some j)) j) (hza : z a ≠ 0) :
    ArcRootsConverge σ z N ζ (rampRoot a k) mon deg := by
  have hv := ne_none_of_wild_eq_zero hw
  have hroot : rootCost v N d = -10 * wild v N := by
    simp [rootCost, hv, hw]
  have HB : ∀ s : A × ZMod N, Bill e v σ h 0 (-10 * wild v N)
      (C (-(ζ ^ (-s.2).val)) * arcRoot N (rampRoot a k) mon deg s.1) := by
    intro s
    have H1 : Bill e v σ h 0 0 (C (-(ζ ^ (-s.2).val)) : Puiseux (Option L) K) := by
      refine bill_C ?_
      have h1 : ‖σ ζ‖ = 1 := (isOfFinOrder_iff_pow_eq_one.2
        ⟨N, Nat.pos_of_ne_zero (NeZero.ne N), by rw [← map_pow, hζ.pow_eq_one, map_one]⟩).norm_eq_one
      rw [map_neg, norm_neg, map_pow, norm_pow, h1, one_pow, exp_zero]
    have H := H1.mul (bill_arcRoot d Hmon Hc hβ hy s.1)
    rwa [zero_add, zero_add, hroot] at H
  have hB : ∀ s : A × ZMod N, Based (C (-(ζ ^ (-s.2).val)) * arcRoot N (rampRoot a k) mon deg s.1) :=
    fun s => (based_arcRoot_ramp (e := fun j => e (some j)) hk hmon hdeg s.1).mul_left
      (aground_C _)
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
      sheet := fun s => mem_yAbsRing_of_bill ((HB s).radical (hB s)) hz
      sheet_inv := fun s => mem_yAbsRing_of_bill ((HB s).radical_inv (hB s)) hz
      marked := fun b => absoluteM_of_lt (Hmon b) hz () () }

end Converge

end

end SectionConjecture.LogBound.ScalarGates
