import SectionConjecture.LogBound.ArcGates.FrameEval
import SectionConjecture.LogBound.ArcGates.Eval

/-!
# The roots of the arc frames converge at a tame place

Bridge item (1) for the arc gates (`#542`, R5), for the evaluation of the frames. The
identification of the evaluated arc gate with openai/math's transition matrix
(`arcGate_transition`) evaluates the roots of the frames one by one (`ArcRootsConverge`). At a
tame place (`wild v N = 0`: a finite place not dividing `N`, as at the receiver) this follows
from the same per-place cost bounds that price the frame (`quote_arcFrame`), at every point
strictly inside the polydisc of the slopes in `L`.

* `mem_yAbsRing_of_bill`: a series of `Option L` with a cost bound and no pole has all its
  `y`-slices converging absolutely strictly inside the polydisc (`quote_ySlice`, then
  `absoluteM_of_lt`).
* `arcRootsConverge_of_bill`: the frame roots at a centre and their inverses.

At infinity the sheet radicals are paid for through cyclic products (`rootCost = -2/N`),
which is weaker than the bound `-10` that `Bill.radical` needs for a single radical, so this
file does not treat infinity.
-/

namespace SectionConjecture.LogBound.ArcGates

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith Real
open HahnSeries (C)
open ScalarGates

set_option autoImplicit false

variable {L K : Type} [Fintype L] [Field K] {e : Option L → ℕ+} {v : Option Nat.Primes}
  {σ : K →+* completedAt v} {h : Option L → ℝ} {z : L → completedAt v}

/-- A series of `Option L` with a cost bound at slopes `h` and no pole lies in
`yAbsRing σ z` at every point strictly inside the polydisc of the slopes in `L`. -/
theorem mem_yAbsRing_of_bill {b : ℝ} {F : Puiseux (Option L) K} (H : Bill e v σ h 0 b F)
    (hz : ∀ j, ‖z j‖ < rad (fun j => e (some j)) (fun j => h (some j)) j) :
    F ∈ yAbsRing σ z := by
  refine ⟨yNonneg_of_aground (aground_of_bill H), fun k => ?_⟩
  have Hk := quote_ySlice H.quote (k : ℤ)
  simp only [Pi.zero_apply, Int.cast_zero, add_zero] at Hk
  exact absoluteM_of_lt Hk hz () ()

/-- A tame place is finite. -/
theorem ne_none_of_wild_eq_zero {N : ℕ} (hw : wild v N = 0) : v ≠ none := by
  rintro rfl
  simp at hw

variable [CharZero K] {N : ℕ} [NeZero N] {A : Type} {ζ : K} {c : (Puiseux L K)ˣ}
  {mon : A → Puiseux L K} {deg : A → ℕ} {β : A → ℝ} {bc bc' : ℝ}

/-- **The frame roots converge at a tame place**, under the per-place cost bounds of the
frame (`quote_arcFrame`, `quote_arcFrameInv`). -/
theorem arcRootsConverge_of_bill (hw : wild v N = 0) (hζ : IsPrimitiveRoot ζ N) (d : ℕ)
    (hmon : ∀ a, Based (mon a))
    (Hmon : ∀ a, Bill (fun j => e (some j)) v σ (fun j => h (some j)) 0 (β a) (mon a))
    (Hc : Bill (fun j => e (some j)) v σ (fun j => h (some j)) 0 bc (c : Puiseux L K))
    (Hc' : Bill (fun j => e (some j)) v σ (fun j => h (some j)) 0 bc'
      ((c⁻¹ : (Puiseux L K)ˣ) : Puiseux L K))
    (hβ : ∀ a, β a + deg a * (bc + infinity v / N) ≤ rootCost v N d)
    (hy : 10 * wild v N ≤ h none / (e none : ℕ))
    (hz : ∀ j, ‖z j‖ < rad (fun j => e (some j)) (fun j => h (some j)) j) :
    ArcRootsConverge σ z N ζ c mon deg := by
  have hv := ne_none_of_wild_eq_zero hw
  have hroot : rootCost v N d = -10 * wild v N := by
    simp [rootCost, hv, hw]
  have HB : ∀ s : A × ZMod N,
      Bill e v σ h 0 (-10 * wild v N) (C (-(ζ ^ (-s.2).val)) * arcRoot N c mon deg s.1) := by
    intro s
    have H1 : Bill e v σ h 0 0 (C (-(ζ ^ (-s.2).val)) : Puiseux (Option L) K) := by
      refine bill_C ?_
      have h1 : ‖σ ζ‖ = 1 := (isOfFinOrder_iff_pow_eq_one.2
        ⟨N, Nat.pos_of_ne_zero (NeZero.ne N), by rw [← map_pow, hζ.pow_eq_one, map_one]⟩).norm_eq_one
      rw [map_neg, norm_neg, map_pow, norm_pow, h1, one_pow, exp_zero]
    have H := H1.mul (bill_arcRoot d Hmon Hc hβ hy s.1)
    rwa [zero_add, zero_add, hroot] at H
  have hB : ∀ s : A × ZMod N, Based (C (-(ζ ^ (-s.2).val)) * arcRoot N c mon deg s.1) :=
    fun s => (based_arcRoot hmon (aground_of_bill Hc) s.1).mul_left (aground_C _)
  exact
    { root := mem_yAbsRing_of_bill (by simpa using bill_zAt_pow hy Hc 1) hz
      root_inv := mem_yAbsRing_of_bill (by simpa using bill_zAt_inv_pow hy Hc' 1) hz
      sheet := fun s => mem_yAbsRing_of_bill ((HB s).radical (hB s)) hz
      sheet_inv := fun s => mem_yAbsRing_of_bill ((HB s).radical_inv (hB s)) hz
      marked := fun a => absoluteM_of_lt (Hmon a) hz () () }

end

end SectionConjecture.LogBound.ArcGates
