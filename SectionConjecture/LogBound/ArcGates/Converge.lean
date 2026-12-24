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
* At infinity the sheet radicals are paid for through cyclic products (`rootCost = -2/N`),
  which is weaker than the bound `-10` that `Bill.radical` needs for a single radical. A single
  sheet radical or its inverse is the cyclic radical product with exponents supported at one
  sheet (`plunge_cyclicRadical_single`), so the archimedean coefficient bound of the cyclic
  products applies to it (`bill_radical_arch`, offset `cycCost`), and
  `arcRootsConverge_of_bill_arch` gives the same conclusion at infinity.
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

/-! ### Infinity -/

section Arch

variable {J : Type} [Fintype J] {e' : J → ℕ+} {σ' : K →+* completedAt none} {h' : J → ℝ}
  {f : Puiseux J K}

omit [Fintype L] in
/-- The cyclic radical product with exponents supported at one sheet is a single binomial
series. -/
theorem cyclicRadical_single (ζ : K) (b : ZMod N) (k : ℤ) :
    cyclicRadical N ζ (Pi.single b k) =
      PowerSeries.rescale (-(ζ ^ (-b).val)) (PowerSeries.binomialSeries K ((k : ℚ) / N)) := by
  rw [cyclicRadical, Finset.prod_eq_single b]
  · simp
  · intro b' _ hb'
    simp [hb']
  · simp

omit [Fintype L] in
/-- A power of a single sheet radical, substituted from the cyclic radical product supported
at its sheet. -/
theorem plunge_cyclicRadical_single (hf : Based f) (ζ : K) (b : ZMod N) (k : ℤ) :
    plunge hf (cyclicRadical N ζ (Pi.single b k)) =
      ↑(radical N (C (-(ζ ^ (-b).val)) * f) ^ k) := by
  rw [cyclicRadical_single, plunge_rescale, radical_zpow (hf.mul_left (aground_C _))]

omit [Fintype L] in
/-- **A single sheet radical at infinity**, or its inverse, with the cost `cycCost` of the
cyclic radical products, when the radicand `f` has the offset `-2/N` of `rootCost`. -/
theorem bill_radical_arch (H : Bill e' none σ' h' 0 (-2 / N) f) (hf : Based f)
    (hζ : IsPrimitiveRoot ζ N) (b : ZMod N) {k : ℤ} (hk : |k| ≤ 1) :
    Bill e' none σ' h' 0 (cycCost none N) ↑(radical N (C (-(ζ ^ (-b).val)) * f) ^ k) := by
  rw [← plunge_cyclicRadical_single hf]
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hj : ∀ b', |(Pi.single b k : ZMod N → ℤ) b'| ≤ N := by
    intro b'
    by_cases hb : b' = b
    · subst hb
      rw [Pi.single_eq_same]
      exact hk.trans (by exact_mod_cast NeZero.one_le)
    · rw [Pi.single_eq_of_ne hb, abs_zero]
      exact Int.natCast_nonneg N
  have := bill_plunge_arch H hf (cyclicRadical N ζ (Pi.single b k))
    (lt_of_lt_of_le one_pos one_le_archConst) (one_div_pos.mpr hN) fun i => by
      refine (norm_coeff_cyclicRadical_arch σ' hζ _ hj i).trans (le_of_eq ?_)
      congr 2
      field_simp
      ring
  convert this using 1
  rw [cycCost, infinity_none, one_mul, one_div_one_div,
    log_mul (lt_of_lt_of_le one_pos one_le_archConst).ne' (by positivity)]

end Arch

/-- **The frame roots converge at infinity**, under the per-place cost bounds of the frame
(`quote_arcFrame`, `quote_arcFrameInv`). -/
theorem arcRootsConverge_of_bill_arch {σ : K →+* completedAt none} {z : L → completedAt none}
    {e : Option L → ℕ+} {h : Option L → ℝ} (hζ : IsPrimitiveRoot ζ N) (d : ℕ)
    (hmon : ∀ a, Based (mon a))
    (Hmon : ∀ a, Bill (fun j => e (some j)) none σ (fun j => h (some j)) 0 (β a) (mon a))
    (Hc : Bill (fun j => e (some j)) none σ (fun j => h (some j)) 0 bc (c : Puiseux L K))
    (Hc' : Bill (fun j => e (some j)) none σ (fun j => h (some j)) 0 bc'
      ((c⁻¹ : (Puiseux L K)ˣ) : Puiseux L K))
    (hβ : ∀ a, β a + deg a * (bc + infinity none / N) ≤ rootCost none N d)
    (hy : 10 * wild none N ≤ h none / (e none : ℕ))
    (hz : ∀ j, ‖z j‖ < rad (fun j => e (some j)) (fun j => h (some j)) j) :
    ArcRootsConverge σ z N ζ c mon deg := by
  have HA : ∀ a, Bill e none σ h 0 (-2 / N) (arcRoot N c mon deg a) := fun a => by
    simpa [rootCost] using bill_arcRoot d Hmon Hc hβ hy a
  have hA : ∀ a, Based (arcRoot N c mon deg a) :=
    fun a => based_arcRoot hmon (aground_of_bill Hc) a
  have HS : ∀ s : A × ZMod N, Bill e none σ h 0 (cycCost none N)
      (sheetRoot N ζ (arcRoot N c mon deg) s : Puiseux (Option L) K) := fun s => by
    have H1 := bill_radical_arch (HA s.1) (hA s.1) hζ s.2 (k := 1) (by norm_num)
    rwa [zpow_one] at H1
  have HS' : ∀ s : A × ZMod N, Bill e none σ h 0 (cycCost none N)
      (↑(sheetRoot N ζ (arcRoot N c mon deg) s)⁻¹ : Puiseux (Option L) K) := fun s => by
    have H1 := bill_radical_arch (HA s.1) (hA s.1) hζ s.2 (k := -1) (by norm_num)
    rwa [zpow_neg_one] at H1
  exact
    { root := mem_yAbsRing_of_bill (by simpa using bill_zAt_pow hy Hc 1) hz
      root_inv := mem_yAbsRing_of_bill (by simpa using bill_zAt_inv_pow hy Hc' 1) hz
      sheet := fun s => mem_yAbsRing_of_bill (HS s) hz
      sheet_inv := fun s => mem_yAbsRing_of_bill (HS' s) hz
      marked := fun a => absoluteM_of_lt (Hmon a) hz () () }

end

end SectionConjecture.LogBound.ArcGates
