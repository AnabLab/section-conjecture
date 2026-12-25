import SectionConjecture.LogBound.ArcGates.Converge
import SectionConjecture.LogBound.ArcGates.Transition
import OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.RadicalBranches

/-!
# The evaluated radicals are the principal branches at a tame place

Bridge item M5 for the arc gates (`#542`, R5). TerminalFrames uses the endpoint roots
`TorusCovariance.actual`, whose sheet roots are openai/math's principal branches
`Radicals.branchRoot N ν (rise ζ r e)`. Here the evaluated sheet radicals of the arc frames
are shown to be these branches, not only some `N`th roots with the right power.

* `norm_eval_lt_of_bill`: at a finite place, a based series with a cost bound at offset `b`
  and no pole has value of norm `< exp b` at every point strictly inside the polydisc of the
  slopes. The terms of positive degree gain a fixed factor `< 1` there.
* `branch_eval_radical`: at a tame place (`wild v N = 0`) and for an ultrametric absolute
  value `ν` on `ℂ` with `ν (ι x) = ‖x‖`, the evaluated radical `(1 + g)^{1/N}` of a based
  series `g` with offset `0` is `Radicals.Branch N ν`: its `N`th power is `1 + g` evaluated,
  and it is within `ν`-distance `< 1` of `1`, because the radical minus `1` is based with
  offset `0`.
* `eval_sheetRoot_eq_branchRoot`: hence the evaluated sheet radical is `Radicals.branchRoot`
  (`Radicals.Branch.unique`).
* `bill_sheetBase`: the offset-`0` cost bound for the sheet arguments `mon e · c^{deg e}` at
  a tame place, from the per-place bounds of the arc frame (`hβ` of `quote_arcFrame`).
-/

namespace SectionConjecture.LogBound.ArcGates

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith Real
open OAI.NumberTheory.Transcendence.PadicSchanuel
open HahnSeries (C)
open ScalarGates

set_option autoImplicit false

section Strict

variable {J K : Type} [Fintype J] [Field K] {e : J → ℕ+} {v : Option Nat.Primes}
  {σ : K →+* completedAt v} {h : J → ℝ}

/-- **Strict bound for based series at a finite place.** A based series with a cost bound at
offset `b` and no pole has value of norm `< exp b` at every point strictly inside the polydisc
of the slopes. -/
theorem norm_eval_lt_of_bill (hv : v ≠ none) {b : ℝ} {F : Puiseux J K}
    (H : Bill e v σ h 0 b F) (hF : Based F) {z : J → completedAt v}
    (hz : ∀ j, ‖z j‖ < rad e h j) : ‖eval σ z F‖ < exp b := by
  classical
  rcases isEmpty_or_nonempty J with hJ | hJ
  · have h0 : F = 0 := by
      ext i
      by_contra hi
      obtain ⟨k, -⟩ := (Pi.lt_def.mp (hF i hi)).2
      exact hJ.elim k
    rw [h0, eval_zero, norm_zero]
    exact exp_pos b
  obtain ⟨r, hr, hz'⟩ := exists_rad_of_lt e hz
  set h' : J → ℝ := fun j => (h j + r j) / 2 with hh'
  have hhr : ∀ j, h' j < r j := fun j => by simp only [hh']; linarith [hr j]
  set f : J → ℝ := fun j => (h' j - h j) / ((e j : ℕ) : ℝ) with hf
  have hfpos : ∀ j, 0 < f j := fun j => by
    simp only [hf, hh']
    exact div_pos (by linarith [hr j]) (by exact_mod_cast (e j).pos)
  obtain ⟨j₀, hj₀⟩ := Finite.exists_min f
  set δ := f j₀
  have G : Guard e 0 v σ (b - δ) h' (box F) := by
    intro i
    rw [add_zero, unit_op]
    have Hi := H.bulk.guard i
    rw [add_zero, unit_op] at Hi
    change ‖σ (F.coeff i)‖ ≤ _
    change ‖σ (F.coeff i)‖ ≤ _ at Hi
    by_cases hi : F.coeff i = 0
    · rw [hi, map_zero, norm_zero]
      exact (exp_pos _).le
    refine Hi.trans (exp_le_exp.mpr ?_)
    obtain ⟨hi0, k, hk⟩ := Pi.lt_def.mp (hF i hi)
    have hsplit : depth e h' i = depth e h i + depth e (h' - h) i := by
      rw [← depth_add_left, add_sub_cancel]
    have hgain : δ ≤ depth e (h' - h) i := by
      have hterm : ∀ j ∈ Finset.univ, 0 ≤ ((h' - h) j / ((e j : ℕ) : ℝ)) * (i j : ℝ) :=
        fun j _ => mul_nonneg (hfpos j).le (by exact_mod_cast hi0 j)
      have hk1 : (1 : ℝ) ≤ (i k : ℝ) := by
        have : (0 : ℤ) < i k := hk
        exact_mod_cast this
      calc δ ≤ f k := hj₀ k
        _ = f k * 1 := (mul_one _).symm
        _ ≤ f k * (i k : ℝ) := mul_le_mul_of_nonneg_left hk1 (hfpos k).le
        _ = ((h' - h) k / ((e k : ℕ) : ℝ)) * (i k : ℝ) := rfl
        _ ≤ depth e (h' - h) i :=
          Finset.single_le_sum hterm (Finset.mem_univ k)
    linarith
  have hop := G.op_le H.pole ⟨hz', fun _ hj => absurd hj (lt_irrefl 0)⟩ hhr
  simp only [unit_op, depth_zero_right, hv, ↓reduceIte, add_zero] at hop
  change ‖eval σ z F‖ ≤ _ at hop
  exact hop.trans_lt (exp_lt_exp.mpr (by linarith [hfpos j₀]))

end Strict

section Branch

variable {J K : Type} [Fintype J] [Field K] [CharZero K] {e : J → ℕ+} {v : Option Nat.Primes}
  {σ : K →+* completedAt v} {h : J → ℝ} {N : ℕ} [NeZero N]
  (ι : completedAt v →+* ℂ) {ν : AbsoluteValue ℂ ℝ}

omit [Fintype J] in
include σ in
/-- At a tame place `N` is a unit. -/
theorem norm_natCast_of_wild (hw : wild v N = 0) : ‖(N : completedAt v)‖ = 1 := by
  have hv := ne_none_of_wild_eq_zero hw
  simp only [wild, hv, ↓reduceIte, neg_eq_zero] at hw
  have hN : (N : completedAt v) ≠ 0 := by
    rw [← map_natCast σ N]
    exact (map_ne_zero σ).2 (Nat.cast_ne_zero.2 (NeZero.ne N))
  rcases Real.log_eq_zero.mp hw with h0 | h1 | h1
  · exact absurd (norm_eq_zero.mp h0) hN
  · exact h1
  · linarith [norm_nonneg (N : completedAt v)]

variable {z : J → completedAt v}

/-- **The evaluated radical is the principal branch** at a tame place: for a based series `g`
with offset `0` and an ultrametric absolute value `ν` on `ℂ` restricting to the norm of the
completion along `ι`, the value of `(1 + g)^{1/N}` is `Radicals.Branch N ν` at the value of `g`. -/
theorem branch_eval_radical (hw : wild v N = 0) (hν : ∀ x, ν (ι x) = ‖x‖)
    (hνa : IsNonarchimedean ν) {g : Puiseux J K} (H : Bill e v σ h 0 0 g) (hg : Based g)
    (hz : ∀ j, ‖z j‖ < rad e h j) :
    Radicals.Branch N ν (ι (eval σ z g)) (ι (eval σ z (radical N g : Puiseux J K))) := by
  have hv := ne_none_of_wild_eq_zero hw
  have H0 : Bill e v σ h 0 (-10 * wild v N) g := by rwa [hw, mul_zero]
  have HR : Bill e v σ h 0 0 (radical N g : Puiseux J K) := by
    have HR := H0.radical hg
    simpa [infinity, hv] using HR
  have HR1 : Bill e v σ h 0 0 ((radical N g : Puiseux J K) - 1) := by
    rw [sub_eq_add_neg]
    exact HR.add bill_one.neg (fun h => (hv h).elim) (fun _ => by simp)
  have ag : Absolute σ z g := absoluteM_of_lt H hz () ()
  have aR : Absolute σ z (radical N g : Puiseux J K) := absoluteM_of_lt HR hz () ()
  refine Radicals.Branch.of_finite hνa ?_ ?_ ?_ ?_
  · rw [← map_natCast ι, hν, norm_natCast_of_wild (σ := σ) hw]
  · rw [hν]
    simpa using norm_eval_lt_of_bill hv H hg hz
  · rw [← map_pow, ← eval_pow' aR, radical_pow hg, eval_add absolute_one ag, eval_one, map_add,
      map_one]
  · have e1 : eval σ z ((radical N g : Puiseux J K) - 1) = eval σ z (radical N g : Puiseux J K) - 1 := by
      rw [sub_eq_add_neg, eval_add aR absolute_one.neg, eval_neg, eval_one, ← sub_eq_add_neg]
    rw [← map_one ι, ← map_sub, hν, ← e1]
    simpa using norm_eval_lt_of_bill hv HR1 (radical_based N hg) hz

/-- **The evaluated sheet radicals are openai/math's principal branches.** -/
theorem eval_sheetRoot_eq_branchRoot (hw : wild v N = 0) (hν : ∀ x, ν (ι x) = ‖x‖)
    (hνa : IsNonarchimedean ν) {A : Type} {ζ : K} (hζ : IsPrimitiveRoot ζ N)
    {f : A → Puiseux J K} (hf : ∀ a, Based (f a)) (Hf : ∀ a, Bill e v σ h 0 0 (f a))
    (hz : ∀ j, ‖z j‖ < rad e h j) (s : A × ZMod N) :
    ι (eval σ z (sheetRoot N ζ f s : Puiseux J K)) =
      Radicals.branchRoot N ν (ι (eval σ z (C (-(ζ ^ (-s.2).val)) * f s.1))) := by
  have H1 : Bill e v σ h 0 0 (C (-(ζ ^ (-s.2).val)) : Puiseux J K) := by
    refine bill_C ?_
    have h1 : ‖σ ζ‖ = 1 := (isOfFinOrder_iff_pow_eq_one.2
      ⟨N, Nat.pos_of_ne_zero (NeZero.ne N), by rw [← map_pow, hζ.pow_eq_one, map_one]⟩).norm_eq_one
    rw [map_neg, norm_neg, map_pow, norm_pow, h1, one_pow, exp_zero]
  have HB := H1.mul (Hf s.1)
  rw [zero_add, zero_add] at HB
  have hB := branch_eval_radical ι hw hν hνa HB ((hf s.1).mul_left (aground_C _)) hz
  have hN : ν (N : ℂ) = 1 := by rw [← map_natCast ι, hν, norm_natCast_of_wild (σ := σ) hw]
  exact (Radicals.branchRoot_spec (Or.inr ⟨hνa, hN⟩) hB.small).unique hB |>.symm

end Branch

section Base

variable {L K : Type} [Fintype L] [Field K] {e : L → ℕ+} {v : Option Nat.Primes}
  {σ : K →+* completedAt v} {h : L → ℝ} {N : ℕ} {A : Type} {c : (Puiseux L K)ˣ}
  {mon : A → Puiseux L K} {deg : A → ℕ} {β : A → ℝ} {bc : ℝ}

/-- At a tame place the sheet arguments `mon a · c^{deg a}` have offset `0`, under the
per-place bounds of the arc frame (`quote_arcFrame`). -/
theorem bill_sheetBase (hw : wild v N = 0) (d : ℕ) (Hmon : ∀ a, Bill e v σ h 0 (β a) (mon a))
    (Hc : Bill e v σ h 0 bc (c : Puiseux L K))
    (hβ : ∀ a, β a + deg a * (bc + infinity v / N) ≤ rootCost v N d) (a : A) :
    Bill e v σ h 0 0 (mon a * (c : Puiseux L K) ^ deg a) := by
  have hv := ne_none_of_wild_eq_zero hw
  have H := (Hmon a).mul (Hc.pow (deg a))
  rw [smul_zero, add_zero] at H
  refine H.mono_b ?_
  have := hβ a
  simp only [infinity, hv, ↓reduceIte, zero_div, add_zero, rootCost, hw, mul_zero,
    neg_zero] at this
  linarith

end Base

end

end SectionConjecture.LogBound.ArcGates
