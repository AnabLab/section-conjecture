import SectionConjecture.LogBound.ArcGates.PartialEval
import SectionConjecture.LogBound.ArcGates.Frame

/-!
# The slice `y = 0`

Bridge item (3) for the arc gates (`#542`, R5), continued. The constant coefficient of the
`y`-expansion of a series is its slice `y = 0`. On series without negative powers of `y` this
slice is multiplicative, it commutes with substitution into power series (`plunge`), and so
with the radicals. Hence the constant coefficients of the roots in the arc frames are the
roots at the centre:

* `ySlice_zero_zAt`: the moving root `z` at `w₀ = c^N (1+y)` has constant coefficient `c`;
* `ySlice_zero_sheetRoot`: the sheet radicals at `w₀ = c^N (1+y)` have constant coefficients
  the sheet radicals of the monomials `mon a * c^(deg a)`.
-/

namespace SectionConjecture.LogBound.ArcGates

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux
open HahnSeries Filter
open ScalarGates

set_option autoImplicit false

variable {L K : Type} [Field K]

/-! ### Slices of the displacement and of products -/

theorem ySlice_yVar (k : ℕ) :
    ySlice (k : ℤ) (yVar : Puiseux (Option L) K) = if k = 1 then 1 else 0 := by
  ext i
  rw [ySlice_coeff, yVar, HahnSeries.coeff_single, withY_inj]
  by_cases hk : k = 1
  · subst hk
    by_cases hi : i = 0 <;> simp [HahnSeries.coeff_one, hi]
  · have hk' : (k : ℤ) ≠ 1 := by exact_mod_cast hk
    simp [hk, hk']

theorem ySlice_zero_mul {F G : Puiseux (Option L) K} (hF : YNonneg F) (hG : YNonneg G) :
    ySlice 0 (F * G) = ySlice 0 F * ySlice 0 G := by
  simpa using ySlice_mul hF hG 0

theorem yNonneg_pow {F : Puiseux (Option L) K} (hF : YNonneg F) (n : ℕ) : YNonneg (F ^ n) := by
  induction n with
  | zero => simpa using yNonneg_one
  | succ n ih => rw [pow_succ]; exact ih.mul hF

theorem ySlice_zero_pow {F : Puiseux (Option L) K} (hF : YNonneg F) (n : ℕ) :
    ySlice 0 (F ^ n) = ySlice 0 F ^ n := by
  induction n with
  | zero => simpa using ySlice_one (L := L) (K := K) 0
  | succ n ih => rw [pow_succ, ySlice_zero_mul (yNonneg_pow hF n) hF, ih, pow_succ]

theorem ySlice_zero_sum {ι : Type*} (s : Finset ι) (F : ι → Puiseux (Option L) K) :
    ySlice 0 (∑ k ∈ s, F k) = ∑ k ∈ s, ySlice 0 (F k) := by
  rw [← Nat.cast_zero, ← coeff_yExpand, map_sum, map_sum]
  simp only [coeff_yExpand]

theorem ySlice_zero_C (x : K) : ySlice 0 (C x : Puiseux (Option L) K) = C x := by
  simpa using ySlice_C (L := L) 0 x

theorem ySlice_zero_lift (F : Puiseux L K) : ySlice 0 (lift F) = F := by
  simp [ySlice_lift]

theorem yNonneg_lift (F : Puiseux L K) : YNonneg (lift F) := by
  intro i hi
  by_contra h
  have h' := (HahnSeries.mem_support _ _).mp hi
  rw [eq_withY i, ← ySlice_coeff, ySlice_lift] at h'
  split_ifs at h' with h0
  · omega
  · simp at h'

/-! ### Substitution and radicals -/

theorem based_ySlice_zero {f : Puiseux (Option L) K} (hf : Based f) : Based (ySlice 0 f) := by
  intro i hi
  have h := hf (withY 0 i) hi
  refine lt_of_le_of_ne (fun j => by simpa [withY] using h.le (some j)) ?_
  rintro rfl
  exact h.ne' (by rw [withY_zero])

variable [Fintype L]

theorem ySlice_zero_plunge {f : Puiseux (Option L) K} (hf : Based f) (p : PowerSeries K) :
    ySlice 0 (plunge hf p) = plunge (based_ySlice_zero hf) p := by
  ext i
  obtain ⟨n, h₁, h₂⟩ :=
    ((plunge_soon hf p (withY 0 i)).and (plunge_soon (based_ySlice_zero hf) p i)).exists
  rw [ySlice_coeff, ← h₁, ← h₂, ← ySlice_coeff, ySlice_zero_sum]
  refine congrArg (fun F : Puiseux L K => F.coeff i) (Finset.sum_congr rfl fun k _ => ?_)
  rw [ySlice_zero_mul (yNonneg_of_aground (aground_C _))
    (yNonneg_pow (yNonneg_of_aground hf.aground) k), ySlice_zero_C,
    ySlice_zero_pow (yNonneg_of_aground hf.aground)]

theorem plunge_zero (p : PowerSeries K) :
    plunge (based_zero : Based (0 : Puiseux L K)) p = C (PowerSeries.constantCoeff p) := by
  ext i
  obtain ⟨n, h₁⟩ := (eventually_gt_atTop 0).and (plunge_soon based_zero p i) |>.exists
  rw [← h₁.2, Finset.sum_eq_single 0 (fun k _ hk => by simp [zero_pow hk])
    (fun h => absurd (Finset.mem_range.mpr h₁.1) h)]
  simp

variable [CharZero K]

theorem ySlice_zero_radical (N : ℕ) {f : Puiseux (Option L) K} (hf : Based f) :
    ySlice 0 ((radical N f : (Puiseux (Option L) K)ˣ) : Puiseux (Option L) K) =
      radical N (ySlice 0 f) := by
  rw [radical_eq hf, radical_eq (based_ySlice_zero hf), ySlice_zero_plunge]

theorem ySlice_zero_yRoot (N : ℕ) :
    ySlice 0 ((yRoot N : (Puiseux (Option L) K)ˣ) : Puiseux (Option L) K) = 1 := by
  have h0 : ySlice 0 (yVar : Puiseux (Option L) K) = 0 := by simpa using ySlice_yVar (L := L) (K := K) 0
  rw [yRoot, ySlice_zero_radical N based_yVar, radical_eq (based_ySlice_zero based_yVar)]
  simp only [h0, plunge_zero, PowerSeries.binomialSeries_constantCoeff, map_one]

theorem yNonneg_yRoot (N : ℕ) :
    YNonneg ((yRoot N : (Puiseux (Option L) K)ˣ) : Puiseux (Option L) K) :=
  yNonneg_of_mem (by simpa using yRoot_zpow_mem (L := L) (K := K) N 1)

theorem yNonneg_zAt (N : ℕ) (c : (Puiseux L K)ˣ) :
    YNonneg (zAt N c : Puiseux (Option L) K) := by
  rw [zAt_val]
  exact (yNonneg_lift _).mul (yNonneg_yRoot N)

/-- The moving root at `w₀ = c^N (1+y)` is `c` at `y = 0`. -/
theorem ySlice_zero_zAt (N : ℕ) (c : (Puiseux L K)ˣ) :
    ySlice 0 (zAt N c : Puiseux (Option L) K) = c := by
  rw [zAt_val, ySlice_zero_mul (yNonneg_lift _) (yNonneg_yRoot N), ySlice_zero_lift,
    ySlice_zero_yRoot, mul_one]

variable {A : Type} (N : ℕ) (c : (Puiseux L K)ˣ) (mon : A → Puiseux L K) (deg : A → ℕ)

theorem yNonneg_arcRoot (a : A) : YNonneg (arcRoot N c mon deg a) :=
  (yNonneg_lift _).mul (yNonneg_pow (yNonneg_zAt N c) _)

/-- The marked root at `y = 0`: `mon a * c^(deg a)`. -/
theorem ySlice_zero_arcRoot (a : A) :
    ySlice 0 (arcRoot N c mon deg a) = mon a * (c : Puiseux L K) ^ deg a := by
  rw [arcRoot, ySlice_zero_mul (yNonneg_lift _) (yNonneg_pow (yNonneg_zAt N c) _),
    ySlice_zero_lift, ySlice_zero_pow (yNonneg_zAt N c), ySlice_zero_zAt]

/-- The sheet radicals at `y = 0` are the sheet radicals of the marked roots at the centre. -/
theorem ySlice_zero_sheetRoot (hmon : ∀ a, Based (mon a)) (hc : Aground (c : Puiseux L K))
    (ζ : K) (s : A × ZMod N) :
    ySlice 0 (sheetRoot N ζ (arcRoot N c mon deg) s : Puiseux (Option L) K) =
      sheetRoot N ζ (fun a => mon a * (c : Puiseux L K) ^ deg a) s := by
  have hB : Based (C (-(ζ ^ (-s.2).val)) * arcRoot N c mon deg s.1) :=
    (based_arcRoot hmon hc s.1).mul_left (aground_C _)
  rw [sheetRoot, sheetRoot, ySlice_zero_radical N hB,
    ySlice_zero_mul (yNonneg_of_aground (aground_C _)) (yNonneg_arcRoot N c mon deg s.1),
    ySlice_zero_C, ySlice_zero_arcRoot]

end

end SectionConjecture.LogBound.ArcGates
