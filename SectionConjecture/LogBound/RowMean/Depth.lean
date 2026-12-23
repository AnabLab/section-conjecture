import OAI.NumberTheory.Transcendence.VolumeComparison.Volume.Depth
import OAI.NumberTheory.Transcendence.VolumeComparison.Volume.Expenditure

/-!
# The one deeper argument in the specialized row

Equation (23.3) (`eq:rp5`) and addendum `prop:234`. Separate the
pole at the arc variable from the rounded radii.
-/

namespace SectionConjecture.LogBound.RowMean

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison VolumeComparison.Puiseux

variable {J K : Type} [Fintype J] [Field K] [NumberField K] {e : J → ℕ+}
  {s : GrowthBudget K e} {d : Level} {S W : J → ℝ} {t : J} {A q N : ℝ}

/-- At the distinguished variable the actual depth may be larger
than the matched depth. Keep the original relative tolerance elsewhere. -/
structure ArcDepth {J : Type} (d : Level) (S W : J → ℝ) (t : J) (A : ℝ) : Prop where
  later : S t / A ≤ W t
  rounded : ∀ j, j ≠ t → |W j - S j / A| ≤ 1 / (2 * d.k) * (S j / A)

/-- The extra pole contribution at the distinguished variable,
in the original depth units and the actual exponent mesh. -/
def surplus (s : GrowthBudget K e) (S W : J → ℝ) (t : J) (A : ℝ) :=
  (W t - S t / A) / (e t : ℕ) * s.m t

/-- Relative rounding tolerance dominated by the local budget. -/
theorem tolerance (d : Level) (ha : 1 ≤ A) (hq : A / d.k ≤ q) :
    1 / (2 * d.k) ≤ q := by
  refine le_trans ?_ hq
  have hk := d.k_pos
  field_simp
  linarith

omit [Fintype J] in
/-- Use half of the margin for rounding and half for the
local slopes. No estimate of the upper depth in t is needed. -/
theorem ArcDepth.margin (h : ArcDepth d S W t A) (hS : ∀ j, 0 < S j)
    (ha : 1 ≤ A) (hq : A / d.k ≤ q) (hs : 2 * q < 1)
    {g : J → ℝ} (hg : ∀ j, A * g j ≤ q * S j) :
    Margin S A W g (2 * q) := by
  have ha' := zero_lt_one.trans_le ha
  have hq' := (div_pos ha' d.k_pos).trans_le hq
  refine ⟨by positivity, hs, fun j => ?_⟩
  have hp := (div_pos (hS j) ha').le
  have h₁ : g j ≤ q * (S j / A) := by
    rw [← mul_div_assoc]
    exact (le_div_iff₀' ha').mpr (hg j)
  have h₂ : S j / A - W j ≤ q * (S j / A) := by
    by_cases hj : j = t
    · subst j
      exact (sub_nonpos.mpr h.later).trans (mul_nonneg hq'.le hp)
    · exact (sub_le_comm.mp (by linarith [(abs_le.mp (h.rounded j hj)).1] :
          S j / A - (1 / (2 * d.k) * (S j / A)) ≤ W j)).trans
        (mul_le_mul_of_nonneg_right (tolerance d ha hq) hp)
  linarith only [h₁,h₂]

/-- Isolate the actual extra pole. The remaining positive part
costs at most the mesh tolerance times the original pole depth. -/
theorem ArcDepth.pit (h : ArcDepth d S W t A) (hS : ∀ j, 0 < S j) (ha : 0 < A) :
    s.pit (W - matched S A)⁺ ≤
      1 / (2 * d.k * A) * s.pit S + surplus s S W t A := by
  classical
  let v : J → ℝ := fun j => if t = j then W t - S t / A else 0
  have hv : depth e v s.m = surplus s S W t A := by
    rw [depth, Finset.sum_eq_single t]
    · simp [v, surplus]
    · intro j _ hj
      simp [v, Ne.symm hj]
    · simp
  unfold GrowthBudget.pit
  rw [← hv, ← depth_smul, ← depth_add_left]
  refine depth_mono_left e (fun j => ?_) s.m_nonneg
  change max (W j - S j / A) 0 ≤ 1 / (2 * d.k * A) * S j + v j
  have hk := d.k_pos
  have hj' := hS j
  by_cases hj : j = t
  · subst j
    rw [max_eq_left (sub_nonneg.mpr h.later)]
    simp only [v, ↓reduceIte]
    exact le_add_of_nonneg_left (by positivity)
  · simp only [v, Ne.symm hj, ↓reduceIte, add_zero]
    refine max_le ?_ (by positivity)
    exact (abs_le.mp (h.rounded j hj)).2.trans_eq (by ring)


/-- The full normalized rate for the pointwise arc comparison.
The format and the local error q are separated. -/
def factor (N : ℝ) := 2 * invoice N + N + 2

/-- Bound the score tolerance, the coefficient offset and the
whole positive excess of the radii in a specialized row. -/
theorem ArcDepth.total (h : ArcDepth d S W t A) (hS : ∀ j, 0 < S j)
    (ha : 1 ≤ A) (hq : A / d.k ≤ q) (hN : 1 ≤ N)
    (hp : d.lam * s.pit S ≤ d.R * N) {b : ℝ}
    (ho : (A * d.lam) * (b + surplus s S W t A) ≤ d.R * q) :
    invoice N * d.R * (2 * q) +
      A * d.lam * (b + s.pit (W - matched S A)⁺) + A * (d.R / d.k) ≤
      factor N * q * d.R := by
  have ha' := zero_lt_one.trans_le ha
  have hk := d.k_pos
  have hl := d.lam_pos
  have hR := d.R_pos
  have hn := zero_lt_one.trans_le hN
  have he := mul_le_mul_of_nonneg_left (h.pit (s := s) hS ha') (mul_pos ha' hl).le
  have h₁ : A * d.lam * (1 / (2 * d.k * A) * s.pit S) ≤ d.R * N * q := by
    rw [show A * d.lam * (1 / (2 * d.k * A) * s.pit S) =
      d.lam * s.pit S * (1 / (2 * d.k)) by field_simp]
    exact mul_le_mul hp (tolerance d ha hq) (by positivity) (by positivity)
  have h₂ : A * (d.R / d.k) ≤ d.R * q := by
    rw [← mul_div_assoc, mul_comm A, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hq hR.le
  unfold factor
  linarith only [h₁, h₂, he, ho]


end
end SectionConjecture.LogBound.RowMean
