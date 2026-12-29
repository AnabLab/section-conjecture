import SectionConjecture.LogBound.AbelianPanel.Columns

/-!
# Strict exact sequences in boundary coordinates
-/

set_option autoImplicit false

noncomputable section

open OAI.NumberTheory.Transcendence
open Matrix

namespace SectionConjecture.LogBound.AbelianPanel

variable {ι : Type} [DecidableEq ι] [Fintype ι]

abbrev line (ι : Type) := ((inclusion ℚ ι).map (algebraMap ℚ ℂ)).mulVecLin

abbrev tailMap (ι : Type) [DecidableEq ι] [Fintype ι] :=
  ((projection ℚ ι).map (algebraMap ℚ ℂ)).mulVecLin

@[simp] lemma tailMap_apply (x : Unit ⊕ ι → ℂ) (j : ι) : tailMap ι x j = x (.inr j) := by
  simp [tailMap, mulVec, dotProduct, Fintype.sum_sum_type, projection, apply_ite Rat.cast]

lemma tailMap_surjective : Function.Surjective (tailMap ι) := by
  intro v
  exact ⟨Sum.elim (fun _ => 0) v, by ext; simp⟩

lemma line_range : LinearMap.range (line ι) = LinearMap.ker (tailMap ι) := by
  ext x
  rw [LinearMap.mem_ker]
  constructor
  · rintro ⟨u, rfl⟩
    ext j
    rw [tailMap_apply]
    simp [line, inclusion, mulVec, dotProduct]
  · intro h
    refine ⟨fun _ => x (.inl ()), ?_⟩
    ext (i | j)
    · cases i
      simp [line, inclusion, mulVec, dotProduct]
    · have hx := congrFun h j
      rw [tailMap_apply] at hx
      simp [line, inclusion, mulVec, dotProduct, hx]

variable {V : Submodule ℂ (Unit ⊕ ι → ℂ)}

lemma step_top (h : LinearMap.range (line ι) ⊓ V = LinearMap.range (line ι))
    (k : V.map (tailMap ι) = ⊤) : V = ⊤ := by
  have l : LinearMap.ker (tailMap ι) ≤ V := by rw [← line_range]; exact inf_eq_left.mp h
  refine top_unique fun x _ => ?_
  obtain ⟨y, hy, he⟩ := (show tailMap ι x ∈ V.map (tailMap ι) by rw [k]; exact Submodule.mem_top)
  have hx : x - y ∈ V := l (LinearMap.mem_ker.mpr (by rw [map_sub, he, sub_self]))
  exact sub_add_cancel x y ▸ V.add_mem hx hy

lemma step_bot (h : LinearMap.range (line ι) ⊓ V = ⊥)
    (k : V.map (tailMap ι) = ⊥) : V = ⊥ := by
  refine bot_unique fun x hx => ?_
  rw [← h, line_range]
  have ht : tailMap ι x ∈ V.map (tailMap ι) := ⟨x, hx, rfl⟩
  rw [k, Submodule.mem_bot] at ht
  exact ⟨LinearMap.mem_ker.mpr ht, hx⟩

/-- Weight steps in an extension of weight one by a line of weight zero. -/
theorem weight_step {w : ℤ}
    (l₀ : w < 0 → LinearMap.range (line ι) ⊓ V = ⊥)
    (l₁ : 0 ≤ w → LinearMap.range (line ι) ⊓ V = LinearMap.range (line ι))
    (r₀ : w < 1 → V.map (tailMap ι) = ⊥)
    (r₁ : 1 ≤ w → V.map (tailMap ι) = ⊤) (x : Unit ⊕ ι → ℂ) :
    x ∈ V ↔ (w < 0 → x (.inl ()) = 0) ∧ (w < 1 → ∀ j, x (.inr j) = 0) := by
  rcases lt_or_ge w 0 with hw | hw
  · rw [step_bot (l₀ hw) (r₀ (by omega)), Submodule.mem_bot]
    refine ⟨by rintro rfl; simp, fun h => ?_⟩
    ext (i | j)
    · cases i
      exact h.1 hw
    · exact h.2 (by omega) j
  rcases lt_or_ge w 1 with h | h
  · simp only [not_lt.mpr hw, h, false_implies, true_implies, true_and]
    constructor
    · intro hx j
      have ht : tailMap ι x ∈ V.map (tailMap ι) := ⟨x, hx, rfl⟩
      rw [r₀ h, Submodule.mem_bot] at ht
      rw [← tailMap_apply x j, ht, Pi.zero_apply]
    · intro hx
      have le := inf_eq_left.mp (l₁ hw)
      rw [line_range] at le
      exact le (LinearMap.mem_ker.mpr (by ext j; simp [hx]))
  simp [step_top (l₁ hw) (r₁ h), not_lt.mpr hw, not_lt.mpr h]

end SectionConjecture.LogBound.AbelianPanel
