import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodSystem
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagCalculus

/-!
# Standard filtrations on the relative abelian panel

The path coordinate has weight zero and the absolute coordinates have
weight one. In a basis adapted to the kernel of the tangent projection,
the first Hodge step in the de Rham frame is supported on the complementary
coordinates. This describes every filtration step, including the floor.
-/

set_option autoImplicit false
noncomputable section

open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems FlagInterpolation

namespace SectionConjecture.LogBound.AbelianPanel

variable {ι : Type}

/-- The relative coordinate has weight zero and the absolute ones weight one. -/
def relativeWeight : Unit ⊕ ι → ℤ := Sum.elim (fun _ => 0) (fun _ => 1)

/-- Degree one on the absolute coordinates indexed by `I`, zero elsewhere. -/
def relativeGrade (I : Set ι) : Unit ⊕ ι → ℤ :=
  Sum.elim (fun _ => 0) (I.indicator fun _ => 1)

private lemma mem_weight (w : ℤ) (x : Unit ⊕ ι → ℂ) :
    x ∈ std (-relativeWeight) (-w) ↔
      (w < 0 → x (.inl ()) = 0) ∧ (w < 1 → ∀ j, x (.inr j) = 0) := by
  rw [mem_std]
  simp only [Pi.neg_apply, neg_lt_neg_iff]
  constructor
  · exact fun h => ⟨h (.inl ()), fun hw j => h (.inr j) hw⟩
  · rintro ⟨h₀, h₁⟩ (⟨⟩ | j) hw
    · exact h₀ hw
    · exact h₁ hw j

private lemma mem_grade (I : Set ι) (p : ℤ) (x : Unit ⊕ ι → ℂ) :
    x ∈ std (relativeGrade I) p ↔
      (p = 1 → x (.inl ()) = 0 ∧ ∀ j ∉ I, x (.inr j) = 0) ∧ (1 < p → x = 0) := by
  rw [mem_std]
  constructor
  · intro h
    refine ⟨fun e => ⟨h _ (show (0 : ℤ) < p by omega), fun j hj => h _ ?_⟩, ?_⟩
    · simp [relativeGrade, hj, e]
    · intro hp
      funext i
      apply h
      cases i with
      | inl => exact lt_trans zero_lt_one hp
      | inr j => by_cases hj : j ∈ I <;> simp [relativeGrade, hj] <;> omega
  · rintro ⟨h₁, h₂⟩ i hi
    by_cases hp : 1 < p
    · rw [h₂ hp]
      rfl
    cases i with
    | inl => exact (h₁ (by change 0 < p at hi; omega)).1
    | inr j =>
      by_cases hj : j ∈ I
      · simp [relativeGrade, hj, hp] at hi
      · simp [relativeGrade, hj] at hi
        exact (h₁ (by omega)).2 j hj

/-- The calibrated coordinate tests give standard weight and Hodge shapes
in the prescribed frames. The zeroth Hodge step is the entire space. -/
theorem standard_shapes {H : Hall} [Fintype ι] [DecidableEq ι]
    (P : Panel 2 H (Unit ⊕ ι)) (I : Set ι)
    (hW : ∀ v w x, x ∈ (P.fiber v).W w ↔
      (w < 0 → x (.inl ()) = 0) ∧ (w < 1 → ∀ j, x (.inr j) = 0))
    (hF : ∀ v p x, (P.P v).val *ᵥ x ∈ (P.fiber v).F p ↔
      (p = 1 → x (.inl ()) = 0 ∧ ∀ j ∉ I, x (.inr j) = 0) ∧ (1 < p → x = 0)) :
    (∀ v p, (P.fiber v).W p = std (-relativeWeight) (-p)) ∧
    (∀ v, (P.fiber v).F = push (P.P v).val (std (relativeGrade I))) ∧
    ∀ v, (P.fiber v).F 0 = ⊤ := by
  have test (v p x) : (P.P v).val *ᵥ x ∈ (P.fiber v).F p ↔ x ∈ std (relativeGrade I) p :=
    (hF v p x).trans (mem_grade I p x).symm
  have onto (v) := mulVec_surjective_iff_isUnit.mpr (P.P v).isUnit
  refine ⟨fun v p => ?_, fun v => funext fun p => ?_, fun v => ?_⟩
  · exact Submodule.ext fun x => (hW v p x).trans (mem_weight p x).symm
  · refine Submodule.ext fun y => ⟨fun hy => ?_, ?_⟩
    · obtain ⟨x, rfl⟩ := onto v y
      exact ⟨x, (test v p x).mp hy, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact (test v p x).mpr hx
  · refine top_unique fun y _ => ?_
    obtain ⟨x, rfl⟩ := onto v y
    rw [hF]
    simp

end SectionConjecture.LogBound.AbelianPanel
