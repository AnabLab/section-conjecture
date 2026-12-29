import SectionConjecture.LogBound.LeafTemplates.Widths

/-!
# Chord parameters for a finite menu of widths

Proof-TemplateProducts §4. Choose one temperature at least twice
every width. Each chord parameter then belongs to the first half
of the unit interval, including the zero-width cases.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafTemplates

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Circuit Presentation
open HodgeBounds TapTemplates ValuedProducts
open AdmissibleGate AdmissibleGate.PermTrace
open scoped Alphabet


variable {L : Type} {u : L → List ℝ} {τ : ℝ}

/-- One temperature for all the leaves and all their digits. -/
def Fits (u : L → List ℝ) (τ : ℝ) : Prop :=
  0 < τ ∧ ∀ l j, (u l).get j ∈ Set.Icc 0 (τ / 2)

theorem fits [Finite L] (u : L → List ℝ) (hu : ∀ l, ∀ x ∈ u l, 0 ≤ x) (T : ℝ) :
    ∃ τ ≥ T, Fits u τ := by
  let w : (Σ l, Fin (u l).length) → ℝ := fun i => (u i.1).get i.2
  obtain ⟨B, hB⟩ := (Set.finite_range w).bddAbove
  refine ⟨max T (max 1 (2 * B)), le_max_left ..,
    zero_lt_one.trans_le ((le_max_left ..).trans (le_max_right ..)), fun l j => ?_⟩
  refine ⟨hu l _ (List.get_mem ..), ?_⟩
  have h : (u l).get j ≤ B := hB (Set.mem_range_self (f := w) ⟨l, j⟩)
  exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    ((show (u l).get j * 2 ≤ 2 * B by linarith).trans ((le_max_right ..).trans (le_max_right ..)))

namespace Fits

variable (h : Fits u τ)

/-- The raw fraction of the common temperature. -/
def angle (l : L) (j : Fin (u l).length) : unitInterval :=
  ⟨(u l).get j / τ, div_nonneg (h.2 l j).1 h.1.le,
    (div_le_one h.1).mpr ((h.2 l j).2.trans (half_le_self h.1.le))⟩

theorem half (l : L) (j : Fin (u l).length) : (h.angle l j : ℝ) ≤ 1 / 2 := by
  change (u l).get j / τ ≤ _
  rw [div_le_iff₀ h.1, div_mul_eq_mul_div, one_mul]
  exact (h.2 l j).2

theorem raw (l : L) (j : Fin (u l).length) : (h.angle l j : ℝ) * τ = (u l).get j :=
  div_mul_cancel₀ _ h.1.ne'

end Fits

end
end SectionConjecture.LogBound.LeafTemplates
