import SectionConjecture.LogBound.JointPlan.Centres.CommonDisplayBand
import SectionConjecture.LogBound.JointPlan.Centres.Restriction
import SectionConjecture.LogBound.PeriodFlags.RelativeFlag

/-!
# The actual moving columns in the prefix register

Trmark 45–62 and trlist 1–36. The prepared integral restriction
surjects onto both flag blocks. Choose the remaining dimension and
a single indexing of all the columns before fixing the band.
-/

set_option autoImplicit false

noncomputable section
namespace SectionConjecture.LogBound.JointPlan.Centres

open OAI.NumberTheory.Transcendence Groups PeriodBounds DigitWindows
open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open MarkedWires PeriodFlags
open scoped Alphabet

variable {W : FI} {h d R : ℕ}

namespace Restriction

/-- Both flag blocks occur in the target of the same integral reading. -/
theorem register_le (u : Restriction W h d R) :
    Fintype.card (Ix h d R) ≤ Fintype.card W.α := by
  have low := LinearMap.finrank_le_finrank_of_surjective u.onto
  have high := LinearMap.finrank_le_finrank_of_injective u.U.subtype_injective
  simpa only [Module.finrank_pi] using low.trans high

/-- The register `base ⊕ Ix` of `RegisterAt.onCover` has exactly
the columns of the given preparation, in one fixed enumeration. -/
theorem register_equiv (u : Restriction W h d R) {h' : ℕ} (eq : h = h') :
    ∃ base : FI, Nonempty ((base.α ⊕ Ix h' d R) ≃ W.α) := by
  subst h'
  let n := Fintype.card W.α - Fintype.card (Ix h d R)
  refine ⟨FI.of (Fin n), ⟨Fintype.equivOfCardEq ?_⟩⟩
  change Fintype.card (Fin n ⊕ Ix h d R) = Fintype.card W.α
  rw [Fintype.card_sum, Fintype.card_fin]
  exact Nat.sub_add_cancel u.register_le

/-- Use the same column indexing for every reference, including the
initial one. The marker test is on the prefix register itself. -/
theorem register_band (u : Restriction W h d R) {h' : ℕ} (eq : h = h')
    {ι : Type*} [Finite ι] (μ : ι → W.α → ℝ) (degree cap : ι → ℕ) :
    ∃ (base : FI) (e : (base.α ⊕ Ix h' d R) ≃ W.α) (P : ℕ) (M L : ℝ),
      (∀ i j, |μ i j| ≤ M) ∧ ∀ energy extra : ℝ,
        let band := displayBand R P energy M (max L extra)
        band.twist = 200 * (R : ℝ) + energy - R ∧
        |200 * (R : ℝ) + energy| ≤ (band.radius : ℝ) ∧
        (OrientationData.margin band.radius : ℝ) ≤ band.reach ∧ extra ≤ band.reach ∧
        ∀ i, (OrientationData.margin (cap i) : ℝ) ≤ band.reach ∧
          FitsReference band R (degree i) energy (W := FI.of (base.α ⊕ Ix h' d R)) (μ i ∘ e) := by
  obtain ⟨base, ⟨e⟩⟩ := u.register_equiv eq
  obtain ⟨P, M, L, hm, fit⟩ := common_display_band R
    (fun _ : ι => FI.of (base.α ⊕ Ix h' d R)) (fun i => μ i ∘ e) degree cap
  refine ⟨base, e, P, M, L, ?_, fit⟩
  intro i j
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hm i (e.symm j)

end Restriction
end SectionConjecture.LogBound.JointPlan.Centres
