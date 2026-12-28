import SectionConjecture.LogBound.SeedEstimates.FactorialBand

/-!
# A single display band for every candidate reference

First take finite bounds on the markers, on the degrees of the registered
windows and on the inherited cuts. The energy and any extra requests
then determine one band. The selected place, the two labellings and the
choice of an adapted basis play no role in the width.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres

open OAI.NumberTheory.Transcendence Groups PeriodBounds DigitWindows
open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open MarkedWires Restriction
open scoped Alphabet
attribute [local instance] Clarity.holds

/-- The degree and marker tests needed at one candidate after the common
band has been fixed. -/
structure FitsReference (band : CentralBand) (R degree : ℕ) (energy : ℝ)
    {W : FI} (μ : W.α → ℝ) : Prop where
  degree_le : degree ≤ band.radius
  markers : ∀ (V G : FI) {h d : ℕ} {J : Ranks.Hodge h d R}
    (A : HodgeData (FactorialColumns.systems V G W h d R).shape J) j,
    |Restriction.Basis.listMarker A energy μ j| ≤ band.radius

/-- One radius and one twist before deciding which member of the
finite family supplies the two marked returns. -/
theorem common_display_band {ι : Type*} [Finite ι] (R : ℕ) (W : ι → FI)
    (μ : ∀ i, (W i).α → ℝ) (degree cap : ι → ℕ) :
    ∃ (P : ℕ) (M L : ℝ), (∀ i j, |μ i j| ≤ M) ∧
      ∀ energy extra : ℝ,
        let band := displayBand R P energy M (max L extra)
        band.twist = 200 * (R : ℝ) + energy - R ∧
        |200 * (R : ℝ) + energy| ≤ (band.radius : ℝ) ∧
        (OrientationData.margin band.radius : ℝ) ≤ band.reach ∧ extra ≤ band.reach ∧
        ∀ i, (OrientationData.margin (cap i) : ℝ) ≤ band.reach ∧
          FitsReference band R (degree i) energy (W := W i) (μ i) := by
  obtain ⟨P, hd⟩ := Finite.exists_le degree
  obtain ⟨L, hc⟩ := Finite.exists_le (fun i => (OrientationData.margin (cap i) : ℝ))
  obtain ⟨M, hm⟩ := Finite.exists_le (fun a : Σ i, (W i).α => |μ a.1 a.2|)
  have markers (i : ι) (j : (W i).α) : |μ i j| ≤ M := hm ⟨i, j⟩
  refine ⟨P, M, L, markers, ?_⟩
  intro energy extra band
  obtain ⟨deg, bound⟩ := displayBand_radius R P energy M (max L extra)
  have reach : max L extra ≤ band.reach :=
    (le_abs_self _).trans (le_add_of_nonneg_left (Nat.cast_nonneg (OrientationData.margin band.radius)))
  refine ⟨rfl, (Restriction.Basis.fixedBound_input R energy).trans ((le_max_left _ _).trans bound),
    le_add_of_nonneg_right (abs_nonneg band.extra), (le_max_right _ _).trans reach, fun i =>
    ⟨(hc i).trans ((le_max_left _ _).trans reach), (hd i).trans deg, ?_⟩⟩
  intro V G h d J A j
  exact (Restriction.Basis.listMarker_le A energy (markers i) j).trans bound

end SectionConjecture.LogBound.JointPlan.Centres
