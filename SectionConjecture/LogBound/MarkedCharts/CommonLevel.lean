import SectionConjecture.LogBound.MarkedCharts.LevelTorsors
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.TorsorFrame

/-!
# One binary level for the labels of a marked chart

Trmark 187–219, 339–349 and trchoice 199–207. Take the maximum
before choosing the frame markings. The extra cutoff can vary for
a test on a particular mark or route. At fixed scale, take it fixed
and use the very same group order in every copy of the cusp slot.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.LevelTorsors

open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

variable {ι : Type} [Fintype ι] (need : ι → ℕ) (bottom cutoff : ℕ)

/-- The binary exponent required for the entire finite family. -/
def commonLevel : ℕ := max (max bottom cutoff) (Finset.univ.sup need)

/-- The common cover lies above the fixed bottom, even for an empty family. -/
theorem bottom_le_common : bottom ≤ commonLevel need bottom cutoff :=
  (le_max_left _ cutoff).trans (le_max_left _ _)

/-- Each test can request an arbitrarily large binary exponent. -/
theorem cutoff_le_common : cutoff ≤ commonLevel need bottom cutoff :=
  (le_max_right bottom _).trans (le_max_left _ _)

/-- Every requested action is available by reduction. -/
theorem need_le_common (i : ι) : need i ≤ commonLevel need bottom cutoff :=
  (Finset.le_sup (f := need) (Finset.mem_univ i)).trans (le_max_right _ _)

/-- Taking a common level preserves a uniform bound on the number of bits. -/
theorem common_le {k : ℕ} (hb : bottom ≤ k) (hc : cutoff ≤ k) (h : ∀ i, need i ≤ k) :
    commonLevel need bottom cutoff ≤ k :=
  max_le (max_le hb hc) (Finset.sup_le fun i _ => h i)

variable {I : Type} [Fintype I] [DecidableEq I] {Y : Type}

local notation "Γ" b => GL I (ZMod (2 ^ b))

/-- Pull a label action back to the chosen level, keeping its label set. -/
def commonAction (i : ι) (ρ : (Γ (need i)) →* Equiv.Perm Y) :
    (Γ (commonLevel need bottom cutoff)) →* Equiv.Perm Y :=
  ρ.comp (reduce (need_le_common need bottom cutoff i))

/-- Pullback retains exactly the original permutations. -/
theorem commonAction_range (i : ι) (ρ : (Γ (need i)) →* Equiv.Perm Y) :
    Set.range (commonAction need bottom cutoff i ρ) = Set.range ρ :=
  Function.Surjective.range_comp (reduce_surjective (need_le_common need bottom cutoff i)) ρ

local notation "b₁" => commonLevel need bottom cutoff

/-- The edge read in two independently changed markings acts on the
lower labels by the original transport and the reduced changes of frame.
The integral matrix can be the transport between any two marks. -/
theorem commonAction_edge (i : ι) (ρ : (Γ (need i)) →* Equiv.Perm Y)
    (u v : Γ b₁) (T : GL I ℤ_[2]) :
    let r := reduce (n := I) (need_le_common need bottom cutoff i)
    commonAction need bottom cutoff i ρ
        (v * GeneralLinearGroup.map (PadicInt.toZModPow b₁) T * u⁻¹) =
      ρ (r v * GeneralLinearGroup.map (PadicInt.toZModPow (need i)) T * (r u)⁻¹) := by
  let _ : Digit := ⟨2, Nat.prime_two⟩
  let r := reduce (n := I) (need_le_common need bottom cutoff i)
  have hr : r (GeneralLinearGroup.map (PadicInt.toZModPow b₁) T) =
      GeneralLinearGroup.map (PadicInt.toZModPow (need i)) T :=
    ArithmeticSystem.toSpool_low (need_le_common need bottom cutoff i) T
  dsimp only [commonAction, MonoidHom.comp_apply]
  rw [map_mul r, map_mul r, map_inv r, hr]

end SectionConjecture.LogBound.MarkedCharts.LevelTorsors
