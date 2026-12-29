import SectionConjecture.LogBound.LocalSplitting.StoredMatch
import SectionConjecture.LogBound.FullRows.ReadingGates

/-!
# Convergence of a stored seed at the actual receiver cusp

Proof-InternalSpecialization §1 and trchoice 108–116. Read the seed
component of the internal price at the reserved finite place. Its native
variable has exactly the order of the cusp in the block, so no extra
loss depending on the order of the level occurs.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LocalSplitting

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open FullRows

variable {p : ℕ} [Fact p.Prime] {J K X : Type} [Field K] [NumberField K]
  [Fintype X] [DecidableEq X] {e : J → ℕ+} {ψ : Unit ↪ J} {φ : K →+* qbar}
  {s : GrowthBudget K e} {t : GrowthBudget K (e ∘ ψ)}
  {ω : qbar →+* ℂ_[p]} {z : J → ℂ_[p]} {r : J → ℝ}

/-- The internal cutoff also tests the original seed budget at the
reserved prime. Renaming pads the other entries by zero. -/
theorem cusp_slope_lt (hb : t.rename ψ e ≤ s)
    (hs : s.h (some (primeAt p)) (ω.comp φ) (ψ ()) < r (ψ ())) :
    t.h (some (primeAt p)) (ω.comp φ) () < r (ψ ()) := by
  have h := hb.2.2 (some (primeAt p)) (ω.comp φ) (ψ ())
  rw [GrowthBudget.rename_h, pad_apply] at h
  exact h.trans_lt hs

/-- Absolute convergence of both the value and the inverse of the
original seed at the phased cusp argument. -/
theorem stored_at_cusp {G : Air Unit qbar X}
    (ht : Stored φ t G) (hb : t.rename ψ e ≤ s)
    (hz : ‖z (ψ ())‖ = rad e r (ψ ()))
    (hs : s.h (some (primeAt p)) (ω.comp φ) (ψ ()) < r (ψ ())) :
    AbsoluteM ω (z ∘ ψ) G.val ∧ AbsoluteM ω (z ∘ ψ) G.inv := by
  have hrad : ∀ j, ‖(z ∘ ψ) j‖ = rad (e ∘ ψ) (r ∘ ψ) j := by
    rintro ⟨⟩
    exact hz
  have hlt : ∀ j, t.h (some (primeAt p)) (ω.comp φ) j < (r ∘ ψ) j := by
    rintro ⟨⟩
    exact cusp_slope_lt (ω := ω) (φ := φ) (r := r) hb hs
  obtain ⟨ha, hi⟩ := absoluteM_of_carries (ω.comp φ) (z ∘ ψ) ht.carries
    (ω.comp φ) (fun _ => rfl) (inside_of_eq_rad hrad) hlt
  exact absolute_of_point ht ω (z ∘ ψ) ha hi

end SectionConjecture.LogBound.LocalSplitting
