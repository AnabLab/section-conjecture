import SectionConjecture.LogBound.PhysicalRatios.Layout

/-!
# Active monomials on both physical lists

Pocode 148–193 and Proof-OrdinaryRun §3. Every term is active for
the ramp. For terms independent of the shutter keep the sharper
shared ratios. At the first step the added equation terms do not
enter even the general majorant.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.MarkedWindows.PhysicalTape

noncomputable section

open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding Polylogarithm
open RegisterMatch MvPolynomial Coding Coding.OutputJets PhysicalRatios Scales
open scoped Classical

variable {V : FI} {z : Parameters} {I : Type} [Fintype I] [DecidableEq I]
  {T : PhysicalTape V z I} {B : Band} {k : ℝ} {r r₁ r₂ : output V → ℝ}

/-- At the second step retain the N contribution and add the equation bound. -/
def combined (r r₁ r₂ : output V → ℝ) (s : Bool) : output V → ℝ :=
  (r ⊔ r₁) ⊔ if s then r₂ else r

namespace Bounds

variable (H : T.Bounds B k r r₁ r₂)

include H

theorem fixed (s : Bool) {a : z.model.Q →₀ ℕ} (ha : a T.i = 0)
    (h : a ∈ (z.layout I).shape.support (T.step s)) : T.Controlled B k r a := by
  obtain ⟨j, hj⟩ := T.stationary s ha h
  exact T.controlled (H.shared j) hj

theorem step (s : Bool) {a : z.model.Q →₀ ℕ}
    (h : a ∈ (z.layout I).shape.support (T.step s)) :
    T.Controlled B k (combined r r₁ r₂ s) a := by
  rcases T.from_lists s h with ⟨j, hj⟩ | ⟨j, hj⟩ | ⟨rfl, j, hj⟩
  · exact T.controlled (fun m hm => (H.shared j m hm).mono (le_sup_of_le_left le_sup_left)) hj
  · exact T.controlled (fun m hm => (H.first j m hm).mono (le_sup_of_le_left le_sup_right)) hj
  · exact T.controlled (fun m hm => (H.second j m hm).mono le_sup_right) hj

theorem all_active (s : Bool) :
    (z.layout I).shape.active (T.step s) T.rampIndex =
      (z.layout I).shape.support (T.step s) := by
  ext a
  rw [Shape.mem_active]
  exact ⟨And.left, fun ha => ⟨ha, (H.step s ha).1.ne'⟩⟩

theorem active (s : Bool) (a : (z.layout I).shape.active (T.step s) T.rampIndex) :
    T.Controlled B k (combined r r₁ r₂ s) a.val :=
  H.step s (H.all_active s ▸ a.property)

theorem ratios (s : Bool) (a : (z.layout I).shape.active (T.step s) T.rampIndex)
    (j : z.model.Q) (_ : j ≠ T.rampIndex) :
    (a.val j : ℝ) ≤ a.val T.rampIndex * T.rates (combined r r₁ r₂ s) j :=
  (H.active s a).2.2 j

end Bounds

end
end SectionConjecture.LogBound.MarkedWindows.PhysicalTape
