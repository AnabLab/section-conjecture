import SectionConjecture.LogBound.Construction.Analytic
import SectionConjecture.LogBound.Volume.Endpoints

/-!
# Using the geometric list at the actual private phase

Lemma 21.3 (`lem:sampled`), equation (21.4) and §23.8.
Compare the two operands separately and retain the full mean
square of each endpoint. A reference can be repeated or
reordered when its mean square is unchanged.
-/

namespace SectionConjecture.LogBound.Planning

noncomputable section

open Flags Volume Construction
variable {n D : ℕ} {σ : ℝ} {a b : Fin n → ℝ}
  {C : ComplexList D} {w : UnitAddTorus (Fin D)}

/-- One actual replacement in a family of local metrics. -/
structure Move (a b : Fin n → ℝ) where
  X : Fin n → Type 1
  [metric : ∀ i, PseudoMetricSpace (X i)]
  R : ℝ
  pos : 0 < R
  x : ∀ i, X i
  y : ∀ i, X i
  x' : ∀ i, X i
  y' : ∀ i, X i
  before : a = fun i => dist (x i) (y i) / R
  after : b = fun i => dist (x' i) (y' i) / R

attribute [local instance] Move.metric

/-- Numerical acceptance test on the two changes. -/
def Move.Check (z : Move a b) (P : (Fin n → ℝ) → Prop) : Prop :=
  P (fun i => dist (z.x i) (z.x' i) / z.R) ∧
  P (fun i => dist (z.y i) (z.y' i) / z.R)

/-- The two errors control the distance at the same label. -/
theorem Move.close (z : Move a b) (h : z.Check (fun e => rms e ≤ σ)) :
    Endpoints a b σ := by
  conv => arg 1; rw [z.before]
  conv => arg 2; rw [z.after]
  exact endpoints z.pos h.1 h.2

/-- Charge one endpoint to the geometric list at w. Exact
endpoints, which need no geometric test, are allowed. -/
def Reference (C : ComplexList D) (w : UnitAddTorus (Fin D))
    (σ : ℝ) (e : Fin n → ℝ) : Prop :=
  e = 0 ∨ ∃ j, C.allowance j ≤ σ ∧ meanSq e ≤ meanSq ((C.windows j).error w)

/-- A good phase pays for both changes. No condition on an
individual marking or window is inferred. -/
theorem Move.phase (z : Move a b) (h : z.Check (Reference C w σ))
    (hσ : 0 < σ) (hw : C.Good w) : Endpoints a b σ := by
  have hs {e : Fin n → ℝ} (he : Reference C w σ e) : rms e ≤ σ := by
    rcases he with rfl | ⟨j, hj, he⟩
    · simpa [rms, meanSq] using hσ.le
    · exact (Real.sqrt_le_sqrt he).trans ((hw j).le.trans hj)
  exact z.close ⟨hs h.1, hs h.2⟩

end
end SectionConjecture.LogBound.Planning
