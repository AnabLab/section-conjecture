import SectionConjecture.LogBound.SeedEstimates.AmbientColumnTransfer
import SectionConjecture.LogBound.Active.Indices
import SectionConjecture.LogBound.ScalarCopy.Internal

/-!
# The two centre premises on a retained page

Use the ordinary assertion only at retained indices. The degree of
the polynomial bound is fixed before transfer. The cusp multiplier
and both pairs of tapes may depend on the chosen representative.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus Transport
open FlagInterpolation hiding ht Maps
open JointPlan.Centres.WireSide
open Active.Stage (test)
open ScalarCopy.Labels (columns)

variable {D : FI} (n : ℕ) (w : ℕ → ℕ) (C : ℕ → ℝ) (retained : Set ℕ)

set_option maxHeartbeats 400000 in
/-- The two conclusions are the active and dormant arguments of
`stage_issued` on the list `D` at the original centre. -/
theorem retained_ambient_flags (F₀ G₀ X Y : ℕ → Tape ℂ D.α)
    (read : ∀ i ∈ retained,
      let k := ((w i ^ 2 : ℕ) : ℝ)
      PaidColumns n k (C i * k) (F₀ i) (X i) ∧ PaidColumns n k (C i * k) (G₀ i) (Y i)) :
    ∀ᵂ M, ∀ [Arith M] [BandRules M] [Fintype (columns D).E] [DecidableEq (columns D).E]
      (i : ★ℕ), test retained i →
      ∀ {β : ★ℝ} {a : ★Arena} {c : ℕ}
      (o : OrientationData ☆((w i ^ 2 : ℕ) : ℝ) β a c),
      2 * ((c + 3 : ℕ) : ★ℝ) ≤ ☆(C i) →
      ∀ {p : ★ℝ → Prop} [Alcove p] (A : AnalyticFrame p (columns D).E)
        (G : Tape (★ℂ) (columns D).E),
      A.F 0 = asFlt ℂ (columns D).E ✧(X i) → G = asFlt ℂ (columns D).E ✧(Y i) →
      NearFlags (sharp ☆((w i ^ 2 : ℕ) : ℝ) (c + 3)) (A.F 0) (asFlt ℂ (columns D).E ✧(F₀ i)) ∧
      ∃ ε : ℝ, 0 < ε ∧ NearFlags (vague ☆((w i ^ 2 : ℕ) : ℝ) β ε) G
        (asFlt ℂ (columns D).E ✧(G₀ i)) := by
  eventually M =>
  intro _ _ _ _ i hi β a c o depth p _ A G hA hG
  obtain ⟨f, hf⟩ : ∃ f : iFlt ℂ (columns D).E, f = ✧(F₀ i) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : iFlt ℂ (columns D).E, g = ✧(G₀ i) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : iFlt ℂ (columns D).E, x = ✧(X i) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : iFlt ℂ (columns D).E, y = ✧(Y i) := ⟨_, rfl⟩
  rw [← hf, ← hg]
  rw [← hx] at hA
  rw [← hy] at hG
  unfold test at hi
  refine ‡(ambient_of_paid_columns n) (columns D).E o depth f g x y (A.F 0) G ?_ ?_ hA hG
  · transfer +merge [hi, hf, hx]
    subst hf hx
    exact (read _ hi).1
  · transfer +merge [hi, hg, hy]
    subst hg hy
    exact (read _ hi).2

end SectionConjecture.LogBound.SeedEstimates.CircleSeed
