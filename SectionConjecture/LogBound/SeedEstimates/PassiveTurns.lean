import SectionConjecture.LogBound.SeedEstimates.LandingTurns

/-!
# Fix the arithmetic return before moving the observation

Test A of the experiment, trmark 306–334 and 372–378. The arithmetic
return ends at the expansion point. The grade is read on the diagonal
at a displaced mark. Right normalization cancels the transport of the
return and leaves only the seed logarithm. This keeps the original
integral turns and the same squares on every edge of the plan.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period Motion
open scoped LaurentSeries

variable {R P : Type} [CommRing R] [Tangent.Current] {φ : P → R →+* ℂ} {i : FI}
    {X : P → PointComparison i}
    {F : ∀ (L : Type) [Field L], (R →+* L) → ModuleFlag L⸨X⸩ i}

/-- Only the nilpotent logarithm is asserted to be constant. -/
theorem Seed.log_eq (s : Seed R P i X F) (p q : P) : (X p).N = (X q).N := by
  induction s with
  | pair | unit => rfl
  | plus a b ha hb => simp only [PointComparison.sum, ha, hb]
  | tensor a b ha hb => simp only [PointComparison.tensor, ha, hb]
  | dual a ha => simp only [PointComparison.dual, ha]

/-- The ratio uses the zero turn of the same return as its numerator. -/
theorem Seed.ratio_eq (s : Seed R P i X F) (p q : P) (n : ℤ) :
    ratio X p n = ratio X q n := by
  have clear (z : P) : ratio X z n = (X z).flow (-n : ℚ_[2]) := by
    have h : (X z).move 0 = (X z).tr := by simp [PointComparison.move, PointComparison.flow]
    rw [ratio, h, PointComparison.move, mul_inv_cancel_right]
  rw [clear, clear, PointComparison.flow, PointComparison.flow, s.log_eq p q]

variable (base : ∀ a : Input R P, GL a.n.α ℚ)
    {d : Plan φ i X F} {l p q : P} {x : ℤ → GL i.α ℤ_[2]}

private theorem Plan.IntegralTurns.show_at (h : d.IntegralTurns base l q x)
    (land : ∀ s ∈ d.inputs, Aligned s.shot p q) :
    Shows X (d.basis base) p q x :=
  shows_of_turns (d.aligned_issued p q land).1 fun n => (h.shows base n).1

/-- Retain the same child turns and integral edge squares when changing
the diagonal. The arithmetic return remains fixed throughout. -/
theorem Plan.IntegralTurns.change_diagonal (h : d.IntegralTurns base l q x)
    (land : ∀ s ∈ d.inputs, Aligned s.shot p q) :
    d.IntegralTurns base p q x := by
  induction d with
  | fuel s => exact h.show_at base land
  | plus a b left right =>
    obtain ⟨u, v, hu, hv, sum⟩ := h.2
    exact ⟨h.show_at base land, u, v,
      left hu (fun _ hs => land _ (List.mem_append_left _ hs)),
      right hv (fun _ hs => land _ (List.mem_append_right _ hs)), sum⟩
  | map a f hf epi child | comap a f hf epi child =>
    obtain ⟨u, hu, square⟩ := h.2
    exact ⟨h.show_at base land, u, child hu land, square⟩

namespace Ordinary

variable {K : IntermediateField ℚ ℂ} {D : Desk K → Prop} {d₀ E : Subtype D}
    {N : Generators d₀} {B : Tests N}

/-- No equality of endpoints or field evaluations is necessary. -/
theorem aligned_at_diagonal {s : Input E.1.A (EmbeddingReturn E.1)}
    (h : admissible d₀ B.selection E s) (p q : EmbeddingReturn E.1) :
    Aligned s.shot (atLanding p) q :=
  fun n => (aligned_of_admissible h p n).trans (s.seed.ratio_eq p q n)

/-- One family of integral turns at the expansion point works at every
diagonal observation. The observation can be chosen after the family. -/
theorem LivePlan.integral_at_all (s : LivePlan (admissible d₀ B.selection) E)
    (q : EmbeddingReturn E.1) :
    ∃ x, ∀ p, s.plan.IntegralTurns (fun _ => 1) (atLanding p) q x := by
  obtain ⟨x, hx⟩ := s.integral_landing (B := B) q q rfl
  exact ⟨x, fun p => hx.change_diagonal _ fun a ha =>
    aligned_at_diagonal (s.allowed a ha) p q⟩

end Ordinary
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
