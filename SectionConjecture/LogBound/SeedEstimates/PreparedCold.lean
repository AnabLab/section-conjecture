import SectionConjecture.LogBound.JointPlan.Centres.JointTransport
import SectionConjecture.LogBound.SeedEstimates.ColdRead

/-!
# The cold target in the prepared cyclic chart

At a cleared rational arrow keep the original column and the cold
target together. The clearing multiplies only the live part. The same
prepared permutation retains its second component on the whole band.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
namespace RationalRead.Cleared

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags DigitWindows
open JointPlan.Centres JointPlan.Centres.Restriction Transport RationalRead
open Nonstandard Grid ValuedLattice
open scoped Alphabet

variable {h d R : ℕ} {W : Type} [Fintype W] {J : FI}
    {a : RationalRead W (PeriodFlags.Ix h d R)}
    {b : (J.α → ℤ) →ₗ[ℤ] (W → ℚ)} (c : a.Cleared b)

local notation "Y" => PeriodFlags.Ix h d R

/-- Use the same integral witness in the rational comparison, reduction
and permutation. The chosen basis on the restriction is arbitrary. -/
theorem prepared_cold (l : c.cold.restriction.Basis) (K : Region)
    (x : J.α → ℤ) (z : Y → ℤ) (y : Y → ℚ) :
    a.Reads (b x) y ↔
      ∃ v : c.cold.restriction.U, v.val = Sum.elim x z ∧
        includeZ _ (c.cold.restriction.read v) = c.d • y + includeZ _ z ∧
        ∃ (hv : reduce K v.val ∈ l.allowed K) (k : Columns c.cold.restriction.forgotten.α K),
          ∀ g : AddAut (Columns Y K),
            Equiv.prodCongr g.toEquiv (Equiv.refl _) (l.prepared K ⟨_, hv⟩) =
              (g (reduce K (c.columns x + z)), k) := by
  rw [c.reads_cold x z y]
  constructor
  · rintro ⟨v, hv, eq⟩
    have h : reduce K v.val ∈ l.allowed K := (l.mem_allowed K _).mpr ⟨v, rfl⟩
    refine ⟨v, hv, eq, h, (l.prepared K ⟨_, h⟩).2, fun g => Prod.ext ?_ rfl⟩
    have he : c.cold.restriction.read v = c.columns x + z := by
      change c.cold.columns v.val = _
      rw [hv]
      rfl
    exact congrArg g ((l.jointRead_reduce K v h).trans (congrArg (reduce K) he))
  · rintro ⟨v, hv, eq, _⟩
    exact ⟨v, hv, eq⟩

end RationalRead.Cleared
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
