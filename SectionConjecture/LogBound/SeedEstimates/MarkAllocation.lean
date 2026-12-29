import SectionConjecture.LogBound.SeedEstimates.GradeTicket
import SectionConjecture.LogBound.SeedEstimates.SpinSheet

/-!
# Keep the allocation while varying the mark

Trmark 299–318, 372–378. Each index may have a different collection of
marks. The seats, their grades and the issued page depend on the index
alone. The opening and measured turn can depend on the mark.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.OrdinaryTree.LeafSeat

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds
open Nonstandard Grid PadCalculus Transport Wire Wire.Register ValuedLattice
open MarkedSystems FormalFlags Schanuel Circuit HodgeBounds MarkedWires Arena DigitWindows
open scoped Grid

variable {J : Type} {I : J → FI} {R : J → ℕ → Type} {band : ℕ → Region}
    {n : FI} (N : ℕ → Type) (s : LeafSeat I R band n)

/-- Reuse the original seat at every mark of the same index. -/
def perMark : LeafSeat I R (fun t : Σ i, N i => band t.1) n :=
  ⟨s.block, s.index, fun t => s.grade t.1⟩

variable [Nonempty (Σ k, N k)]

/-- Pair an internal mark with its own index. -/
def markIndex [M : World] (i : ★ℕ) (ν : ★(N i)) : ★(Σ k, N k) :=
  ☆((⟨i, ν⟩ : Σ k, N k))

theorem perMark_placed :
    ∀ᵂ M, ∀ [Arith M] [BandRules M] [AutWorld M] {j : Ix} (e : j = ☆n)
      (i : ★ℕ) (ν : ★(N i)) (f : ★(HodgeState.Flags (cols I) R)),
      placed e (s.perMark N) (markIndex N i ν) f = placed e s i f := by
  eventually M =>
  intro _ _ _ j e i ν f
  unfold placed
  congr 1
  unfold smooth markIndex
  transfer +merge
  rfl

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.OrdinaryTree.LeafSeat
