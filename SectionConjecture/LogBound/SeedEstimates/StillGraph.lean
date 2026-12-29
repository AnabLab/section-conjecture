import SectionConjecture.LogBound.SeedEstimates.ReadGraph
import SectionConjecture.LogBound.SeedEstimates.CentreMeasure

/-!
# Read the actual central diagram at a still root

The two flags at the top are the analytic flag and the displaced
dormant flag. The output matrix records the arithmetic return even
when all the spins at this pick are trivial.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus Transport Wire Wire.Register ValuedLattice OrdinaryTree
open FlagInterpolation hiding ht Maps
open scoped LaurentSeries

universe z

variable [M : World] [Arith M] [BandRules M] [AutWorld M] {S : Transport.Scale}

/-- Retain the source and target changes and the issued relation at once. -/
theorem ReadsGraph.still {Ctr : Type z} {pk : Ctr → S.Pick} {Φ : NodeFrames S Ctr}
    {Z : CentreMatrix S Ctr} {a : ★ Arena} {t : Temp} {β : ★ℝ} {v m : ℕ} {N : ℕ → ℕ}
    {b : RegisterModel (sLog S.k) a t} {d : Measure S.k β v N b.toValuedLattice} {K : Band}
    {c : Ctr} {w : β ∈ Set.Icc S.b₀ S.b₁} {L : Type} {ph : L → S.Phase β}
    {B : Wire} {x : L → B.Register a} {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
    {X : ComparisonFamily S.diagram I} {F : ModuleFlag S.K⸨X⸩ I} {D : S.Pick → GL I (★ℝ)}
    {s : Hom B B} {P : GL I (★ℤ_[2])} {A V : Wire} {code : ★(A.W → V.W → Prop)}
    (read : ReadsGraph (b := b) d K s P 1 code x
      (fun j => bettiCase (atCentre X (Z c X)) (Φ c X F D (ph j).s) D ⟨pk c, β, w, ph j⟩)
      (fun j => X.across (pk c) (ph j).turn (pk c) 0))
    (cost : centreCosts pk Φ Z X F D m) (fixed : X.Still) :
    let U (j : L) : Case I := ⟨Φ c X F D (ph j).s, quiescent (Z c X), D (pk c)⟩
    (∀ j, (U j).Good S.k) ∧ ReadsGraph (b := b) d K s P 1 code x U (fun _ => 1) := by
  intro U
  have eq (j : L) :
      bettiCase (atCentre X (Z c X)) (Φ c X F D (ph j).s) D ⟨pk c, β, w, ph j⟩ = U j := by
    simp only [U, bettiCase, atCentre, fixed.spin, Units.val_one, push_one]
  have move (j : L) : X.across (pk c) (ph j).turn (pk c) 0 = 1 := by
    rw [ComparisonFamily.across, fixed.move (pk c) (ph j).turn 0, mul_inv_cancel]
  rw [funext eq, funext move] at read
  refine ⟨fun j => ?_, read⟩
  rw [← eq]
  exact (cost c w (ph j)).good

end SectionConjecture.LogBound.SeedEstimates.CircleSeed
