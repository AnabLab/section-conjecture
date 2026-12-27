import SectionConjecture.LogBound.SeedEstimates.ReadStage
import SectionConjecture.LogBound.SeedEstimates.StageCosts
import SectionConjecture.LogBound.SeedEstimates.PlanMinors

/-!
# The prescribed readings of the root and all fuel occurrences

The same marked argument is used in every branch of the sum. An arrow leaves
the fuel list and its order intact. Only the punctured readings are identified
here. The value of the saturated flag at the centre is handled separately.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration Nonstandard Grid Transport
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open OrdinaryTree
open NodeFrame
open scoped LaurentSeries

universe v

variable {R P : Type} [CommRing R] [Tangent.Current] {φ : P → R →+* ℂ}
    {m n : FI} {B : P → PointComparison m} {C : P → PointComparison n}
    {F : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ m}
    {G : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ n}

/-- The two adjacent periods for each arrow, on the one marked window. -/
def Plan.periods (d : Plan φ m B F) (W : Set P) : Prop := by
  induction d with
  | fuel => exact True
  | plus _ _ p q => exact p ∧ q
  | @map _ _ X Y _ _ _ _ _ p | @comap _ _ X Y _ _ _ _ _ p =>
    exact p ∧ PeriodBound X W ∧ PeriodBound Y W

/-- The ordinary fuel flag at its original address, before transfer. -/
def Plan.fuelRead (d : Plan φ m B F) :
    d.Charts → d.Curves → d.tree.Code → P → ℂ → Σ k : FI, ModuleFlag ℂ k := by
  induction d with
  | fuel s => exact fun l u _ y z => ⟨s.n, (Plan.fuel (φ := φ) s).read l u y z⟩
  | plus _ _ a b => exact fun l u => Sum.elim (a l.1 u.1) (b l.2 u.2)
  | map _ _ _ _ p | comap _ _ _ _ p => exact p

section

variable [M : World] [Arith M] [BandRules M] [AutWorld M] {S : Transport.Scale}
    {s : Stage R P S} {Ctr : Type v} {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
    {X : ComparisonFamily S.diagram I} {A : ModuleFlag S.K⸨X⸩ I} {D : S.Pick → GL I (★ℝ)}

/-- An assignment at the output of a subtree in its actual stage frame. -/
def Plan.plays (d : Plan φ m B F) (l : d.Charts) (u : d.Curves) (y : Ctr → ★P)
    (X : ComparisonFamily S.diagram I) (A : ModuleFlag S.K⸨X⸩ I) (D : S.Pick → GL I (★ℝ))
    (Φ : NodeFrames S Ctr) : Prop :=
  ∀ (c : Ctr) (z : ★ℂ), z ≠ 0 → ∃ H : iFlt ℂ I,
    d.isRead l u (y c) z H ∧ Φ c X A D z = asFlt ℂ I H

/-- The same assertion at every leaf, including every repeated occurrence. -/
def Plan.atFuel (d : Plan φ m B F) (l : d.Charts) (u : d.Curves) (y : Ctr → ★P)
    (ev : Evaluation s.realizes d.tree X A D) (Φ : d.tree.VertexFrames S Ctr) : Prop :=
  ∀ (r : d.tree.Code) (c : Ctr) (z : ★ℂ), z ≠ 0 → ∃ H : iFlt ℂ (ev.node r).J,
    ☆((⟨⬡(ixOf (ev.node r).J), H⟩ : Σ k : FI, ModuleFlag ℂ k) =
      d.fuelRead l u r ⬡(y c) z) ∧
    d.tree.leafFlags Φ ev.node r c z = asFlt ℂ (ev.node r).J H

end
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
