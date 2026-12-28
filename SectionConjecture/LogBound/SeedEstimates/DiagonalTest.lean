import SectionConjecture.LogBound.SeedEstimates.OnWindow
import SectionConjecture.LogBound.SeedEstimates.RequestTable
import SectionConjecture.LogBound.SeedEstimates.LivePlan
import SectionConjecture.LogBound.Active.Indices

/-!
# Simultaneous diagonal readings at the retained indices

The order of the expression fixes finitely many thresholds. The set of
markings at a retained index may grow. The compact set controls every
marking in the chosen slot at once.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Matrix HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Transport Period Nonstandard Grid PadCalculus OrdinaryTree SeedCategory FlagRealization
open FlagInterpolation hiding ht Maps
open Wire Wire.Register ValuedLattice Schanuel Circuit MarkedWires Arena DigitWindows LeafSeat
open CircleSeed M5 Active ScalarCopy.Labels JointPlan.DiskCentre ArchSlice
open Presentation CAT VolumeComparison Seating SeedCompilation Adapter LimitStates
open Transport.PeriodCalibration
open Active.Stage Requests
open scoped LaurentSeries Alphabet Grid

universe z v v'

variable {K : IntermediateField ℚ ℂ} {Z : SystemData} [Tangent.Current]
    {D₀ : Desk K} {d E : Subtype (principal D₀)} {N : Generators d} {B : Tests N}
    {j : Pass d.1 Z.X.H}

variable {ι : Type} [Finite ι]

namespace LivePlan

variable (s : LivePlan (admissible d B.selection) E)
    {π : MvPolynomial ι ℚ →+* E.1.A} {onto : Function.Surjective π}




theorem diagonal_test {W : Set E.1.Mark} (hW : IsCompact W)
    (ρ : ℕ → EmbeddingReturn E.1) (retained : Set ℕ)
    (mem : ∀ i ∈ retained, (ρ i).y ∈ W)
    {A : ℕ → Type} (ℓ : ℕ → PrescribedBranch ℂ)
    (y : ∀ i, A i → s.plan.tree.Code → EmbeddingReturn E.1)
    (same : ∀ i ∈ retained, ∀ ν a, (y i ν a).y = (ρ i).y) :
    let req := requests.{z,v} (B := B) s.plan s.allowed
    let ass := fun a => at_code.{z,v} (B := B) s.plan s.allowed a
    ∀ᵂ M, ∀ i : ★ℕ, test retained i →
      Huge ☆((ℓ i).S true) → Huge ☆((ℓ i).S false) →
      test {i | ∀ ν a, let w := y i ν a
        ((ass a).2.atArcs ((req a).arcsAt (ℓ i) w)).Home (ℓ i)
          ((ass a).1.direct (ℓ i) (atLanding w)) ((ass a).1.direct (ℓ i) (atLanding w))} i := by
  intro req ass
  choose t bound using fun a => (ass a).2.on_window W hW
  obtain ⟨T, hT⟩ := (Set.finite_range t).bddAbove
  eventually M =>
  intro i hi h₁ h₂
  have ht := ‡(limited_fixed T)
  have hs := ht.lt h₁
  have hd := ht.lt h₂
  unfold test at *
  transfer +merge [hi, hs, hd]
  intro ν a
  have small : t a ≤ T := hT ⟨a, rfl⟩
  exact bound a (ℓ i) (small.trans_lt hs) (small.trans hd.le) (y i ν a)
    (by rw [same i hi ν a]; exact mem i hi)

end LivePlan
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
