import SectionConjecture.LogBound.JointPlan.Centres.MovingPathFrames
import SectionConjecture.LogBound.JointPlan.Centres.MovingBounds
import SectionConjecture.LogBound.SeedEstimates.MarkedLanding
import SectionConjecture.LogBound.SeedEstimates.WindowPathChange

/-!
# A uniform bound for the local choices of origin

Bound both moving flags at an ordinary landing before translating them.
Only finitely many offsets occur. Neither the chosen representative nor
the auxiliary scalar frames enter the enlargement of the bound.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Bare.Window

open OAI.AlgebraicGeometry.ZilberPink Availability Nonstandard Grid ValuedLattice
open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows Matrix
open MarkedSystems FormalFlags FlagInterpolation MarkedWires
open JointPlan.Centres JointPlan.Centres.Restriction JointPlan.Centres.WireSide
open MeasuredFlags
open scoped Alphabet

variable {S P ι : Type} [CommRing S] [Tangent.Current] [Finite ι]
    {D : Bare S P ι} {d : Plan D.φ D.root.n D.root.shot D.root.flag}
    {h t R : ℕ} {band : CentralBand} (a : WireSide D.root.n h t R band)

theorem finite_path_bounds {T : ℝ} (hT : 1 ≤ T)
    {offsets : Set (Fin h → ℤ)} (finite : offsets.Finite) :
    ∃ B : ℝ, 1 ≤ B ∧ T ≤ B ∧
      ∀ (w : D.Window d), w.Specializes → ∀ p ∈ w.W, ∀ {I X O : FI},
        (∀ Q : BlockBases (systems D.root.n h t R I X O),
          w.Lands p Q.moving.tape Q.dormantMoving.tape →
            a.MovingSimultaneous Q.moving T ∧ a.MovingSimultaneous Q.dormantMoving T) →
        ∀ z ∈ offsets, ∀ Q : BlockBases (systems D.root.n h t R I X O),
          (w.rebase (a.basis.pathGL (PeriodFlags.translateGL t z))).Lands p
              Q.moving.tape Q.dormantMoving.tape →
            a.MovingSimultaneous Q.moving B ∧ a.MovingSimultaneous Q.dormantMoving B := by
  obtain ⟨C, hC⟩ := (finite.image (fun z => a.pathCost z * T)).bddAbove
  refine ⟨max T C, hT.trans (le_max_left _ _), le_max_left _ _, ?_⟩
  intro w sw p hp I X O bound z hz Q land
  obtain ⟨N, _, _, ordinary⟩ := w.choose_landing (I := I) (X := X) (O := O)
    (h := h) (t := t) (r := R) sw hp Q.scalar Q.dormantScalar
  obtain ⟨u, v⟩ := bound N ordinary
  have changed := w.rebase_lands (a.basis.pathGL (PeriodFlags.translateGL t z)) ordinary
  have cost : a.pathCost z * T ≤ max T C :=
    (hC (Set.mem_image_of_mem _ hz)).trans (le_max_right _ _)
  exact ⟨(u.pathChange (G := Q.moving) z (land.active.trans changed.active.symm)).mono cost,
    (v.pathChange (G := Q.dormantMoving) z (land.dormant.trans changed.dormant.symm)).mono cost⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Bare.Window
