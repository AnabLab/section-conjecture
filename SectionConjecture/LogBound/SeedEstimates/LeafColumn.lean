import SectionConjecture.LogBound.SeedEstimates.CentreMeasure
import SectionConjecture.LogBound.SeedEstimates.GraphReadings

/-!
# The issued column at a displaced leaf

Trmark 372–378. The diagonal return has identity move at turn zero.
If D takes the issued seed to the observed seed and F is the fixed
matrix in the column, the measured vertex is therefore in frame D F.
This calculation includes the original hot anchor and works on one
common set of labels without selecting a label from it.
-/

set_option autoImplicit false

noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.OrdinaryTree

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus Transport Wire Wire.Register ValuedLattice
open FlagInterpolation hiding ht Maps
open Schanuel Circuit HodgeBounds MarkedWires Arena
open scoped LaurentSeries Alphabet

universe z

set_option maxHeartbeats 400000 in
/-- The input on the right of the hot anchor is the original geometric
observation. Its change D is in the relation, fixed before all labels. -/
theorem NoteAt.centre_column : ∀ᵂ M, ∀ [BandRules M] [AutWorld M] {S : Transport.Scale},
    ∀ {Ctr : Type z} {Tag : Type} {pk : Ctr → S.Pick} {ν : FuelNode S Tag}
      {Φ : NodeFrames S Ctr} {Z : CentreMatrix S Ctr} {d q m : ℕ},
      q ≤ m → centreCosts pk Φ Z ν.Y ν.G ν.E m →
      ∀ {a : ★ Arena} {t : Temp} {β : ★ℝ} (o : OrientationData S.k β a d)
        (width : rig.width = t.width) {K : Band}, t.lo = 0 → OrientationData.ComesFromEngine a →
      Wide S.k (OrientationData.margin m) K →
      ∀ (c : Ctr) (w : β ∈ Set.Icc S.b₀ S.b₁) {L : Type} (ph : L → S.Phase β)
        (x : L → Scale.Sm (ixOf ν.J)),
      BettiNode ν.Y (pk c) →
      (∀ j, ∃ A, NoteAt pk (diagonalNode ν (Z c ν.Y)) (fun y => Φ y ν.Y ν.G ν.E)
        d q c w (ph j) (x j) A) →
      ∀ (D P : GL ν.J (★ℤ_[2])) (F : Matrix ν.J ν.J (★ℤ_[2])),
      D.val * F = P.val →
      ReadsIn (o.toRegisterModel.recast t width)
        ((Hom.id (K.line ν.J)).prodMap (K.pMap D.val)) (K.pMap P.val)
        (fun z r => Hom.fst _ _ z = r ∧ Hom.snd _ _ z = K.pMap F r)
        (fun j => (hot a t (K.line ν.J)).pack (readout o.W K (x j)))
        (fun j => untwist (ν.Y.across (pk c) (ph j).turn (pk c) 0)
          (o.meter.run K (bettiCase (atCentre ν.Y (Z c ν.Y)) (Φ c ν.Y ν.G ν.E (ph j).s)
            ν.E ⟨pk c, β, w, ph j⟩))) := by
  eventually M =>
  intro _ _ S Ctr Tag pk ν Φ Z d q m hm co a t β o width K lo warm wide c w L ph x h notes D P F df
  have := o.giant
  have := o.giant'
  choose A note using notes
  let U j := bettiCase (atCentre ν.Y (Z c ν.Y)) (Φ c ν.Y ν.G ν.E (ph j).s)
    ν.E ⟨pk c, β, w, ph j⟩
  let g j : GL ν.J (★ℝ) := GeneralLinearGroup.map (Rat.castHom (★ℝ)) (A j)
  let V j := (U j).changeBy (g j)
  have cheap (j) : Both (Subpower S.k) (g j) := both_rat _
  have costV (j) : (V j).Costs S.k m := (co c w (ph j)).changeBy (cheap j)
  have lim (j) := (‡Scale.sailMove_regular ν.J (x j) (note j).1).2
  refine ReadsIn.into (i := ν.J) (j := ν.J) (b := o.toRegisterModel.recast t width)
    (d := o.meter) (K := K)
    (U := U) (V := V) (y := fun j => readout o.W K (x j))
    (G := fun j => ν.Y.across (pk c) (ph j).turn (pk c) 0) (H := fun j => Scale.sailMove (x j))
    (P := P) (Q := D) (f := fun j => (A j).val) (r := 1)
    wide (fun j => co c w (ph j)) costV (fun j => h.across _ _) lim MaxEntry.one
    (numer_dy F) ?_ ?_ (fun j => (U j).into_change o.meter.gap (cheap j))
    (ReadsIn.single (K.pMap_GL D).inj fun j => ?_)
  · rw [← Matrix.map_mul, df, Matrix.one_mul]
  · intro j
    rw [Matrix.mul_one]
    exact (note j).2.2.2.1
  · obtain ⟨reg, polar, ht, _, act, dorm⟩ := note j
    have near : (V j).NearCases S.k β (d + 3) (OrientationData.sample (x j) (V j).D) :=
      ⟨act, dorm, .refl _⟩
    rw [‡recentered]
    exact ‡seed o width lo warm reg polar (ht.trans (Nat.cast_le.mpr hm)) (costV j).gauge
      wide (costV j).good near rfl

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.OrdinaryTree
