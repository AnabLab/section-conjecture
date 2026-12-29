import SectionConjecture.LogBound.JointPlan.Centres.AmbientColumnPrice
import SectionConjecture.LogBound.JointPlan.Centres.PathFrameError
import SectionConjecture.LogBound.SeedEstimates.DisplacementLanding

/-!
# Moving comparisons at a landing

The same estimate works for an unchanged window and for a rebase
from the finite set of local paths. The displaced tapes are precisely
the ones read at the beginning of the controlled leg.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.WireSide

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows Matrix
open FlagInterpolation MarkedWires PeriodFlags

variable {W : FI} {h d R : ℕ} {band : CentralBand} (a : WireSide W h d R band)

theorem movingColumns_of_path {D δ K : ℝ} (hD : 1 ≤ D) {g : GL W.α ℂ}
    (change : g = 1 ∨ ∃ z : Fin h → ℤ, g = a.basis.pathGL (translateGL d z) ∧ a.pathCost z ≤ D)
    {M N : BlockFrame W.α} {F : Tape ℂ W.α} (read : push g.val M.tape = F)
    (deg : N.degree = M.degree) (bound : M.Bounded K)
    (diff : ∀ i j, ‖N.mat i j - M.mat i j‖ ≤ δ) :
    MovingColumns F (push g.val N.tape) (D * δ) (D * K) := by
  rcases change with e | ⟨z, e, hz⟩
  · rw [e, Units.val_one, push_one] at read ⊢
    refine ⟨M, N, deg, read, rfl, ?_, ?_⟩
    · intro i j
      have le := le_mul_of_one_le_left ((norm_nonneg _).trans (bound i j).1) hD
      exact ⟨(bound i j).1.trans le, (bound i j).2.trans le⟩
    · intro i j
      exact (diff i j).trans (le_mul_of_one_le_left ((norm_nonneg _).trans (diff i j)) hD)
  · rw [e] at read ⊢
    refine ⟨a.pathFrame z M, a.pathFrame z N, deg, (a.pathFrame_tape z M).trans read,
      a.pathFrame_tape z N, ?_, ?_⟩
    · intro i j
      have le := mul_le_mul_of_nonneg_right hz ((norm_nonneg _).trans (bound i j).1)
      exact ⟨(a.pathFrame_bounded z bound i j).1.trans le,
        (a.pathFrame_bounded z bound i j).2.trans le⟩
    · intro i j
      exact (a.pathFrame_diff z diff i j).trans
        (mul_le_mul_of_nonneg_right hz ((norm_nonneg _).trans (diff i j)))

end SectionConjecture.LogBound.JointPlan.Centres.WireSide

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags DigitWindows
open Transport Period OrdinaryTree JointPlan.Centres WireSide PeriodFlags MarkedWires
open FlagInterpolation (Tape push)

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {E : Subtype P} {ok : Inputs P} (s : LivePlan ok E)
    {ι : Type} [Finite ι] {π : MvPolynomial ι ℚ →+* E.1.A} {onto : Function.Surjective π}
    (win : Bare.Window (s.table π onto) s.plan)
    {h d R : ℕ} {H : FlagData K h} {t : FrameData H d R} (c : JetChart t E.1)
    {W : Set E.1.Mark} {a b : s.root.n.α → ℤ} {C K₀ D : ℝ}
    {M L : EmbeddingReturn E.1 → BlockFrame s.root.n.α}

set_option maxHeartbeats 400000 in
theorem LivePlan.displacement_columns {band : CentralBand} (side : WireSide s.root.n h d R band)
    (hD : 1 ≤ D) (change : win.b = 1 ∨ ∃ z : Fin h → ℤ,
      win.b = side.basis.pathGL (translateGL d z) ∧ side.pathCost z ≤ D)
    (window : win.W = {v | v.y ∈ W})
    (deg : ∀ x, (M x).degree = a ∧ (L x).degree = b)
    (tapes : ∀ x : EmbeddingReturn E.1, x.y ∈ W →
      (M x).tape = s.activeAtMark x ∧ (L x).tape = quiescent (s.root.shot x).H)
    (bound : ∀ x : EmbeddingReturn E.1, x.y ∈ W → (M x).Bounded K₀ ∧ (L x).Bounded K₀)
    (leg : C(unitInterval, E.1.Mark)) (start : leg 0 ∈ W)
    {v : EmbeddingReturn E.1} {F G : Tape ℂ s.root.n.α} (land : win.Lands v F G)
    (cost : c.LegCost (D := E) M C leg v ∧ c.LegCost (D := E) L C leg v)
    (u : EmbeddingReturn E.1) (hu : u.y = leg 0) :
    let δ := D * (C * ‖c.ordinarySlots (leg 1) - c.ordinarySlots (leg 0)‖)
    ∃ X Y : Tape ℂ s.root.n.α, win.Lands u X Y ∧
      MovingColumns F X δ (D * K₀) ∧ MovingColumns G Y δ (D * K₀) := by
  obtain ⟨f, g, actual, dm, dl, bm, bl, em, el⟩ :=
    s.displacement_landings win c window deg tapes bound leg start land cost u hu
  exact ⟨_, _, actual, side.movingColumns_of_path hD change f dm bm em,
    side.movingColumns_of_path hD change g dl bl el⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
