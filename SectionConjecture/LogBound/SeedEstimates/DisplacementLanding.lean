import SectionConjecture.LogBound.SeedEstimates.PairedLegControl
import SectionConjecture.LogBound.SeedEstimates.MarkedLanding

/-!
# Recover the two moving frames from a controlled second leg

The ideal nomination is at the end of the leg. The arithmetic
representative is its starting point. The fixed table change applies
to both ends, so the two entry estimates can be used before or after
the local change of paths.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period OrdinaryTree JointPlan.Centres.WireSide PeriodFlags
open FlagInterpolation (Tape push push_mul)

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {E : Subtype P} {ok : Inputs P} (s : LivePlan ok E)
    {ι : Type} [Finite ι] {π : MvPolynomial ι ℚ →+* E.1.A} {onto : Function.Surjective π}
    (win : Bare.Window (s.table π onto) s.plan)
    {h d R : ℕ} {H : FlagData K h} {t : FrameData H d R} (c : JetChart t E.1)
    {W : Set E.1.Mark} {a b : s.root.n.α → ℤ} {C K₀ : ℝ}
    {M L : EmbeddingReturn E.1 → BlockFrame s.root.n.α}

set_option maxHeartbeats 400000 in
theorem LivePlan.displacement_landings (window : win.W = {v | v.y ∈ W})
    (deg : ∀ x, (M x).degree = a ∧ (L x).degree = b)
    (tapes : ∀ x : EmbeddingReturn E.1, x.y ∈ W →
      (M x).tape = s.activeAtMark x ∧ (L x).tape = quiescent (s.root.shot x).H)
    (bound : ∀ x : EmbeddingReturn E.1, x.y ∈ W → (M x).Bounded K₀ ∧ (L x).Bounded K₀)
    (leg : C(unitInterval, E.1.Mark)) (start : leg 0 ∈ W)
    {v : EmbeddingReturn E.1} {F G : Tape ℂ s.root.n.α} (land : win.Lands v F G)
    (cost : c.LegCost (D := E) M C leg v ∧ c.LegCost (D := E) L C leg v)
    (u : EmbeddingReturn E.1) (hu : u.y = leg 0) :
    push win.b.val (M v).tape = F ∧ push win.b.val (L v).tape = G ∧
    win.Lands u (push win.b.val (M u).tape) (push win.b.val (L u).tape) ∧
    (M u).degree = (M v).degree ∧ (L u).degree = (L v).degree ∧
    (M v).Bounded K₀ ∧ (L v).Bounded K₀ ∧
    (∀ i j, ‖(M u).mat i j - (M v).mat i j‖ ≤
      C * ‖c.ordinarySlots (leg 1) - c.ordinarySlots (leg 0)‖) ∧
    (∀ i j, ‖(L u).mat i j - (L v).mat i j‖ ≤
      C * ‖c.ordinarySlots (leg 1) - c.ordinarySlots (leg 0)‖) := by
  have read (x : EmbeddingReturn E.1) (hx : x.y ∈ W) :
      win.Lands x (push win.b.val (M x).tape) (push win.b.val (L x).tape) := by
    refine ⟨by rw [window]; exact hx, ?_, ?_⟩
    · rw [(tapes x hx).1, push_mul] <;> rfl
    · rw [(tapes x hx).2] <;> rfl
  have hv : v.y ∈ W := by
    have hv' := land.inside
    rw [window] at hv'
    exact hv'
  have hstart : u.y ∈ W := by rw [hu]; exact start
  refine ⟨(read v hv).active.trans land.active.symm, (read v hv).dormant.trans land.dormant.symm,
    read u hstart, (deg u).1.trans (deg v).1.symm, (deg u).2.trans (deg v).2.symm,
    (bound v hv).1, (bound v hv).2, ?_, ?_⟩
  · intro i j
    rw [norm_sub_rev]
    exact cost.1 u hu i j
  · intro i j
    rw [norm_sub_rev]
    exact cost.2 u hu i j

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
