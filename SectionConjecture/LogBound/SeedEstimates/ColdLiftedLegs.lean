import SectionConjecture.LogBound.SeedEstimates.ColdLegFrame
import SectionConjecture.LogBound.SeedEstimates.LiftedFrameLegs

/-!
# Use the same lifted paths for every cold coordinate choice

Changing the constant columns preserves the actual cover, both legs,
the compact set and the landing tests. Only the frame matrices and
their bounds are changed.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Period OrdinaryTree JointPlan.Centres WireSide PeriodFlags
open SAV AV Vertical TorusCharts

variable {K : IntermediateField ℚ ℂ} {Pd : Desk K → Prop} {D D₀ : Subtype Pd}
    {h d R : ℕ} {H : FlagData K h} {t : FrameData H d R}
    [Tangent.Current] {N : Generators D₀} {B : Tests N} {ι : Type} [Finite ι]
    {k : Type} [Field k] [IsAlgClosed k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    {G : AbVar k} {n : ℕ} {V : Vertical.Family G n} {O : OriginChart G}
    {T : V.B k} {τ : Type} {U : ScalarChart (V := V) T τ}
    {sec : V.Normalized O} (P : U.Pullback sec)
    {A : Type} [CommRing A] [Algebra (Localization.Away U.h) A]
    [Module.Finite (Localization.Away U.h) A] [Algebra.Etale (Localization.Away U.h) A]
    [Module.Free (Localization.Away P.d) (P.Cover A)]
    [Module.Finite (Localization.Away P.d) (P.Cover A)]
    [Algebra.Etale (Localization.Away P.d) (P.Cover A)]

variable {s : LivePlan (admissible D₀ B.selection) D}
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : Panel 2 D.1 I} {F : ModuleFlag K I}
    {p : CentralPlan (admissible D₀ B.selection) D X F s}
    {C : Matrix s.root.n J ℚ} (cold : ColdCoordinates p C)

set_option maxHeartbeats 400000 in
/-- Specialize `lifted_frame_open` on the original live plan and apply
this lemma after the integral display and its rational columns have been chosen. -/
theorem ColdCoordinates.lifted_legs {π : MvPolynomial ι ℚ →+* D.1.A}
    {onto : Function.Surjective π} {ι₀ : D.1.A →+* A}
    {chart : JetChart t D.1} {x : D.1.A} {a b : s.root.n.α → ℤ}
    (raw : JetChart.LiftedFrameBound (P := P) chart s π onto ι₀ x a b) :
    JetChart.LiftedFrameBound (P := P) chart cold.live π onto ι₀ x
      (a ∘ cold.numbering.symm) (b ∘ cold.numbering.symm) := by
  intro r good reg existsPlace
  obtain ⟨L, fl, y, W, tests, ε, cost, M, M', hw, comp, hr, pos, hc,
    deg, tapes, ⟨K₀, hk, bound⟩, paths⟩ := raw r good reg existsPlace
  refine ⟨L, fl, y, W, tests, ε, cold.legFactor * cost,
    (fun v => cold.legFrame (M v)), (fun v => cold.legFrame (M' v)), hw, comp, hr, pos,
    one_le_mul_of_one_le_of_one_le cold.legFactor_ge hc, ?_, ?_,
    ⟨cold.legFactor * K₀, one_le_mul_of_one_le_of_one_le cold.legFactor_ge hk, ?_⟩, ?_⟩
  · intro v
    exact ⟨congrArg (fun d => d ∘ cold.numbering.symm) (deg v).1,
      congrArg (fun d => d ∘ cold.numbering.symm) (deg v).2⟩
  · intro v hv
    let f := FlagInterpolation.push (cold.q.β.map (algebraMap ℚ ℂ))
    exact ⟨(cold.legFrame_tape (M v)).trans
      ((congrArg f (tapes v hv).1).trans (cold.active v).symm),
      (cold.legFrame_tape (M' v)).trans
        ((congrArg f (tapes v hv).2).trans (cold.dormant v).symm)⟩
  · intro v hv
    exact ⟨cold.legFrame_bounded (bound v hv).1, cold.legFrame_bounded (bound v hv).2⟩
  · intro ψ ground
    obtain ⟨V₀, op, near, lift⟩ := paths ψ ground
    refine ⟨V₀, op, near, ?_⟩
    intro Q i z f g hf hj hg φ
    obtain ⟨ρ, m, l, q, cq, left, right, join, inside, final, control, ⟨u⟩, ⟨v⟩⟩ :=
      lift Q i z f g hf hj hg
    refine ⟨ρ, m, l, q, cq, left, right, join, inside, final, fun e =>
      ⟨cold.legFrame_cost (control e).1, cold.legFrame_cost (control e).2⟩, ?_, ?_⟩
    · exact ⟨⟨u.path, u.continuous, u.start, u.above, u.endpoint, u.finish, u.marked⟩⟩
    · exact ⟨⟨v.path, v.continuous, v.start, v.above, v.endpoint, v.finish, v.marked⟩⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
