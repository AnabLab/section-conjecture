import SectionConjecture.LogBound.SeedEstimates.ColdLevels
import SectionConjecture.LogBound.SeedEstimates.RouteSection
import SectionConjecture.LogBound.SeedEstimates.PreparedTilt

/-!
# Reading all references from one horizontal factor

Trmark 7–31, 188–211 and 345–346. The plan of the moving wires stays
fixed when the reference point changes. Its root acts on the same
rational space. Each reference can choose its own integral marking,
clearing factors and basis of the adjusted lattice.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Matrix Transport

attribute [local instance] Clarity.holds

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {ok : Inputs P} {D : Subtype P} {s : LivePlan ok D}
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : Panel 2 D.1 I} {F : ModuleFlag K I} {Y : Panel 2 D.1 J} {G : ModuleFlag K J}
    {p : CentralPlan ok D X F s} {q : CentralPlan ok D Y G s}

/-- The ordered input action depends only on the live plan, even for
different output panels. Close the route once for both systems. -/
theorem CentralPlan.source_tr_eq (p : CentralPlan ok D X F s) (q : CentralPlan ok D Y G s)
    (v w : D.1.Mark) (r : D.1.Route (D.1.loc v) (D.1.loc w)) :
    p.source.tr v w r = q.source.tr v w r := by
  obtain ⟨u, hu⟩ := Motion.route_return v w r
  exact (hu p.source.toArithmeticSystem).trans (((p.root_move u 0).symm.trans
    (q.root_move u 0)).trans (hu q.source.toArithmeticSystem).symm)

namespace CentralPlan.ArithmeticMarking

local notation "lift₂" => GeneralLinearGroup.map (algebraMap ℤ_[2] ℚ_[2])
local notation "base₂" => GeneralLinearGroup.map (algebraMap ℚ ℚ_[2])
local notation "red" => fun n : ℕ => GeneralLinearGroup.map (PadicInt.toZModPow (p := 2) n)

variable (a : p.ArithmeticMarking)

/-- In the original stable basis the turn is conjugate to the input
action of every other presentation of this plan. -/
theorem reference_turn (q : CentralPlan ok D Y G s) (v w : D.1.Mark)
    (r : D.1.Route (D.1.loc v) (D.1.loc w)) :
    lift₂ (a.input v w r) =
      base₂ a.frame⁻¹ * q.source.tr v w r * (base₂ a.frame⁻¹)⁻¹ := by
  rw [← p.source_tr_eq q, map_inv, inv_inv, mul_assoc, ← a.square, inv_mul_cancel_left]

/-- The extra precision for a specified reference is constant before
the paths, endpoint marks and requested depth are given. -/
theorem reference_depth (b : q.ArithmeticMarking)
    {W : Type} [Fintype W] [DecidableEq W] {m n : ℕ}
    (basis : Module.Basis W ℤ (b.adjusted m n)) (hm : 0 < m) (hn : 0 < n) :
    ∃ c : ℕ, ∀ (l : ℕ) (v w : D.1.Mark) (r t : D.1.Route (D.1.loc v) (D.1.loc w)),
      red (l + (↑(m * n) : ℤ_[2]).valuation + c) (a.input v w r) =
        red (l + (↑(m * n) : ℤ_[2]).valuation + c) (a.input v w t) →
      red l (b.markedMatrix basis v w r) = red l (b.markedMatrix basis v w t) := by
  obtain ⟨c, hc⟩ := b.turn_depth a.frame⁻¹ basis hm hn
  exact ⟨c, fun l v w r t => hc l v w r t _ _
    (a.reference_turn q v w r) (a.reference_turn q v w t)⟩

/-- A single level allowance works for every prepared reference at this
stage. The references can have different integral output coordinates.
Both routes in each comparison have the prescribed endpoint marks. -/
theorem references_depth {T : Type} [Finite T] {h d R : ℕ}
    {Z : T → Panel 2 D.1 (PeriodFlags.Ix h d R)}
    {H : T → ModuleFlag K (PeriodFlags.Ix h d R)}
    {plans : ∀ i, CentralPlan ok D (Z i) (H i) s} (refs : ∀ i, PreparedTilt (plans i)) :
    ∃ c : ℕ, ∀ (i : T) (l n : ℕ), l + c ≤ n →
      ∀ (v w : D.1.Mark) (r t : D.1.Route (D.1.loc v) (D.1.loc w)),
      red n (a.input v w r) = red n (a.input v w t) →
      let b := (refs i).cols
      red l (b.a.markedMatrix b.b v w r) = red l (b.a.markedMatrix b.b v w t) := by
  choose c hc using fun i => a.reference_depth (refs i).cols.a (refs i).cols.b
    (refs i).cols.hm (refs i).hn
  let loss (i : T) := (↑((refs i).cols.m * (refs i).cols.n) : ℤ_[2]).valuation + c i
  obtain ⟨k, hk⟩ := (Set.finite_range loss).bddAbove
  refine ⟨k, fun i l n hle v w r t eq => hc i l v w r t ?_⟩
  have le : l + loss i ≤ n :=
    (Nat.add_le_add_left (show loss i ≤ k from hk (Set.mem_range_self i)) l).trans hle
  rw [Nat.add_assoc]
  ext j k
  have e := congrArg (fun g : GL s.root.n.α (ZMod (2 ^ n)) => g.val j k) eq
  simpa only [GeneralLinearGroup.map_apply, Matrix.map_apply, PadicInt.cast_toZModPow _ _ le]
    using congrArg (ZMod.cast (R := ZMod (2 ^ (l + loss i)))) e

end CentralPlan.ArithmeticMarking
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
