import SectionConjecture.LogBound.SeedEstimates.GeometricTree

/-!
# Postorder of the arrows in a geometric evaluation

Counting unary operations in the underlying tree identifies the split
between the arrows of the two summands, even when a subtree is repeated.
A map or comap contributes its single arrow at the end.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid Transport OrdinaryTree
open scoped LaurentSeries

/-- Restrict an order-preserving comparison to both summands. -/
theorem split_order {α β : Type*} {r : α → β → Prop} {a b : List α} {c d : List β}
    (h : List.Forall₂ r (a ++ b) (c ++ d)) (he : a.length = c.length) :
    List.Forall₂ r a c ∧ List.Forall₂ r b d := by
  constructor
  · simpa only [← he, List.take_left] using List.forall₂_take_append _ _ _ h
  · simpa only [← he, List.drop_left] using List.forall₂_drop_append _ _ _ h

/-- Separate the last arrow from the comparisons in the child tree. -/
theorem last_order {α β : Type*} {r : α → β → Prop} {a : List α} {c : List β}
    {x : α} {y : β} (h : List.Forall₂ r (a ++ [x]) (c ++ [y])) :
    List.Forall₂ r a c ∧ r x y := by
  have he : a.length = c.length := by simpa using h.length_eq
  obtain ⟨hac, hxy⟩ := split_order h he
  exact ⟨hac, by cases hxy with | cons h _ => exact h⟩

private def arrowCount {T : Type*} : OrdinaryTree T → ℕ
  | .fuel _ _ => 0
  | .plus a b => arrowCount a + arrowCount b
  | .map a _ | .comap _ a => arrowCount a + 1
  | .reframe _ a => arrowCount a

variable {R P : Type} [CommRing R] [Tangent.Current]
  {φ : P → R →+* ℂ} {n : FI} {B : P → PointComparison n}
  {Y : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ n}

private theorem plan_count (d : Plan φ n B Y) : d.arrows.length = arrowCount d.tree := by
  induction d with
  | fuel => rfl
  | plus a b ha hb =>
    change (a.arrows ++ b.arrows).length = _
    rw [List.length_append, ha, hb]
    rfl
  | map a _ _ _ ha | comap a _ _ _ ha =>
    change (a.arrows ++ [_]).length = _
    rw [List.length_append, ha]
    rfl

variable [M : World] [Arith M] [BandRules M] [AutWorld M] {S : Transport.Scale}
  {u : Stage R P S} {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
  {X : ComparisonFamily S.diagram I} {F : ModuleFlag S.K⸨X⸩ I} {D : S.Pick → GL I (★ℝ)}

private theorem eval_count {t : OrdinaryTree (Input R P)}
    (ev : Evaluation u.realizes t X F D) : (evaluatedArrows ev).length = arrowCount t := by
  induction ev with
  | fuel => rfl
  | plus a b ha hb =>
    change (evaluatedArrows a ++ evaluatedArrows b).length = _
    rw [List.length_append, ha, hb]
    rfl
  | map a _ _ _ _ ha | comap a _ _ _ _ ha =>
    change (evaluatedArrows a ++ [_]).length = _
    rw [List.length_append, ha]
    rfl
  | reframe _ _ ha => exact ha

/-- For every realization of the tree the list of arrows has its prescribed length. -/
theorem Plan.arrow_count (d : Plan φ n B Y) (ev : Evaluation u.realizes d.tree X F D) :
    d.arrows.length = (evaluatedArrows ev).length :=
  (plan_count d).trans (eval_count ev).symm

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
