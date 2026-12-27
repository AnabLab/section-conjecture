import SectionConjecture.LogBound.SeedEstimates.OrdinaryTreeReplay

/-!
# Betti bounds at the vertices of an evaluated plan

The period matrix is absent from the cases measured on a displaced
circle. Leave that component of `Sound` unrestricted. The rational
arrows then propagate the grading, spin and transport bounds without
a height hypothesis on the coefficient field.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.OrdinaryTree.Evaluation

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus Transport
open scoped LaurentSeries

universe u

variable [M : World] [Arith M] [BandRules M] [AutWorld M] {S : Transport.Scale}
    [Tangent.Current] {System : Type u} {realizes : Realizes S System} {T : OrdinaryTree System}
    {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
    {X : ComparisonFamily S.diagram I} {F : ModuleFlag S.K⸨X⸩ I} {D : S.Pick → GL I (★ℝ)}
    [Giant S.k]

/-- The evaluation controls the Betti data at every pick and the dyadic
transport between arbitrary picks and turns. -/
theorem betti_sound (ev : Evaluation realizes T X F D) :
    X.Sound (fun _ => True) (Poly S.k) Limited := by
  let : Alcove (fun _ : ★ℝ => True) :=
    { zero := trivial
      mono := fun _ _ _ => trivial
      add := fun _ _ _ _ => trivial
      one := trivial
      mul := fun _ _ _ _ => trivial }
  induction ev with
  | fuel ν valid _ _ =>
    obtain ⟨_, _, s, _⟩ := valid
    exact ⟨s.sound.casts, s.sound.H, fun _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩,
      s.sound.spin, s.sound.across⟩
  | plus _ _ ha hb => exact ha.sum hb
  | map _ _ hf hs _ ih => exact ih.of_surj (fun _ _ => trivial) hf hs
  | comap _ _ hf hi _ ih => exact ih.of_inj (fun _ _ => trivial) hf hi
  | reframe _ _ ih => exact ih

/-- Restrict the bounds to the chosen pick for the circle comparison. -/
theorem betti_node (ev : Evaluation realizes T X F D) (p : S.Pick) : BettiNode X p := by
  have h := ev.betti_sound
  obtain ⟨r, hr⟩ := h.casts
  exact ⟨⟨r, hr p⟩, h.H p, h.spin p, fun n k => h.across p n p k⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.OrdinaryTree.Evaluation
