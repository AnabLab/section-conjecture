import SectionConjecture.LogBound.SeedEstimates.CentreMeasure

/-!
# Displaced grading bounds on the ordinary diagram

For the comparison in Appendix A (`trcal.tex`, lines 113–131 and 349–369), retain
the same exponent and centre throughout the evaluation tree. The rational edges
carry the bounds to subspaces and, by duality, to quotients.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.OrdinaryTree

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus Transport Wire Wire.Register ValuedLattice
open FlagInterpolation hiding ht Maps
open Schanuel Circuit HodgeBounds MarkedWires Arena DigitWindows
open scoped LaurentSeries Alphabet

universe u v z

variable [M : World] [Arith M] [BandRules M] [AutWorld M] {S : Transport.Scale}
    {System : Type u} {T : OrdinaryTree System} {Ctr : Type z}

namespace Evaluation

variable [Tangent.Current] {realizes : Realizes S System}
    {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
    {X : ComparisonFamily S.diagram I} {F : ModuleFlag S.K⸨X⸩ I}
    {D : S.Pick → GL I (★ℝ)}

/-- The same displaced grading bounds propagate through every vertex. -/
theorem centreBounds_of_leaves (ev : Evaluation realizes T X F D) [Giant S.k]
    {pk : Ctr → S.Pick} {Z : T.CentreMatrices S Ctr} {m : ℕ}
    (edges : ev.CentreEdges pk Z)
    (leaf : ∀ (i : T.Code) (c : Ctr), let H := Z (T.leafVertex i) c (ev.node i).Y
      Casts H m ∧ Both (Poly S.k) H) :
    ev.CentreBounds Z m := by
  induction ev with
  | fuel => exact leaf ()
  | @plus r s i _ _ _ j _ _ _ X Y F G D E g g' ih ih' =>
    have left := ih (Z := fun v ↦ Z (some (.inl v))) edges.1 (fun i ↦ leaf (.inl i))
    have right := ih' (Z := fun v ↦ Z (some (.inr v))) edges.2.1 (fun i ↦ leaf (.inr i))
    refine ⟨?_, left, right⟩
    intro c
    rw [edges.2.2 c]
    exact ⟨((left.root c).1.sum (right.root c).1).mono (max_le le_rfl le_rfl),
      (left.root c).2.sum (right.root c).2⟩
  | @map r _ i _ _ _ j _ _ _ X Y f F D E g _ hf hs _ ih =>
    have child := ih (Z := fun v ↦ Z (some v)) edges.1 leaf
    refine ⟨?_, child⟩
    intro c
    let a := X.rat Y f (pk c)
    have surj : Function.Surjective a.mulVec := (hf.msurj (pk c)).mpr hs
    have e : a.map (Rat.castHom (★ℂ)) * (Z (some r.top) c X).val =
        (Z none c Y).val * a.map (Rat.castHom (★ℂ)) := edges.2 c
    refine ⟨(child.root c).1.of_surj e ((surjective_mulVec_map_iff ..).mpr surj), ?_⟩
    have hdual : Inherit (Poly S.k) (1 : GL j (★ℂ)) (1 : GL i (★ℂ))
        ((a.map (Rat.castHom (★ℂ)))ᵀ) := by
      simpa only [transpose_map] using
        (inherit_rat_unit (p := Poly S.k) (K := ★ℂ) (minj_transpose.mpr surj))
    have bound : Both (Poly S.k) (glDual (Z none c Y)) :=
      ((child.root c).2.dual).of_sq (msq_dual e) hdual hdual
    simpa only [glDual_glDual] using bound.dual
  | @comap r _ i _ _ _ j _ _ _ X Y f G D E g _ hf hi _ ih =>
    have child := ih (Z := fun v ↦ Z (some v)) edges.1 leaf
    refine ⟨?_, child⟩
    intro c
    have inj := (hf.minj (pk c)).mpr hi
    exact ⟨(child.root c).1.of_inj (edges.2 c) ((injective_mulVec_map_iff ..).mpr inj),
      (child.root c).2.of_sq (edges.2 c) (inherit_rat_unit inj) (inherit_rat_unit inj)⟩
  | @reframe r _ _ _ _ orig _ X F D g _ ih =>
    have child := ih (Z := fun v ↦ Z (some v)) edges.1 leaf
    refine ⟨?_, child⟩
    intro c
    rw [edges.2 c]
    let _ := orig
    exact child.root c

end Evaluation
end
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.OrdinaryTree
