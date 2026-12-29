import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.MovingCusp
import SectionConjecture.LogBound.SeedEstimates.GeometricEvaluation
import SectionConjecture.LogBound.SeedEstimates.OrderedLeaves
import SectionConjecture.LogBound.SeedEstimates.RequestedLeaves
import OAI.AlgebraicGeometry.ZilberPink.Availability.ScaleBounds

/-!
# Ordered evaluation at one cost bound

For #2721 the maximum is taken over the ordinary requests, before
the choice of comparison world, lifts, stage or charts. The assigned
leaves occur in the resulting evaluation at their original positions.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period Nonstandard Grid OrdinaryTree PadCalculus
open scoped LaurentSeries

universe z v

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {d E : Subtype P} {N : Generators d} {B : Tests N}
    {i : FI} {Y : EmbeddingReturn E.1 → PointComparison i}
    {F : ∀ (A : Type) [Field A], (E.1.A →+* A) → ModuleFlag A⸨X⸩ i}

/-- The budget and the comparison for a given list of leaves. This
retains the coordinates used to seat each note and the order of all
realized arrows, including repetitions. -/
def RealizedAt [M : World] [Arith M] [AutWorld M] [BandRules M] [IndexWorld M]
    {S : Transport.Scale} (p : Plan (Plan.evaluations E.1) i Y F)
    (u : Stage E.1.A (EmbeddingReturn E.1) S) (n : ℕ)
    {Ctr : Type z} {L : Ctr → Type v}
    (b : p.tree.Code → LeafData S Ctr L) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : FrameIx I)
    (X : ComparisonFamily S.diagram I) (A : ModuleFlag S.K⸨X⸩ I)
    (D : S.Pick → GL I (★ℝ)) (ev : Evaluation u.realizes p.tree X A D),
    ev.node = (fun c => (b c).node c) ∧
    List.Forall₂ u.sameArrow p.arrows (evaluatedArrows ev) ∧
    u.matches i Y F X A ∧ ixOf I = ☆i ∧ X.Still ∧
    (∀ c, ixOf ((b c).node c).J = ☆((p.tree.input c).1)) ∧
    ∀ c, (b c).ReferenceCosts n

/-- Evaluate the very same ordered list used for the selected notes.
The input cost and root identification refer to one derivation. -/
theorem requested_evaluation (p : Plan (Plan.evaluations E.1) i Y F)
    (h : ∀ s ∈ p.inputs, admissible d B.selection E s)
    (nil : ∀ x, (Y x).N = 0) :
    let q := requests.{z,v} p h
    ∃ n : ℕ, ∀ᵂ M, ∀ [AutWorld M] [BandRules M] [IndexWorld M]
      {S : Transport.Scale} {u : Stage E.1.A (EmbeddingReturn E.1) S}
      {measured : Set S.Pick} {Ctr : Type z} {pk : Ctr → S.Pick} {L : Ctr → Type v}
      (a : ∀ c j, ((q c).ask j).Data u measured pk L), S.Good → u.entries p →
      let b := fun c => (q c).run (a c)
      RealizedAt p u n b := by
  intro q
  have : HodgeMetric.Rules := HodgeMetric.rules
  let n := Finset.univ.sup (fun c => (q c).exponent)
  have all := Filter.eventually_all.mpr fun c => (q c).allBound
  refine ⟨n, ?_⟩
  have run := p.produces nil
  eventually M =>
  intro _ _ _ S u measured Ctr pk L a good entries b
  have : Giant S.k := ⟨good.k⟩
  have supply c := (q c).supplies (a c)
  have bound (c) : (b c).ReferenceCosts n :=
    (‡all c (a c) good).mono (Finset.le_sup (f := fun x => (q x).exponent) (Finset.mem_univ c))
  obtain ⟨x, hx⟩ := ‡(ordered_leaves.{z,v} p h) good b supply
  obtain ⟨I, _, _, _, X, A, D, ev, at_c, arrows, root, dim, fixed⟩ :=
    ‡run good (‡Transport.Scale.Good.pick good) u entries (fun c => (b c).node c) x hx
  refine ⟨I, _, _, _, X, A, D, ev, at_c, arrows, root, dim, fixed, ?_, bound⟩
  intro c
  rw [p.tree_input_index c]
  obtain ⟨_, _, hc, _⟩ := (hx c).2.1
  exact hc.1

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
