import SectionConjecture.LogBound.SeedEstimates.OrderedMatch
import SectionConjecture.LogBound.SeedEstimates.ReferenceSymbols

/-!
# Realize the ordered leaves at their prescribed picks

For #2721 the ordinary derivation determines the shape before choosing
a comparison world. The paired inputs carry the same ordered basis on
the two arms. Duality preserves it and a tensor uses the product basis.
Sums in the plan join occurrences, keeping their individual marks.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Period Nonstandard Grid
open scoped LaurentSeries

universe z v

variable [Tangent.Current]

section

variable {R T : Type} [CommRing R] {n : FI} {B : T → PointComparison n}
    {F : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ n}

/-- Gather the comparison identities for the finitely many constructors
of the ordinary seed. This keeps the choice of world independent of the
later supply, whose internal index types can vary. -/
private def Seed.comparisons [M : World] [Arith M] [BandRules M] [AutWorld M] [IndexWorld M]
    {S : Transport.Scale} (u : Stage R T S) (s : Seed R T n B F) : Prop := by
  induction s with
  | pair n H j W V =>
    exact ∀ {i : Ix} [Finite i.E] {X : EstimateFamily i} {measured : Set S.Pick}
      (r : PairLift u measured X H j W V),
      u.matches (FI.of (n.α × n.α)) (fun p => (H.shot (j p)).tensor (H.shot (j p)).dual)
        (fun K _ ψ => (W K ψ).F.tensor (dualF (V K ψ).F))
        ((X.snap S r.pick).tensor (X.snap S r.pick).dual) (r.first.F.tensor (dualF r.second.F))
  | unit =>
    exact u.matches (FI.of Unit) (fun _ => PointComparison.unit) (fun _ _ _ => ModuleFlag.jump 0)
      (ComparisonFamily.unit S.diagram) (ModuleFlag.jump 0)
  | plus => exact False
  | @tensor i j X Y A D _ _ a b =>
    exact a ∧ b ∧ ∀ {I J : Type} [Fintype I] [DecidableEq I] [FrameIx I]
      [Fintype J] [DecidableEq J] [FrameIx J] {U : ComparisonFamily S.diagram I}
      {V : ComparisonFamily S.diagram J} {G H}, u.matches i X A U G → u.matches j Y D V H →
      u.matches (FI.of (i.α × j.α)) (fun p => (X p).tensor (Y p))
        (fun K _ ψ => (A K ψ).tensor (D K ψ)) (U.tensor V) (G.tensor H)
  | @dual i X A _ a =>
    exact a ∧ ∀ {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
      {U : ComparisonFamily S.diagram I} {G}, u.matches i X A U G →
      u.matches i (fun p => (X p).dual) (fun K _ ψ => dualF (A K ψ)) U.dual (dualF G)

private theorem Seed.comparisons_of (s : Seed R T n B F) (hs : s.withoutSum) :
    ∀ᵂ M, ∀ [BandRules M] [AutWorld M] [IndexWorld M]
      {S : Transport.Scale} (u : Stage R T S), s.comparisons u := by
  induction s with
  | pair n H j W V =>
    eventually M =>
    intro _ _ _ S u
    exact fun r => ‡(PairLift.matches H j W V) r
  | unit =>
    eventually M =>
    intro _ _ _ S u
    exact ‡(Stage.matches.unit (R := R) (T := T)) u
  | plus => exact hs.elim
  | @tensor i j X Y A D _ _ left right =>
    have l := left hs.1
    have r := right hs.2
    eventually M =>
    intro _ _ _ S u
    exact ⟨‡l u, ‡r u, fun hx hy => ‡(Stage.matches.tensor X Y A D) u hx hy⟩
  | @dual i X A _ ih =>
    have h := ih hs
    eventually M =>
    intro _ _ _ S u
    exact ⟨‡h u, fun hx => ‡(Stage.matches.dual X A) u hx⟩

/-- Each supplied leaf uses the coordinates of the specified ordinary
seed, including the two ordered factors of each tensor. -/
theorem Seed.ordered_match (s : Seed R T n B F) (hs : s.withoutSum) :
    ∀ᵂ M, ∀ [BandRules M] [AutWorld M] [IndexWorld M]
      {S : Transport.Scale} {u : Stage R T S} {measured : Set S.Pick} {Ctr : Type z}
      {pk : Ctr → S.Pick} {L : Ctr → Type v} {a : LeafData S Ctr L},
      Supplies u measured pk L s a → u.matches n B F a.ν.Y a.ν.G := by
  have cmp := s.comparisons_of hs
  eventually M =>
  intro _ _ _ S u measured Ctr pk L a supplied
  have c := ‡cmp u
  clear * - c supplied
  induction supplied with
  | pair r _ => exact c r
  | unit => exact c
  | plus => exact False.elim c
  | tensor _ _ l r => exact c.2.2 (l c.1) (r c.2.1)
  | dual _ h => exact c.2 (h c.1)

end

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {d D : Subtype P} {A : Ordinary.RaySelection P}

/-- Keep the prescribed occurrence order and the reference sections in
one conclusion, without a separate comparison assumption at the leaves. -/
theorem Ordinary.ordered_leaves
    {i : FI} {B : EmbeddingReturn D.1 → PointComparison i}
    {F : ∀ (T : Type) [Field T], (D.1.A →+* T) → ModuleFlag T⸨X⸩ i}
    (p : Plan (Plan.evaluations D.1) i B F)
    (h : ∀ s ∈ p.inputs, admissible d A D s) :
    ∀ᵂ M, ∀ [BandRules M] [AutWorld M] [IndexWorld M]
      {S : Transport.Scale}, S.Good → ∀ {u : Stage D.1.A (EmbeddingReturn D.1) S}
      {measured : Set S.Pick} {Ctr : Type z} {pk : Ctr → S.Pick} {L : Ctr → Type v}
      (a : p.tree.Code → LeafData S Ctr L),
      (∀ c, Supplies u measured pk L (p.tree.input c).2.seed (a c)) →
      let ν := fun c => (a c).node c
      ∃ x : ∀ c, S.PhaseSection (ixOf (ν c).J), u.leaves p ν x := by
  obtain ⟨g⟩ := (origins_iff p).mp h
  have all := Filter.eventually_all.mpr fun c =>
    (p.tree.input c).2.seed.ordered_match.{z,v} (g c).withoutSum
  eventually M =>
  intro _ _ _ S good u measured Ctr pk L a supplied
  exact ‡(reference_leaves p h) good a supplied fun c => ‡all c (supplied c)

end
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
