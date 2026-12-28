import SectionConjecture.LogBound.SeedEstimates.PlanBudget
import SectionConjecture.LogBound.SeedEstimates.ReferenceCosts
import SectionConjecture.LogBound.SeedEstimates.FixedVertexCosts

/-!
# Reading the cost of a tree from its ordinary fuel orders

For #2721 and doubt 3 of #3672. The filtration bound is chosen on the
ordinary diagram. At the later evaluation, only bounds on the gauges
and gradings of its fuel at the specified picks remain to be checked.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus Transport OrdinaryTree NodeFrame
open FlagInterpolation (Fits)
open scoped LaurentSeries

universe v w

variable {R P : Type} [CommRing R] [Tangent.Current] {φ : P → R →+* ℂ}
    {m : FI} {B : P → PointComparison m}
    {F : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ m}

/-- Largest active degree bound at any occurrence of fuel in this diagram.
It uses only ordinary data, before choosing the evaluation and its picks. -/
def Plan.fuelBound (d : Plan φ m B F) : d.Orders → ℕ := by
  induction d with
  | fuel _ => exact fun g => g.activeBound
  | plus _ _ a b => exact fun t => max (a t.2.1) (b t.2.2)
  | map _ _ _ _ a | comap _ _ _ _ a => exact fun t => a t.2.2

variable {d : Plan φ m B F} {l : d.Charts} {u : d.Curves} {r : d.Orders} {W : Set P}

/-- Transfer the fixed range to each of the actual leaf readings. -/
theorem Plan.fuel_fits (h : d.estimates l r u W) (i : d.tree.Code) :
    ∀ᵂ M, ∀ [IndexWorld M] {I : Type} [FrameIx I] [Finite I]
      (y : ★P) {b : ★ℝ} (z : ★ℂ) (A : iFlt ℂ I),
      ☆(y ∈ W) → Huge b → cnorm z = sExp (-b) →
      d.isFuel l u i y z A → Fits (d.fuelBound r) (asFlt ℂ I A) := by
  induction d with
  | fuel s =>
    have hs : (Plan.fuel (φ := φ) s).atVertex l r u W := h
    exact hs.sample_fits
  | @plus i₀ j₀ _ _ _ _ a b ha hb =>
    change a.Charts × b.Charts at l
    change a.Curves × b.Curves at u
    change Grading (FI.of (i₀.α ⊕ j₀.α)) × a.Orders × b.Orders at r
    cases i with
    | inl i =>
      have h₁ := ha (l := l.1) (r := r.2.1) (u := u.1) h.2.1 i
      eventually M =>
      intro _ I _ _ y b z A hy hb hz hA
      exact (‡h₁ y z A hy hb hz hA).mono (le_max_left ..)
    | inr i =>
      have h₂ := hb (l := l.2) (r := r.2.2) (u := u.2) h.2.2 i
      eventually M =>
      intro _ I _ _ y b z A hy hb hz hA
      exact (‡h₂ y z A hy hb hz hA).mono (le_max_right ..)
  | @map i₀ j₀ _ _ _ a _ _ _ ha =>
    change Grading j₀ × MinorData i₀ j₀ × a.Orders at r
    exact ha (l := l) (r := r.2.2) (u := u) h.2.2 i
  | @comap i₀ j₀ _ _ _ a _ _ _ ha =>
    change Grading i₀ × MinorData j₀ i₀ × a.Orders at r
    exact ha (l := l) (r := r.2.2) (u := u) h.2.2 i

/-- The stage exponent may be any ordinary number covering the issued fuel
orders, the two-sided gauge costs and the dormant degrees at the reference
picks. All changes of frame, sums and subquotients preserve that exponent. -/
theorem Plan.at_fuel_costs (h : d.estimates l r u W) :
    ∀ᵂ M, ∀ [IndexWorld M] [BandRules M] [AutWorld M]
      {S : Transport.Scale} [Giant S.k] {s : Stage R P S}
      {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
      {X : ComparisonFamily S.diagram I} {A : ModuleFlag S.K⸨X⸩ I}
      {D : S.Pick → GL I (★ℝ)} (ev : Evaluation s.realizes d.tree X A D)
      {Ctr : Type v} (pk : Ctr → S.Pick) (y : Ctr → ★P)
      (Φ : d.tree.VertexFrames S Ctr) (n : ℕ),
      d.fuelBound r ≤ n →
      (∀ β ∈ Set.Icc S.b₀ S.b₁, Huge (S.k ^ β)) → (∀ c, ☆(⬡(y c) ∈ W)) →
      ev.VertexLaws pk Φ → d.atFuel l u y ev Φ →
      (∀ i c, Both (Cost S.k n) ((ev.node i).E (pk c))) →
      (∀ i c, Casts ((ev.node i).Y.H (pk c)) n) →
      ev.VertexCosts pk Φ n := by
  have all := Filter.eventually_all.mpr (d.fuel_fits h)
  eventually M =>
  intro _ _ _ S _ s I _ _ _ X A D ev Ctr pk y Φ n hn large hy laws fuel gauge dormant
  refine (ev.fixed_costs Φ laws (m := n) ?_).2
  intro i
  refine ⟨gauge i, dormant i, ?_⟩
  intro c β w t
  obtain ⟨Q, hQ, eq⟩ := fuel i c t.s t.nonzero
  change Fits n (d.tree.leafFlags Φ ev.node i c t.s)
  rw [eq]
  exact (‡all i (y c) t.s Q (hy c) (large β w) t.radius hQ).mono hn

/-- Choose the band exponent on the ordinary plan. Only the leaf gauge
and dormant bounds are required of the evaluation. In particular there
is no maximum over worlds, lifted centres or phase indices. -/
theorem Plan.budget.of_estimates (h : d.estimates l r u W) (per : d.periods W)
    (n : ℕ) (hn : d.fuelBound r ≤ n) :
    ∀ᵂ M, ∀ [IndexWorld M] [BaseArith M] [BandRules M] [AutWorld M]
      {S : Transport.Scale} [Giant S.k], Limited S.C → 0 ≤ S.C →
      (∀ β ∈ Set.Icc S.b₀ S.b₁, Huge (S.k ^ β)) → ∀ {s : Stage R P S}
      {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
      {X : ComparisonFamily S.diagram I} {A : ModuleFlag S.K⸨X⸩ I}
      {D : S.Pick → GL I (★ℝ)} (ev : Evaluation s.realizes d.tree X A D)
      {Ctr : Type v} (pk : Ctr → S.Pick) (y : Ctr → ★P),
      X.Still → (∀ c, ☆(⬡(y c) ∈ W)) → List.Forall₂ s.sameArrow d.arrows (evaluatedArrows ev) →
      (∀ i c, Both (Cost S.k n) ((ev.node i).E (pk c))) →
      (∀ i c, Casts ((ev.node i).Y.H (pk c)) n) →
      d.budget l u ev pk y n := by
  have ready := Plan.installs_of_estimates.{v} d l r u h per
  unfold Plan.installs at ready
  eventually M =>
  intro _ _ _ _ S _ hc pos big s I _ _ _ X A D ev Ctr pk y fixed hy arrows gauge dormant
  obtain ⟨Φ, laws, play, fuel⟩ := ‡ready ev y big hy arrows
  have costs := ‡(Plan.at_fuel_costs h) ev pk y Φ n hn big hy (laws pk) fuel gauge dormant
  intro a t β v N b
  exact ‡(Plan.budget.of_costs d l u) hc pos ev pk y Φ fixed (laws pk) play fuel costs b

/-- Use the assigned leaf at every occurrence, including repetitions.
The ordinary reference exponent can be chosen by the certificate rules
of `ReferenceCostsOn`. The resulting cost also covers every active flag. -/
theorem Plan.budget.of_leaves (h : d.estimates l r u W) (per : d.periods W)
    (n : ℕ) :
    ∀ᵂ M, ∀ [IndexWorld M] [BaseArith M] [BandRules M] [AutWorld M]
      {S : Transport.Scale} [Giant S.k], Limited S.C → 0 ≤ S.C →
      (∀ β ∈ Set.Icc S.b₀ S.b₁, Huge (S.k ^ β)) → ∀ {s : Stage R P S}
      {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
      {X : ComparisonFamily S.diagram I} {A : ModuleFlag S.K⸨X⸩ I}
      {D : S.Pick → GL I (★ℝ)} (ev : Evaluation s.realizes d.tree X A D)
      {Ctr : Type v} (pk : Ctr → S.Pick) (y : Ctr → ★P) {L : Ctr → Type w}
      (a : d.tree.Code → LeafData S Ctr L),
      X.Still → (∀ c, ☆(⬡(y c) ∈ W)) → List.Forall₂ s.sameArrow d.arrows (evaluatedArrows ev) →
      (∀ i, ev.node i = (a i).node i) →
      (∀ i, (a i).ReferenceCostsOn n pk) →
      d.budget l u ev pk y (max (d.fuelBound r) n) := by
  eventually M =>
  intro _ _ _ _ S _ hc pos big s I _ _ _ X A D ev Ctr pk y L a fixed hy arrows same costs
  have bound i := (costs i).mono (le_max_right (d.fuelBound r) n)
  intro a₀ t β v N b
  refine ‡(Plan.budget.of_estimates h per _ (le_max_left _ n)) hc pos big ev pk y fixed hy arrows ?_ ?_ b
  · intro i c
    rw [same i]
    exact (bound i).gauge c
  · intro i c
    rw [same i]
    exact (bound i).dormant c

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
