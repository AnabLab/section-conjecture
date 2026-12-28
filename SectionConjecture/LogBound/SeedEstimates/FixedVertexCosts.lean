import SectionConjecture.LogBound.SeedEstimates.VertexFrames

/-!
# Keeping the chosen exponent on the entire tree

For #2721 and doubt 3 of #3672. The reach of the ordinary band has to be
chosen before evaluating the diagram. A bound obtained by taking a maximum
over an already evaluated tree would leave this order of choices open.

A fixed bound at the issued leaves propagates unchanged. On the sampling
circles the measured splitting maps identify the active flags as actual
images and inverse images. Rational comparison maps control the dormant
degrees and the real gauges at the very same picks. No bound at unused
picks or at the centres of the discs is needed.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.OrdinaryTree.Evaluation

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus Transport
open FlagInterpolation (Fits)
open scoped LaurentSeries

universe u z

variable [M : World] [Arith M] [BandRules M] [AutWorld M] {S : Transport.Scale}
    {Ctr : Type z} {m : ℕ}

/-- The three bounds before applying the sector spin. The active bound
only concerns sampled points of the displaced circle. -/
structure FixedCost (pk : Ctr → S.Pick) (Φ : NodeFrames S Ctr)
    {I : Type} [Fintype I] [DecidableEq I] (X : ComparisonFamily S.diagram I)
    (F : ModuleFlag S.K⸨X⸩ I) (D : S.Pick → GL I (★ℝ)) (m : ℕ) : Prop where
  gauge : ∀ c, Both (Cost S.k m) (D (pk c))
  dormant : ∀ c, Casts (X.H (pk c)) m
  active : ∀ (c : Ctr) {β : ★ℝ}, β ∈ Set.Icc S.b₀ S.b₁ →
    ∀ u : S.Phase β, Fits m (Φ c X F D u.s)

variable {I : Type} [Fintype I] [DecidableEq I]
    {X : ComparisonFamily S.diagram I} {F : ModuleFlag S.K⸨X⸩ I} {D : S.Pick → GL I (★ℝ)}
    {pk : Ctr → S.Pick}

/-- The spin is a change of basis in both flags. -/
theorem FixedCost.framed {Φ : NodeFrames S Ctr} (h : FixedCost pk Φ X F D m) :
    FramedCosts pk Φ X F D m := by
  intro c β w u
  exact ⟨(h.active c w u).push (Units.isUnit _),
    (h.dormant c).fits.push (Units.isUnit _), h.gauge c⟩

variable [Tangent.Current] {System : Type u} {realizes : Realizes S System}
    {T : OrdinaryTree System} [FrameIx I] [Giant S.k]

/-- With the same exponent at every leaf, the exponent at every
intermediate vertex and at the root is independent of the evaluation. -/
theorem fixed_costs (ev : Evaluation realizes T X F D) (Φ : T.VertexFrames S Ctr)
    (laws : ev.VertexLaws pk Φ)
    (leaf : ∀ i : T.Code, FixedCost pk (Φ (T.leafVertex i))
      (ev.node i).Y (ev.node i).G (ev.node i).E m) :
    FixedCost pk (Φ T.top) X F D m ∧
      ev.AtVertices (fun v {_} _ _ Y G E => FramedCosts pk (Φ v) Y G E m) := by
  induction ev with
  | fuel ν _ _ _ => exact ⟨leaf (), (leaf ()).framed⟩
  | @plus r s i _ _ _ j _ _ _ X Y F G D E g g' ih ih' =>
    obtain ⟨x, hx⟩ := ih (fun v => Φ (some (.inl v))) laws.1 (fun l => leaf (.inl l))
    obtain ⟨y, hy⟩ := ih' (fun v => Φ (some (.inr v))) laws.2.1 (fun l => leaf (.inr l))
    have z : FixedCost pk (Φ none) (X.sum Y) (F.plus G)
        (fun t => glSum (D t, E t)) m := by
      refine ⟨fun c => (x.gauge c).sum (y.gauge c), fun c => ?_, ?_⟩
      · exact ((x.dormant c).sum (y.dormant c)).mono (max_le le_rfl le_rfl)
      · intro c β w u
        rw [laws.2.2 c w u]
        exact (x.active c w u).pair (y.active c w u)
    exact ⟨z, z.framed, hx, hy⟩
  | @map r _ _ _ _ _ _ _ _ _ X Y f F D E g _ hf hs dg ih =>
    obtain ⟨x, hx⟩ := ih (fun v => Φ (some v)) laws.1 leaf
    have z : FixedCost pk (Φ none) Y (F.map (castL f)) E m := by
      refine ⟨fun c => (dg _).bound_rat (x.gauge c), fun c => ?_, ?_⟩
      · exact (x.dormant c).of_surj (bettiEdge_of_goodMap hf (pk c)).H
          ((surjective_mulVec_map_iff ..).mpr ((hf.msurj _).mpr hs))
      · intro c β w u
        rw [← (laws.2.1 c w u).push_eq]
        exact (x.active c w u).image ((surjective_mulVec_map_iff ..).mpr ((hf.msurj _).mpr hs))
    exact ⟨z, z.framed, hx⟩
  | @comap r _ _ _ _ _ _ _ _ _ X Y f G D E g _ hf hi dg ih =>
    obtain ⟨y, hy⟩ := ih (fun v => Φ (some v)) laws.1 leaf
    have z : FixedCost pk (Φ none) X (G.comap (castL f)) D m := by
      refine ⟨fun c => (dg _).bound_rat (y.gauge c), fun c => ?_, ?_⟩
      · exact (y.dormant c).of_inj (bettiEdge_of_goodMap hf (pk c)).H
          ((injective_mulVec_map_iff ..).mpr ((hf.minj _).mpr hi))
      · intro c β w u
        rw [← (laws.2.1 c w u).pull_eq]
        exact (y.active c w u).preimage ((injective_mulVec_map_iff ..).mpr ((hf.minj _).mpr hi))
    exact ⟨z, z.framed, hy⟩
  | @reframe r _ _ _ _ _ _ X F D g _ ih =>
    obtain ⟨x, hx⟩ := ih (fun v => Φ (some v)) laws.1 leaf
    have z : FixedCost pk (Φ none) X F D m := by
      refine ⟨x.gauge, x.dormant, ?_⟩
      intro c β w u
      rw [laws.2 c w u]
      exact x.active c w u
    exact ⟨z, z.framed, hx⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.OrdinaryTree.Evaluation
