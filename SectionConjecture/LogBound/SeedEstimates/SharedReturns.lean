import SectionConjecture.LogBound.SeedEstimates.RequestLift

/-!
# One marked packet for all requested detector pairs

In the ordinary diagram (#2721), the same return on the terminal
open is projected to every generator. The branch carries the sector
and the small return estimate. The projected jumps are determined
by the original pass, even after further refinements of individual
occurrences.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Period Nonstandard Grid SeedCategory FlagRealization
open scoped Classical LaurentSeries

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {d D E : Subtype P}
    {Z : SystemData} {j : Pass d.1 Z.X.H}

/-- Each input branch reads the prescribed return, including the original
marking. For systems presented on one cover the branches can be identities. -/
def SharedReturns (N : Generators d) (Z : SystemData) (j : Pass d.1 Z.X.H) : Prop :=
  ∀ X f, N X f → ∃ b : Branch Z X, ∀ y : EmbeddingReturn d.1,
    b.jump (y.pass j) = y.pass f

/-- Accumulating the actual changes of desk agrees with the one pointed
pass between the endpoints. -/
theorem RefinementChain.back_over (l : RefinementChain D E) (i : d ≤ D) (k : d ≤ E)
    (y : EmbeddingReturn E.1) :
    (l.back y).pass (Desk.arrow (show d.1 ≤ D.1 from i)) =
      y.pass (Desk.arrow (show d.1 ≤ E.1 from k)) := by
  induction l with
  | nil => rfl
  | @step D E F h r ih =>
    have eq := ih (i.trans h) k y
    rw [Desk.arrow_trans (show d.1 ≤ D.1 from i) (show D.1 ≤ E.1 from h)] at eq
    exact eq

variable [Tangent.Current] {N : Generators d} {B : Tests N}

/-- Selection in the earlier desk determines exactly which branch
of the common packet occurs at the end of the chain. -/
theorem Tests.Selected.branch {X : SystemData} {n : FI} {Y : HodgeEstimate n}
    {w : DetectorData X Y} {f : Pass D.1 X.X.H} {a : Y.ι} {c : D.1.A}
    {r : Detector.Ray w f a c} (h : B.Selected D r)
    (share : SharedReturns N Z j) (i : d ≤ E) (l : RefinementChain D E) :
    ∃ b : Branch Z X, ∀ y : EmbeddingReturn E.1,
      b.jump (y.pass (j.comp (Desk.arrow (show d.1 ≤ E.1 from i)))) = (l.back y).pass f := by
  cases h with
  | @mk X f x m D k a c r _ unit =>
    obtain ⟨b, hb⟩ := share X f x
    refine ⟨b, fun y => ?_⟩
    have eq := hb ((l.back y).pass (Desk.arrow (show d.1 ≤ D.1 from k)))
    conv_lhs at eq => rw [l.back_over k i]
    exact eq

/-- The pointwise ordering result of #4141, used only once for each
prescribed occurrence. -/
def PairRequest.Ordered (q : PairRequest B E) : Prop :=
  ∀ᵂ M, ∀ {X : EstimateFamily ☆q.n} (g : Gauge q.Y) (e : SeedCategory.Labels q.n),
    ☆(X = regauge q.Y g e) →
    ∃ (b : q.n.α ≃ Ix.E ☆q.n) (u : q.Y.ι ≃ Ax X), Coordinates q.n b ∧
      (∀ a : q.n, ☆(HEq ⬡(b a) a)) ∧ (∀ i : q.Y.ι, ☆(HEq ⬡(u i) i))

private abbrev OnBranch [M : World] (X Y : InternalSystem) := ★(Branch X Y)

/-- Project the common stage. All prescribed returns, as well as every
low jump of the original packet, are retained. The equation at a single
pick is used to evaluate the chart polynomials of both transports. -/
theorem PairRequest.over_stage [HodgeMetric.Rules] (q : PairRequest B E)
    (order : q.Ordered) (good : Z.X.Good) (share : SharedReturns N Z j) (i : d ≤ E) :
    ∃ U : Set E.1.A, U.Finite ∧
      ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] [BandRules M] [IndexWorld M]
        {S : Transport.Scale} (u : Stage E.1.A (EmbeddingReturn E.1) S)
        (measured : Set S.Pick) {s : Head ☆Z} {v : S.Pick → Jump ☆Z},
        Availability.Stage S ☆Z s v →
        (∀ p, ☆((⬡(u.mark p)).pass (j.comp (Desk.arrow (show d.1 ≤ E.1 from i))) = ⬡(v p))) →
        (∀ p ∈ measured, LowJump ☆Z S.k (v p)) →
        ∀ p, (∀ a ∈ U, S.twist p (u.ψ a) = ☆(E.1.eval (⬡(u.mark p)).y a)) →
        ∃ w : S.Pick → Jump ☆q.X, (∀ p, ☆((q.chain.back ⬡(u.mark p)).pass q.f = ⬡(w p))) ∧
          Nonempty (q.Reference u measured w) := by
  obtain ⟨b, hb⟩ := q.selected.branch share i q.chain
  obtain ⟨U, finite, on_stage⟩ := q.of_stage order
  refine ⟨U, finite, ?_⟩
  eventually M =>
  intro _ _ _ _ S u measured s v stage hv low p read
  have := ‡finite_index (‡(limitedSize_fixed Z good))
  choose t ht using ‡exists_tempo stage.place
  let g : JumpContext S ☆Z := ⟨s, v, t, stage, ht⟩
  obtain ⟨c, hc⟩ : ∃ c : OnBranch ☆Z ☆q.X, ☆(c = b) := by
    transfer
    exact ⟨_, rfl⟩
  obtain ⟨h, ch⟩ := ‡child g c
  have eq (a : S.Pick) : ☆((q.chain.back ⬡(u.mark a)).pass q.f = ⬡(h.j a)) := by
    have ha := hv a
    have move := ch.move a 0
    dsimp only [g] at move
    transfer +merge [move, hc, ha]
    rw [move.2.1, hc, ← ha, hb]
  exact ⟨h.j, eq, ‡on_stage u measured h.stage eq (fun a ha => ch.low (low a ha)) p read⟩

/-- One ordinary finite test suffices even when the requests repeat
detectors or have different orders. The index set may also be empty. -/
theorem shared_references [HodgeMetric.Rules] {I : Type} [Finite I] (q : I → PairRequest B E)
    (orders : ∀ a, (q a).Ordered) (good : Z.X.Good) (share : SharedReturns N Z j) (i : d ≤ E) :
    ∃ U : Set E.1.A, U.Finite ∧
      ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] [BandRules M] [IndexWorld M]
        {S : Transport.Scale} (u : Stage E.1.A (EmbeddingReturn E.1) S)
        (measured : Set S.Pick) {s : Head ☆Z} {v : S.Pick → Jump ☆Z},
        Availability.Stage S ☆Z s v →
        (∀ p, ☆((⬡(u.mark p)).pass (j.comp (Desk.arrow (show d.1 ≤ E.1 from i))) = ⬡(v p))) →
        (∀ p ∈ measured, LowJump ☆Z S.k (v p)) →
        ∀ p, (∀ a ∈ U, S.twist p (u.ψ a) = ☆(E.1.eval (⬡(u.mark p)).y a)) →
        ∀ a, ∃ w : S.Pick → Jump ☆(q a).X,
          (∀ p, ☆(((q a).chain.back ⬡(u.mark p)).pass (q a).f = ⬡(w p))) ∧
          Nonempty ((q a).Reference u measured w) := by
  choose T ft ht using fun a => (q a).over_stage (orders a) good share i
  have all := Filter.eventually_all.mpr ht
  refine ⟨⋃ a, T a, Set.finite_iUnion ft, ?_⟩
  eventually M =>
  intro _ _ _ _ S u measured s v stage hv low p read a
  exact ‡all a u measured stage hv low p fun r hr => read r (Set.mem_iUnion.mpr ⟨a, hr⟩)

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
