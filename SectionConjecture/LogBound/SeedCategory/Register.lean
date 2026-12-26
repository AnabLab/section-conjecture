import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.ComparisonMap
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.Comparison
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FormalDetection.Closure

/-!
# The diagram from a common central panel

The central panel embeds in the anchored panel and maps onto the relative
panel. The abelian panel embeds in this same relative panel. Work with a
single jump context and the same comparison for each occurrence of a panel.
The use of plain logarithms follows OAI's
`FlagGeneration/FlagRealization/TateInclusions.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.SeedCategory

open OAI.AlgebraicGeometry.ZilberPink FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Period Availability Nonstandard Transport

section Diagram

variable {D : Diagram} [CharZero D.K]
  {C Y R A : Type} [DecidableEq C] [Fintype C] [DecidableEq Y] [Fintype Y]
  [DecidableEq R] [Fintype R] [DecidableEq A] [Fintype A]

/-- A diagram of filtered comparisons over a single field. -/
structure Registered (C₀ : FilteredComparison D C) (B : FilteredComparison D Y)
    (P : FilteredComparison D R) (E : FilteredComparison D A)
    (i : Matrix Y C D.K) (q : Matrix R C D.K) (j : Matrix R A D.K) : Prop where
  includeC : C₀.In B i
  normalize : C₀.Out P q
  restrictA : E.In P j

/-- Restriction, quotient and restriction preserve the same cost and low picks. -/
theorem Registered.pinned {Ω : RealizationRules D} {low d}
    {C₀ : FilteredComparison D C} {B : FilteredComparison D Y}
    {P : FilteredComparison D R} {E : FilteredComparison D A} {i q j}
    (a : Registered C₀ B P E i q j) (hb : Ω.PinnedRealization low d B)
    (hc : C₀.snap.Still) (hp : P.snap.Still) (he : E.snap.Still) :
    Ω.PinnedRealization low d E :=
  ((hb.of_mono a.includeC hc).of_epi a.normalize hp).of_mono a.restrictA he

end Diagram

section Internal
variable [M : World] [Arith M] {S : Scale} {X : InternalSystem}
  {I J : Type} [FrameIx I] [FrameIx J]

/-- A panel on the fixed system's base, with the indicated external frame. -/
abbrev AtPanel (X : InternalSystem) (I : Type) [FrameIx I] :=
  ★(Panel 2 X.X.H (⬡(ixOf I)).α)

abbrev plain (U : AtPanel X I) : InternalLogPanel X I := ✧(LogPanel.plain U)

/-- Rational entries come from ordinary rationals and every de Rham entry is
read, with its derivatives, in this same context. -/
def ReadMap (g : JumpContext S X) (t : Test S X) {U : AtPanel X I} {V : AtPanel X J}
    (u : ★(U.Map V)) : Prop :=
  Plains J I ✧u.β ∧ AcceptedMatrix (J := J) (I := I) g t ✧u.dR

end Internal

/-- Transfer an actual injection of panels to the two given comparisons. -/
theorem read_mono : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] [IndexWorld M]
    {S : Scale} [LocalComparison S.twist] {X : InternalSystem}
    {g : JumpContext S X} {t : Test S X}
    {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J] [FrameIx I] [FrameIx J]
    {U : AtPanel X I} {V : AtPanel X J}
    {B : FilteredComparison S.diagram I} {P : FilteredComparison S.diagram J}
    (u : ★(U.Map V)) (_ : S.Pick), Through g.x t →
    CompatiblePanel g t (plain U) B → CompatiblePanel g t (plain V) P →
    ☆u.Mono → ReadMap g t u → ∃ i, B.In P i := by
  eventually M =>
  intro _ _ _ S _ X g t I J _ _ _ _ _ _ U V B P u p th b a m r
  refine ‡link_mono (b := ✧u.β) (R := ✧u.dR) p th b.acts a.acts b.full a.full ?_ r.1 r.2
  unfold plain
  transfer +merge [m]
  exact ⟨⟨⟨u, rfl, rfl⟩, by simp [LogPanel.plain]⟩, m⟩

/-- The quotient uses the full weight comparison of both panels. -/
theorem read_epi : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] [IndexWorld M]
    {S : Scale} [LocalComparison S.twist] {X : InternalSystem}
    {g : JumpContext S X} {t : Test S X}
    {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J] [FrameIx I] [FrameIx J]
    {U : AtPanel X I} {V : AtPanel X J}
    {B : FilteredComparison S.diagram I} {P : FilteredComparison S.diagram J}
    (u : ★(U.Map V)) (_ : S.Pick), Through g.x t →
    CompatiblePanel g t (plain U) B → CompatiblePanel g t (plain V) P →
    ☆u.Epi → ReadMap g t u → ∃ q, B.Out P q := by
  eventually M =>
  intro _ _ _ S _ X g t I J _ _ _ _ _ _ U V B P u p th b a m r
  have h : ☆((⬡(plain U)).LogPanelMap ⬡(plain V) u.β u.dR ∧ Function.Surjective u.β.mulVec) := by
    unfold plain
    transfer +merge [m]
    exact ⟨⟨⟨u, rfl, rfl⟩, by simp [LogPanel.plain]⟩, m⟩
  obtain ⟨q, _, _, out⟩ := ‡link_epi (b := ✧u.β) (R := ✧u.dR) p th b.acts a.acts
    (by transfer +merge [h]; exact h) r.1 r.2
  exact ⟨q, out b.full a.full⟩


/-- Register all three maps at once. The middle two arrows really do have
the same source and the last two the same target. No further enlargement
of the budget or restriction on the chosen picks is needed. -/
theorem pin_at_panels : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] [IndexWorld M]
    {S : Scale} [LocalComparison S.twist] {X : InternalSystem}
    {g : JumpContext S X} {t : Test S X}
    {C Y R A : Type}
    [DecidableEq C] [Fintype C] [FrameIx C] [DecidableEq Y] [Fintype Y] [FrameIx Y]
    [DecidableEq R] [Fintype R] [FrameIx R] [DecidableEq A] [Fintype A] [FrameIx A]
    {U : AtPanel X C} {V : AtPanel X Y} {W : AtPanel X R} {Z : AtPanel X A}
    {C₀ : FilteredComparison S.diagram C} {B : FilteredComparison S.diagram Y}
    {P : FilteredComparison S.diagram R} {E : FilteredComparison S.diagram A}
    {Ω : RealizationRules S.diagram} {low d}
    (i : ★(U.Map V)) (q : ★(U.Map W)) (j : ★(Z.Map W)) (_ : S.Pick),
    Through g.x t →
    CompatiblePanel g t (plain U) C₀ → CompatiblePanel g t (plain V) B →
    CompatiblePanel g t (plain W) P → CompatiblePanel g t (plain Z) E →
    ☆i.Mono → ReadMap g t i → ☆q.Epi → ReadMap g t q → ☆j.Mono → ReadMap g t j →
    Ω.PinnedRealization low d B →
    ∃ f h k, Registered C₀ B P E f h k ∧ Ω.PinnedRealization low d E := by
  eventually M =>
  intro _ _ _ S _ X g t C Y R A _ _ _ _ _ _ _ _ _ _ _ _
    U V W Z C₀ B P E Ω low d i q j p th c b a e mi ri mq rq mj rj pin
  obtain ⟨f, hf⟩ := ‡read_mono i p th c b mi ri
  obtain ⟨h, hh⟩ := ‡read_epi q p th c a mq rq
  obtain ⟨k, hk⟩ := ‡read_mono j p th e a mj rj
  have links : Registered C₀ B P E f h k := ⟨hf, hh, hk⟩
  exact ⟨f, h, k, links, links.pinned pin c.still a.still e.still⟩

end SectionConjecture.LogBound.SeedCategory
