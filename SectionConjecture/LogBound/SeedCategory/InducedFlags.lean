import SectionConjecture.LogBound.SeedCategory.Register
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Filtration
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Comparison

/-!
# Read the two induced flags of subpanels and quotients

At each pick the de Rham matrix specializes along the twist and the
rational matrix specializes by the ordinary scalar map. Strictness for
the two maps identifies the preimages and images of both flags.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.SeedCategory

open OAI.AlgebraicGeometry.ZilberPink FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems FormalFlags
open Period Availability Nonstandard Transport

/-- Induce both flags from an ambient comparison using the given injection.
No choice of graded coordinates on the source panel is required. -/
theorem flags_mono : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] [IndexWorld M]
    {S : Scale} {X : InternalSystem} {g : JumpContext S X}
    {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J] [FrameIx I] [FrameIx J]
    {U : AtPanel X I} {V : AtPanel X J} {B : FilteredComparison S.diagram J}
    {f : Matrix J I S.K} {z : Matrix J I ℚ} (m : ★(U.Map V)), ☆m.Mono →
    RealizesMatrix (I := I) (J := J) g ✧m.dR f → Models ✧m.β z →
    (∀ p, B.F.vecScale (S.twist p) = g.panelFlag (I := J) (plain V) p) →
    Full g (plain V) B →
    (∀ p, (B.F.comap f).vecScale (S.twist p) = g.panelFlag (I := I) (plain U) p) ∧
    (∀ p, (B.W.comap z).vecScale (Rat.castHom (★ℂ)) = g.weight (I := I) (plain U) p) := by
  eventually M =>
  intro _ _ _ S X g I J _ _ _ _ _ _ U V B f z m hm dr betti hf hw
  have arrow : ☆((LogPanel.plain U).LogPanelMap (LogPanel.plain V) m.β m.dR) := by
    transfer +merge
    exact ⟨⟨m, rfl, rfl⟩, by simp [LogPanel.plain]⟩
  constructor
  · intro p
    have hf' := ‡FlagRealization.landing I J dr p
    erw [ModuleFlag.scale_comap, hf p, hf']
    unfold JumpContext.panelFlag
    lin_simp
    congr 1
    unfold plain
    transfer +merge [arrow, hm]
    exact (arrow.mono hm _).1
  · intro p
    have hz := ‡(model_base ℂ) betti
    rw [ModuleFlag.scale_comap, hw p, hz]
    unfold JumpContext.weight
    lin_simp
    congr 1
    unfold plain
    transfer +merge [arrow, hm]
    exact (arrow.mono hm _).2

private lemma epi_at {H : Hall} {I J : Type}
    [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    {U : Panel 2 H I} {V : Panel 2 H J} (m : U.Map V) (hm : m.Epi) (y : H.Mark) :
    ModuleFlag.map (m.dR.map (H.eval y)) ((LogPanel.plain U).panelFlag y) =
      (LogPanel.plain V).panelFlag y ∧
    ((LogPanel.plain U).weight y).map (m.β.map (algebraMap ℚ ℂ)) =
      (LogPanel.plain V).weight y := by
  have e : (LogPanel.plain U).LogPanelMap (LogPanel.plain V) m.β m.dR :=
    ⟨⟨m, rfl, rfl⟩, by simp [LogPanel.plain]⟩
  exact e.epi hm y

theorem flags_epi : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M]
    {S : Scale} {X : InternalSystem} {g : JumpContext S X}
    {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J] [FrameIx I] [FrameIx J]
    {U : AtPanel X I} {V : AtPanel X J}
    {B : FilteredComparison S.diagram I} {f : Matrix J I S.K} {z : Matrix J I ℚ}
    (m : ★(U.Map V)), ☆m.Epi → RealizesMatrix (I := I) (J := J) g ✧m.dR f → Models ✧m.β z →
    (∀ p, B.F.vecScale (S.twist p) = g.panelFlag (I := I) (plain U) p) → Full g (plain U) B →
    (∀ p, (B.F.map f).vecScale (S.twist p) = g.panelFlag (I := J) (plain V) p) ∧
      ∀ p, (B.W.map z).vecScale (Rat.castHom (★ℂ)) = g.weight (I := J) (plain V) p := by
  eventually M =>
  intro _ _ S X g I J _ _ _ _ _ _ U V B f z m hm home model hF hW
  constructor
  · intro p
    have landingAt := ‡FlagRealization.landing I J home p
    rw [ModuleFlag.scale_map, hF p, landingAt]
    unfold JumpContext.panelFlag plain
    rw [‡(asFlt_map ℂ) J I]
    congr 1
    transfer +merge [hm]
    exact (epi_at m hm _).1
  · intro p
    have betti := ‡(model_base ℂ) model
    rw [ModuleFlag.scale_map, hW p, betti]
    unfold JumpContext.weight plain
    rw [‡(asFlt_map ℂ) J I]
    congr 1
    transfer +merge [hm]
    exact (epi_at m hm _).2

end SectionConjecture.LogBound.SeedCategory
