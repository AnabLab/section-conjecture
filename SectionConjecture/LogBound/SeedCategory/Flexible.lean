import SectionConjecture.LogBound.SeedCategory.Evaluation

/-!
# Comparisons in the given frames

A fixed auxiliary panel may use arbitrary Betti and de Rham frames.
Its two flags enter through their scalar extensions at the picks.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedCategory

open OAI.AlgebraicGeometry.ZilberPink FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems FormalFlags
open Period Availability Nonstandard Transport GeometricDetection
open OAI.NumberTheory.Transcendence.Groups (FI)

private theorem compatible_of_hits : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] [IndexWorld M]
    {S : Scale} [LocalComparison S.twist] {X : InternalSystem}
    (g : JumpContext S X) (t : Test S X)
    (I : Type) [DecidableEq I] [Fintype I] [FrameIx I]
    (U : AtPanel X I) (F : ModuleFlag S.K I) (W : ModuleFlag ℚ I), ☆U.Sound →
    (∀ p, F.vecScale (S.twist p) = g.panelFlag (I := I) (plain U) p) →
    (∀ p, W.vecScale (Rat.castHom (★ℂ)) = g.weight (I := I) (plain U) p) →
    (∀ D (r s : I), ☆((⬡(t D)).hit (U.conn ⬡(toIx I r) ⬡(toIx I s))) ∈ S.K) →
    ∃ B : FilteredComparison S.diagram I, CompatiblePanel g t (plain U) B := by
  eventually M =>
  intro _ _ _ S _ X g t I _ _ _ U F W su hF hW conn
  let A : Coeff S.K I := fun D => Matrix.of fun r s => ⟨_, conn D r s⟩
  refine ⟨⟨g.snap (I := I) (plain U), F, W, A⟩, ⟨rfl, hF, ?_⟩, hW, ?_⟩
  · intro D
    refine ⟨✧(U.conn.map (⬡(t D)).hit), ?_, ?_⟩
    · change (A D).map _ = _
      ext r s
      simp only [A, Matrix.map_apply, Matrix.of_apply, Subfield.coe_subtype]
      lin_transfer
      rfl
    · unfold plain
      transfer +merge [su]
      exact su.conn _
  · apply LocalComparison.still
    intro p
    unfold plain
    transfer +merge
    rfl

/-- Read a fixed panel in the tangent stage with given flags, without a
coordinate adaptation of either filtration. -/
theorem compatible_with_flags (X : SystemData) (hx : X.X.Good) {i : FI}
    (U : Panel 2 X.X.H i) (su : U.Sound) :
    ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] [IndexWorld M] [Finite (Ix.E ☆i)]
      {S : Scale} [LocalComparison S.twist] {g : JumpContext S ☆X} {t : Test S ☆X}
      (F : ModuleFlag S.K (Ix.E ☆i)) (W : ModuleFlag ℚ (Ix.E ☆i)),
      TangentStage S ☆X g.x g.j t →
      (∀ p, F.vecScale (S.twist p) = g.panelFlag (I := Ix.E ☆i) (plain (fixedPanel X U)) p) →
      (∀ p, W.vecScale (Rat.castHom (★ℂ)) = g.weight (I := Ix.E ☆i) (plain (fixedPanel X U)) p) →
      ∃ B : FilteredComparison S.diagram (Ix.E ☆i), CompatiblePanel g t (plain (fixedPanel X U)) B := by
  eventually M =>
  intro _ _ _ _ S _ g t F W c hF hW
  have ht := ‡(hit_fixed X hx (Function.uncurry U.conn)) c
  refine ‡compatible_of_hits g t (Ix.E ☆i) (fixedPanel X U) F W
    (by unfold fixedPanel; transfer; exact su) hF hW ?_
  intro δ r s
  obtain ⟨rs, hrs⟩ : ∃ rs : ★(i.α × i.α),
      ☆(rs = (⬡(toIx (Ix.E ☆i) r), ⬡(toIx (Ix.E ☆i) s))) := by
    transfer
    exact ⟨_, rfl⟩
  convert ht δ rs using 1
  unfold fixedPanel
  transfer +merge [hrs]
  rw [hrs]
  rfl

end SectionConjecture.LogBound.SeedCategory
