import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.Endomorphisms
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.Generation

/-!
# Recording plain panels in a single jump context

For panels on the same base, use each plot itself to evaluate the connection.
The grading indices must be standard and the connection values must belong
to the field of the stage.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedCategory

open OAI.AlgebraicGeometry.ZilberPink FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems FlagInterpolation
open Period Availability Nonstandard Transport

/-- A panel in the prescribed coordinates tested at a plot on its base. -/
def panelTangent {H : Hall} {I : Type} [DecidableEq I] [Fintype I] (U : Panel 2 H I)
    (d w : I → ℤ) (j : EmbeddingReturn H) (t : Plot H) : TangentData I :=
  ⟨(LogPanel.plain U).shot j, d, w, U.conn.map t.hit⟩

section
variable [M : World] [Arith M] {S : Scale} {X : InternalSystem} {I : Type} [FrameIx I]

/-- The tangent family for an auxiliary panel, using the given jumps and tests. -/
abbrev panelFamily (g : JumpContext S X) (t : Test S X)
    (U : ★(Panel 2 X.X.H (⬡(ixOf I)).α)) (d w : ★((⬡(ixOf I)).α → ℤ)) :
    TangentFamily S (ixOf I) :=
  fun p D => ✧(panelTangent U d w ⬡(g.j p) ⬡(t D))

end

/-- An auxiliary panel needs no new jump context. Its standard degrees and
the values of its connection on the same tests suffice to record it. -/
theorem compatible_auxiliary : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] [IndexWorld M]
    {S : Scale} [LocalComparison S.twist] {X : InternalSystem}
    (g : JumpContext S X) (t : Test S X)
    (I : Type) [DecidableEq I] [Fintype I] [FrameIx I]
    (U : ★(Panel 2 X.X.H (⬡(ixOf I)).α)) (d w : ★((⬡(ixOf I)).α → ℤ))
    (_ : S.Pick), ☆U.Sound →
    ☆(∀ s p, (U.fiber s).W p = std (-w) (-p)) →
    ☆(∀ s, (U.fiber s).F = push (U.P s).val (std d)) →
    (∀ r : I, ∃ a b : ℤ, (a : ★ℤ) = ☆(d ⬡(toIx I r)) ∧ (b : ★ℤ) = ☆(w ⬡(toIx I r))) →
    (∀ D (r s : I), ☆((⬡(t D)).hit (U.conn ⬡(toIx I r) ⬡(toIx I s))) ∈ S.K) →
    ∃ B : FilteredComparison S.diagram I, Records (panelFamily (I := I) g t U d w) B ∧
      CompatiblePanel g t ✧(LogPanel.plain U) B := by
  eventually M =>
  intro _ _ _ S _ X g t I _ _ _ U d w p su hW hF labels conn
  choose a b e using labels
  let A : FormalFlags.Coeff S.K I :=
    fun D => Matrix.of fun r s => ⟨_, conn D r s⟩
  have c : CompatibleData I (panelFamily (I := I) g t U d w) a b A := by
    constructor
    · intro q r
      rw [(e r).1, (e r).2]
      transfer +merge
      exact ⟨rfl, rfl⟩
    · intro q D r s
      simp only [A, Matrix.of_apply]
      transfer +merge
      rfl
  have r : Records (panelFamily (I := I) g t U d w)
      (panelData (I := I) (panelFamily (I := I) g t U d w) a b A) := ⟨_, _, _, c, rfl⟩
  refine ⟨_, r, ‡records_compatiblePanel p r (fun q D => ?_)⟩
  transfer +merge [su, hW, hF]
  exact ⟨rfl, rfl, hW _, hF _, su.conn _⟩

end SectionConjecture.LogBound.SeedCategory
