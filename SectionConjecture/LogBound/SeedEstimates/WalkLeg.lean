import SectionConjecture.LogBound.SeedEstimates.WalkAt
import SectionConjecture.LogBound.SeedEstimates.EnlargedRegion
import SectionConjecture.LogBound.SeedEstimates.LandingWindow
import SectionConjecture.LogBound.SeedEstimates.RequestWalk

/-!
# The displaced analytic flags on the two ordinary walks

Both pinned readings remember the displaced mark on the original
frame, even when the numerical cusp estimate has changed.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid Transport Period PadCalculus FlagInterpolation
open scoped Classical

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {d E : Subtype P}
    [Tangent.Current] {N : Generators d} {B : Tests N}

namespace PairRequest

variable (q : PairRequest B E) (V : Set q.Y.B.D.Mark) (k : ℕ)

local instance : HodgeMetric.Rules := HodgeMetric.rules

omit [Tangent.Current] in
private theorem analytic_good [M : World] [Arith M] [BandRules M] [IndexWorld M]
    {i : Ix} [Finite i.E] {c : ★ℝ} (A : AnalyticFrame (Poly c) i.E) {z : ★ℂ}
    (wet : InSmallDisc (Poly c) z) : (A.F z).Good := by
  obtain ⟨m, hm⟩ := inScale_some A.d
  exact good_of_fits ((A.shows wet).fits_iff.mpr hm)

private theorem flag_good :
    ∀ᵂ M, ∀ [BandRules M] [IndexWorld M] [Finite (Ix.E ☆q.n)]
      {X : EstimateFamily ☆q.n} (x : X.Mark), ☆(X = q.onWindow V k) →
      ☆(ModuleFlag.Good (X.hodge x)) := by
  have good := q.selected.window_data.1
  eventually M =>
  intro _ _ _ X x same
  transfer +merge [same]
  subst X
  exact good_of_fits (q.Y.c.fiber_fits good.periodVariation _)

private theorem walk_of_pin {P : Type} {n : FI} (B : P → ℂ → ModuleFlag ℂ n) :
    ∀ᵂ M, ∀ [BandRules M] [IndexWorld M] {i : Ix} [Finite i.E]
      {X : EstimateFamily i} (x : X.Mark) {p : ★P} {z : ★ℂ}
      {F : ModuleFlag (★ℂ) i.E}, F.Good → F = X.flag x →
      ☆(ModuleFlag.Good (X.hodge x)) →
      ☆((⟨⬡i, X.hodge x⟩ : Σ j : FI, ModuleFlag ℂ j) = ⟨n, B ⬡p z⟩) → WalkAt B p z F := by
  eventually M =>
  intro _ _ i _ X x p z F h pin g e
  refine ⟨h, ✧(X.hodge x), ?_, ?_, pin.trans ?_⟩
  · transfer +merge [g]
    exact g
  · transfer +merge [e]
    exact e
  · apply congrArg (asFlt ℂ _)
    transfer +merge
    rfl

/-- Externalize exactly the internal flag at the point on this leg. -/
theorem walk_leg (dir : EmbeddingReturn E.1 → q.Y.ι → ℂ) :
    ∀ᵂ M, ∀ [BandRules M] [IndexWorld M] [Finite (Ix.E ☆q.n)]
      {X : EstimateFamily ☆q.n} {y : X.Mark} {a : X.Slope} {p : ★(EmbeddingReturn E.1)}
      {c : ★ℝ}
      (A : AnalyticFrame (Poly c) (Ix.E ☆q.n)) {z : ★ℂ},
      ☆(X = q.onWindow V k) → ☆(HEq y (q.mark p).y) → ☆(HEq a (dir p)) →
      InSmallDisc (Poly c) z → A.F z = X.flag (X.visit y a z) →
      WalkAt (n := q.n) (fun t z => q.Y.hodge (q.Y.walk (q.mark t).y (dir t) z))
        p z (A.F z) := by
  eventually M =>
  intro _ _ _ X y a p S A z same hy ha wet pin
  let f := fun t z => q.Y.hodge (q.Y.walk (q.mark t).y (dir t) z)
  have hg := ‡(q.flag_good V k) (X.visit y a z) same
  refine ‡(walk_of_pin (n := q.n) f) (X.visit y a z)
    (analytic_good (i := ☆q.n) A wet) pin (by transfer +merge [hg]; exact hg) ?_
  unfold EstimateFamily.visit
  transfer +merge [same, hy, ha]
  subst X
  rw [eq_of_heq hy, eq_of_heq ha]
  rfl

/-- Pair the two legs in the original order, using the same variable. -/
theorem walk_both :
    ∀ᵂ M, ∀ [BandRules M] [IndexWorld M] [Finite (Ix.E ☆q.n)]
      {X : EstimateFamily ☆q.n} {y : X.Mark} {a b : X.Slope} {p : ★(EmbeddingReturn E.1)}
      {c : ★ℝ}
      (A B : AnalyticFrame (Poly c) (Ix.E ☆q.n)) {z : ★ℂ},
      ☆(X = q.onWindow V k) → ☆(HEq y (q.mark p).y) →
      ☆(HEq a (q.slotAt p).a) → ☆(HEq b (q.slotAt p).b) →
      InSmallDisc (Poly c) z → A.F z = X.flag (X.visit y a z) →
      B.F z = X.flag (X.visit y b z) →
      WalkAt (n := q.frame) q.walkFlag p z ((A.F z).tensor (dualF (B.F z))) := by
  let f := fun p : EmbeddingReturn E.1 => (q.slotAt p).a
  let g := fun p : EmbeddingReturn E.1 => (q.slotAt p).b
  let r := fun p z => q.Y.hodge (q.Y.walk (q.mark p).y (f p) z)
  let s := fun p z => q.Y.hodge (q.Y.walk (q.mark p).y (g p) z)
  eventually M =>
  intro _ _ _ X y a b p c A B z same hy ha hb wet left right
  exact ‡(WalkAt.tensor (m := q.n) (n := q.n) r (fun p z => dualF (s p z)))
    (‡(q.walk_leg V k f) (a := a) (y := y) A same hy ha wet left)
    (‡(WalkAt.dual (n := q.n) s)
      (‡(q.walk_leg V k g) (a := b) (y := y) B same hy hb wet right))

end PairRequest
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
