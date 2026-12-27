import SectionConjecture.LogBound.SeedEstimates.LabelledLeaf

/-!
# Issuing the two blocks at a fuel occurrence

The hot register comes first, as required by the reset in `NoteBounds.reads`.
The chosen seed page uses the same grade and order for every song at this width.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.OrdinaryTree

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus Transport Wire Wire.Register ValuedLattice
open FlagInterpolation hiding ht Maps
open Schanuel Circuit HodgeBounds MarkedWires Arena DigitWindows
open scoped LaurentSeries Alphabet

universe w

variable {B : Type} {I : B → FI} {R : B → ℕ → Type} {P : Type w} [Core.Fits.{w}]
  {band : P → Region} {n : FI}

/-- Transfer the one-block seed page, keeping its order together with its wire. -/
private theorem LeafSeat.emits_seedPage (s : LeafSeat I R band n) :
    ∀ᵂ M, ∀ {a : ★ Arena} (π : ★ P) (T : ★ℝ),
      Emits s.seedPage π T (s.seedSource (a := a) π T) := by
  eventually M =>
  intro a π T
  unfold Emits IsPage inputs LeafSeat.seedSource LeafSeat.cut
  transfer +merge
  exact ⟨_, _, _, rfl, fun song => (SamplePages.one_input T song (s.feed π)).symm⟩

/-- The issued inputs of the leaf are the hot anchor followed by the selected grade. -/
theorem LeafSeat.emitsSource (s : LeafSeat I R band n) : s.EmitsSource := by
  unfold EmitsSource
  eventually M =>
  intro a π t lo
  exact ‡(emits_pack (fun π => BlockPage.anchor true (band π) n) s.seedPage)
    (‡(emits_anchor (Ib := cols I) (Rb := R) band n) lo rfl (K := cut band π) rfl).2
    (‡(LeafSeat.emits_seedPage s) π t.width)

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.OrdinaryTree
