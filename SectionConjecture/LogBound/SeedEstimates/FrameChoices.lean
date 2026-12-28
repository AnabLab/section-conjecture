import SectionConjecture.LogBound.SeedEstimates.FramePage

/-!
# A finite list of simultaneous frame changes on a fixed moving page

Trmark 187–220, trcal 114–189. Choose representatives of the
whole reset on the source. This keeps the same action at repeated
uses of one bin. The index of allowed changes need not be finite.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.M5.FrameReset

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence PeriodBounds
open Grid HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates Arena
open Schanuel Circuit BundleLabels Seating Transport Transport.PeriodCalibration
open HodgeState ArchSlice.Wire.Letters Matrix
open scoped Alphabet

/-- Every simultaneous frame change is represented by one allowed
choice on the entire issued sample, including the original feed maps. -/
theorem finite_choices {B : Type} {ι : B → Type} [∀ b, DecidableEq (ι b)]
    [∀ b, Fintype (ι b)] {R : B → ℕ → Type} {Y : Type} [AddCommGroup Y]
    (m : SampleProduct ι R Y) {U : Type}
    (d : U → ∀ b (K : Region), R b K.len → GL (ι b) ℤ_[2]) :
    ∃ pool : Finset U, pool.card ≤ Nat.card (∀ j, Equiv.Perm (m.src.X j)) ∧
      ∀ x, ∃ y ∈ pool, (∀ j, move (d y) (m.src.feed j) = move (d x) (m.src.feed j)) ∧
        sample (d y) m = sample (d x) m := by
  classical
  let code (x : U) : ∀ j, Equiv.Perm (m.src.X j) :=
    fun j => (move (d x) (m.src.feed j)).toEquiv
  letI := Fintype.ofFinite (Set.range code)
  refine ⟨Finset.univ.image (Set.rangeSplitting code), ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective _ Subtype.val_injective
  intro x
  let z : Set.range code := ⟨code x, x, rfl⟩
  let y := Set.rangeSplitting code z
  have same : code y = code x := Set.apply_rangeSplitting code z
  have moves (j : m.src.J) : move (d y) (m.src.feed j) = move (d x) (m.src.feed j) :=
    AddEquiv.toEquiv_injective (congrFun same j)
  refine ⟨y, Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩, moves, ?_⟩
  have feeds (j : m.src.J) : change (d y) (m.src.feed j) = change (d x) (m.src.feed j) := by
    have h := moves j
    generalize m.src.feed j = f at h ⊢
    cases f with
    | anchor => rfl
    | seed b K q e =>
      refine congrArg (fun a => (Feed.seed b K q a : Feed ι R (m.src.X j))) ?_
      apply AddEquiv.ext
      intro v
      simpa only [move, AddEquiv.trans_apply, AddEquiv.symm_apply_apply] using
        DFunLike.congr_fun h (e v)
  exact congrArg (fun feed : ∀ j, Feed ι R (m.src.X j) =>
    (⟨{ m.src with feed := feed }, m.pat⟩ : SampleProduct ι R Y)) (funext feeds)

end SectionConjecture.LogBound.SeedEstimates.M5.FrameReset
