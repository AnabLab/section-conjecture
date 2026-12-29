import SectionConjecture.LogBound.SeedEstimates.FixedPage
import SectionConjecture.LogBound.SeedEstimates.ResetMirror

/-!
# Anchor changes on the actual emitted list

Trmark 298–318. The identifications of the page and the seed reset use
the same input wire. A single relabelling works for all the observed
lists, before picking a marked point or an angle.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.BlockPage

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Circuit Arena Grid Nonstandard Wire Wire.Register ValuedLattice
open HodgeBounds M5 FrameReset DigitWindows Matrix
open scoped Grid Alphabet

universe w
variable {B : Type} {I : B → Type} [∀ b, Fintype (I b)] [∀ b, DecidableEq (I b)]
    {R : B → ℕ → Type} {P : Type w} [Core.Fits.{w}] {σ : BlockShape}
    {A : P → PairedData} (p : ∀ π, BlockPage I R σ (A π))
    (f : ∀ π, (A π).W →+ (A π).W)

/-- Work on the actual emitted list and its given order. -/
theorem preserves_emission (h : ∀ π, (p π).Preserves (f π)) :
    ∀ᵂ M, ∀ {π : ★ P} {a : ★ Arena} {T : ★ℝ} {U : Wire}
      {x : ★(BlockStates I R a) → U.Register a}
      (d : ★(∀ b (L : Region), R b L.len → GL (I b) ℤ_[2])) (s : Hom U U),
      Emits p π T x → ☆(HEq s (wireChange d (p π))) →
      ∃ (F : Hom U U) (e : Relabel U U),
        ☆(HEq F (f π)) ∧ F.Surj ∧ F.comp s = s.comp F ∧ e.Mirrors F ∧
          ∀ song, e.play (x song) = x song := by
  eventually M =>
  rintro π a T U x d s ⟨K, v, j, page, value⟩ reset
  simp only [value]
  clear value x
  unfold IsPage at page
  have same : U = ☆(A π) := by
    transfer +merge [page]
    exact (Sigma.mk.inj page).1
  subst U
  let F : Hom ☆(A π) ☆(A π) := ☆(f π)
  have onto : F.Surj := by
    unfold Grid.Hom.Surj F
    transfer +merge
    exact (h π).1.surjective
  have commute : F.comp s = s.comp F := by
    unfold Grid.Hom.comp F
    transfer +merge [reset]
    rw [eq_of_heq reset]
    exact (h π).2 d
  refine ⟨F, ?_⟩
  suffices ∃ e : Relabel ☆(A π) ☆(A π), e.Mirrors F ∧ ∀ song : ★(BlockStates I R a),
      e.play (inputs v j T song) = inputs v j T song by
    obtain ⟨e, mirror, fixed⟩ := this
    exact ⟨e, by unfold F; transfer +merge; rfl, onto, commute, mirror, fixed⟩
  unfold Relabel.Mirrors Relabel.play inputs F
  transfer +merge [page]
  have hp := eq_of_heq (Sigma.mk.inj page).2
  obtain ⟨e, mirror, fixed⟩ := (h π).1
  rw [← hp] at fixed
  exact ⟨e, mirror, fixed a T⟩

/-- Pulling the anchor labels back preserves every live input of the
measured family. The flags on seed blocks remain those of the given list. -/
theorem preserves_live (h : ∀ π, (p π).Preserves (f π)) :
    ∀ᵂ M, ∀ [Arith M] [BandRules M] {π : ★ P} {a : ★ Arena} {T : ★ℝ} {U : Wire}
      {x : ★(BlockStates I R a) → U.Register a}
      (d : ★(∀ b (L : Region), R b L.len → GL (I b) ℤ_[2])) (s : Hom U U)
      {ρ : ★ℝ} {t : Temp} (b : RegisterModel ρ a t),
      Emits p π T x → ☆(HEq s (wireChange d (p π))) →
      ∃ F : Hom U U, ☆(HEq F (f π)) ∧ F.Surj ∧ F.comp s = s.comp F ∧
        ∀ song, Live ρ t (x song) → push F (b.obj (x song)) = b.obj (x song) := by
  eventually M =>
  intro _ _ π a T U x d s ρ t b emitted reset
  obtain ⟨F, e, word, onto, square, mirror, fixed⟩ :=
    ‡(preserves_emission p f h) d s emitted reset
  exact ⟨F, word, onto, square, fun song live =>
    (‡FrameReset.input_live b e F _ _ mirror (fixed song) live).2⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.BlockPage
