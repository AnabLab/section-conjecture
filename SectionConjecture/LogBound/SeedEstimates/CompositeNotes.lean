import SectionConjecture.LogBound.SeedEstimates.GeometricLeaves
import OAI.AlgebraicGeometry.ZilberPink.Transport.RegularSamples
import OAI.AlgebraicGeometry.ZilberPink.Availability.SmoothTensor
import OAI.AlgebraicGeometry.ZilberPink.Availability.TensorGrading

/-!
# The selected note of a composite ordinary input

For #2721 and #3672. Use one lift and one phase for all factors of the
same occurrence. The chart here is the original chart. Placement of a
label in an arithmetic page and a later change of basis are separate.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.LeafData

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid Transport OrdinaryTree Scale
open FlagInterpolation hiding ht Maps

universe z v

section
variable [M : World] [Arith M] [BandRules M] [AutWorld M]
    {S : Transport.Scale} {Ctr : Type z} {L : Ctr → Type v}

/-- The designated leaf note in the original chart. -/
def SelectedNote (a : LeafData S Ctr L) (pk : Ctr → S.Pick) (d q : ℕ)
    (c : Ctr) (l : L c) {β : ★ℝ} (w : β ∈ Set.Icc S.b₀ S.b₁) (u : S.Phase β) : Prop :=
  NoteAt pk a.ν a.flag d q c w u (a.note c l u) 1

theorem selectedNote_iff [TwoAdic M] (a : LeafData S Ctr L) (pk : Ctr → S.Pick)
    (d q : ℕ) (c : Ctr) (l : L c) {β : ★ℝ} (w : β ∈ Set.Icc S.b₀ S.b₁) (u : S.Phase β) :
    a.SelectedNote pk d q c l w u ↔
    let x := a.note c l u
    let g := a.ν.Y.spin (pk c) u.sector
    ☆x.Regular ∧
    S.Surface x 0 q (a.ν.E (pk c)) (a.ν.Y.move (pk c) u.turn) (sailFlag x) ∧
    NearFlags (sharp S.k (d + 3)) (push g.val (a.flag c u.s)) (sailFlag x) ∧
    ∃ ε : ℝ, 0 < ε ∧ NearFlags (vague S.k β ε)
      (push g.val (quiescent (a.ν.Y.H (pk c)))) (sailFlag x) := by
  simp only [SelectedNote, NoteAt, referenceCase, bettiCase, Case.changeBy,
    map_one, GeneralLinearGroup.coe_one, Matrix.map_one _ (map_zero _) (map_one _), one_mul, push_one]
  exact ⟨fun ⟨r,p,b,m,f,g⟩ => ⟨r,⟨p,b,Units.ext m,rfl⟩,f,g⟩,
    fun ⟨r,s,f,g⟩ => ⟨r,s.gloss,s.bound,congrArg Units.val s.move,f,g⟩⟩

end

private theorem regular_dual : ∀ᵂ M,
    ∀ {i : Type} [Fintype i] [DecidableEq i] [FrameIx i] {x : Sm (ixOf i)},
    Displaced.SeedRegular x → Displaced.SeedRegular (Displaced.dualSeed x) := by
  eventually M =>
  intro i _ _ _ x r
  unfold Displaced.SeedRegular at *
  unfold Displaced.dualSeed
  transfer [r]
  exact r.dual

private theorem regular_tensor : ∀ᵂ M, ∀ [IndexWorld M]
    {i j : Type} [Fintype i] [DecidableEq i] [FrameIx i] [Fintype j] [DecidableEq j]
    [FrameIx j] {x : Sm (ixOf i)} {y : Sm (ixOf j)},
    Displaced.SeedRegular x → Displaced.SeedRegular y →
    Displaced.SeedRegular (Displaced.tensSeed x y) := by
  eventually M =>
  intro _ i j _ _ _ _ _ _ x y r s
  unfold Displaced.SeedRegular at *
  unfold Displaced.tensSeed
  transfer [r,s]
  exact r.tensor s

private theorem regular_unit : ∀ᵂ M, ∀ (i : Ix),
    let t : Sm i := ✧(Smooth.unit (⬡i).α)
    ☆t.Regular := by
  eventually M =>
  intro i
  dsimp only
  transfer
  exact Smooth.Regular.unit

private theorem unit_value (n : FI) : ∀ᵂ M,
    (☆(Smooth.unit n.α) : Sm ☆n) = (✧(Smooth.unit (⬡(☆n)).α) : Sm ☆n) := by
  eventually M =>
  transfer
  rfl

theorem selected_unit :
    ∀ᵂ M, ∀ [BandRules M] [AutWorld M] {S : Transport.Scale} [Giant S.k]
      {Ctr : Type z} {L : Ctr → Type v} (pk : Ctr → S.Pick) (d : ℕ)
      (c : Ctr) (l : L c) {β : ★ℝ} [Giant (swell S.k β)]
      (w : β ∈ Set.Icc S.b₀ S.b₁) (u : S.Phase β),
      (unit S L).SelectedNote pk d 0 c l w u := by
  eventually M =>
  intro _ _ S _ Ctr L pk d c l β _ w u
  have := ‡TwoAdic.event
  have : Giant (sExp S.k) := ⟨Giant.huge.exp⟩
  have s := ‡Surface.unit S Unit
  have eq : (unit S L).note c l u = (✧(Smooth.unit (⬡(ixOf Unit)).α) : Sm (ixOf Unit)) := by
    exact ‡(unit_value (FI.of Unit))
  rw [selectedNote_iff]
  dsimp only
  erw [eq]
  refine ⟨?_, ⟨s.gloss, s.bound, s.move, rfl⟩, ?_, 1, one_pos, ?_⟩
  · exact ‡regular_unit (ixOf Unit)
  · dsimp only [unit, ComparisonFamily.unit, Pi.one_apply]
    erw [GeneralLinearGroup.coe_one, push_one, ← s.flag]
    exact .refl _
  · dsimp only [unit, ComparisonFamily.unit, Pi.one_apply]
    erw [quiescent_one, GeneralLinearGroup.coe_one, push_one, ← s.flag]
    exact .refl _

theorem SelectedNote.dual :
    ∀ᵂ M, ∀ [BandRules M] [AutWorld M] {S : Transport.Scale} [Giant S.k]
      {Ctr : Type z} {L : Ctr → Type v} {a : LeafData S Ctr L} {pk : Ctr → S.Pick}
      {d q : ℕ} {c : Ctr} {l : L c} {β : ★ℝ} [Giant (swell S.k β)]
      {w : β ∈ Set.Icc S.b₀ S.b₁} {u : S.Phase β},
      Casts (a.ν.Y.H (pk c)) q → a.SelectedNote pk d q c l w u →
      a.dual.SelectedNote pk d q c l w u := by
  eventually M =>
  intro _ _ S _ Ctr L a pk d q c l β _ w u cast h
  have := ‡TwoAdic.event
  have : Giant (sExp S.k) := ⟨Giant.huge.exp⟩
  rw [selectedNote_iff] at h ⊢
  obtain ⟨r,s,f,ε,e,g⟩ := h
  have t := ‡Surface.dual s
  rw [neg_zero] at t
  refine ⟨?_, ⟨t.gloss, t.bound, t.move, rfl⟩, ?_, ε, e, ?_⟩
  · exact ‡regular_dual (x := a.note c l u) r
  · dsimp only [LeafData.dual, ComparisonFamily.dual]
    erw [push_dual, ← t.flag]
    exact f.dual
  · dsimp only [LeafData.dual, ComparisonFamily.dual]
    erw [cast.read_dual, push_dual, ← t.flag]
    exact g.dual

theorem SelectedNote.tensor :
    ∀ᵂ M, ∀ [BandRules M] [AutWorld M] [IndexWorld M] {S : Transport.Scale} [Giant S.k]
      {Ctr : Type z} {L : Ctr → Type v} {a b : LeafData S Ctr L} {pk : Ctr → S.Pick}
      {d q r : ℕ} {c : Ctr} {l : L c} {β : ★ℝ} [Giant (swell S.k β)]
      {w : β ∈ Set.Icc S.b₀ S.b₁} {u : S.Phase β},
      Casts (a.ν.Y.H (pk c)) q → Casts (b.ν.Y.H (pk c)) r →
      a.SelectedNote pk d q c l w u → b.SelectedNote pk d r c l w u →
      (a.tensor b).SelectedNote pk d (q + r) c l w u := by
  eventually M =>
  intro _ _ _ S _ Ctr L a b pk d q r c l β _ w u ca cb h k
  have := ‡TwoAdic.event
  have : Giant (sExp S.k) := ⟨Giant.huge.exp⟩
  rw [selectedNote_iff] at h k ⊢
  obtain ⟨ra,sa,fa,ε,e,ga⟩ := h
  obtain ⟨rb,sb,fb,δ,f,gb⟩ := k
  have t := ‡Surface.tensor sa sb
  rw [add_zero] at t
  have pos := lt_min e f
  refine ⟨?_, ⟨t.gloss, t.bound, t.move, rfl⟩, ?_, min ε δ, pos, ?_⟩
  · exact ‡regular_tensor (x := a.note c l u) (y := b.note c l u) ra rb
  · dsimp only [LeafData.tensor, ComparisonFamily.tensor]
    erw [push_tens, ← t.flag]
    exact fa.tens fb (BoundLE.nonpos (neg_nonpos.mpr (by positivity)))
  · dsimp only [LeafData.tensor, ComparisonFamily.tensor]
    erw [ca.read_tensor cb, push_tens, ← t.flag]
    exact (ga.relax (BoundLE.cost (neg_le_neg (min_le_left ε δ)))).tens
      (gb.relax (BoundLE.cost (neg_le_neg (min_le_right ε δ))))
      (BoundLE.nonpos (neg_nonpos.mpr pos.le))

end
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.LeafData
