import SectionConjecture.LogBound.SeedEstimates.LandingSelected
import SectionConjecture.LogBound.SeedEstimates.LandingCosts
import SectionConjecture.LogBound.SeedEstimates.RequestSamples

/-!
# The centre grading and selected note in the original product order

An assembly is fixed before the stage. At the stage take the local
leaves in its exact order. The two directions of the grading and
the cost of the note propagate with the exponent of the requests.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.Requests

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid Transport OrdinaryTree

universe z v w

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {d E : Subtype P}
    [Tangent.Current] {N : Generators d} {B : Tests N}
    {s : Input E.1.A (EmbeddingReturn E.1)} {q : Requests.{z,v} B E s} {a : q.Emission}

section

variable [M : World] [Arith M] [AutWorld M] [BandRules M] [IndexWorld M]
    {S : Transport.Scale} {A : Type w}

abbrev SamplesAt (S : Transport.Scale) (A : Type w) := LeafData S Unit (fun _ => A)

/-- Use the given leaves, in the syntactic order of the emission. -/
def Assembly.landed (u : Assembly q a) (g : q.Slot → SamplesAt S A) : SamplesAt S A := by
  induction u with
  | pair => exact g ()
  | unit => exact LeafData.unit _ _
  | dual _ ih => exact (ih g).dual
  | tensor _ _ ih jh =>
    exact (ih (fun i => g (.inl i))).tensor (jh (fun i => g (.inr i)))

def OnLanding (p : S.Pick) (l : A) (d : ℕ) {β : ★ℝ} (w : β ∈ Set.Icc S.b₀ S.b₁)
    (h : S.Phase β) (g : SamplesAt S A) (m : ℕ) : Prop :=
  Casts (g.ν.Y.H p) m ∧ Both (Poly S.k) (g.ν.Y.H p) ∧
    g.SelectedNote (fun _ => p) d m () l w h

end

/-- Both estimates are for one leaf, with the original exponent. -/
theorem Assembly.selected_landed (u : Assembly q a) :
    ∀ᵂ M, ∀ [AutWorld M] [BandRules M] [IndexWorld M]
      {S : Transport.Scale} [Giant S.k] {A : Type w} {p : S.Pick} {l : A}
      {d : ℕ} {β : ★ℝ} [Giant (swell S.k β)] {w : β ∈ Set.Icc S.b₀ S.b₁}
      {h : S.Phase β} (g : q.Slot → SamplesAt S A),
      (∀ i, OnLanding p l d w h (g i) ((q.ask i).selected.cost + (q.ask i).selected.cost)) →
      OnLanding p l d w h (u.landed g) q.exponent := by
  induction u with
  | pair r =>
    eventually M =>
    intro _ _ _ S _ A p l d β _ w h g ok
    exact ok ()
  | unit =>
    eventually M =>
    intro _ _ _ S _ A p l d β _ w h g ok
    exact ⟨Casts.one, Both.one, ‡LeafData.selected_unit (L := fun _ : Unit => A) (fun _ => p) d () l w h⟩
  | dual _ ih =>
    eventually M =>
    intro _ _ _ S _ A p l d β _ w h g ok
    obtain ⟨cast, bound, selected⟩ := ‡ih g ok
    exact ⟨cast.dual, bound.dual, ‡LeafData.SelectedNote.dual cast selected⟩
  | tensor _ _ ih jh =>
    eventually M =>
    intro _ _ _ S _ A p l d β _ w h g ok
    obtain ⟨ca, ba, sa⟩ := ‡ih (fun i => g (.inl i)) (fun i => ok (.inl i))
    obtain ⟨cb, bb, sb⟩ := ‡jh (fun i => g (.inr i)) (fun i => ok (.inr i))
    exact ⟨ca.tensor cb, ba.tens bb, ‡LeafData.SelectedNote.tensor ca cb sa sb⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.Requests
