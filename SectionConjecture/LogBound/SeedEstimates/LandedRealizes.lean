import SectionConjecture.LogBound.SeedEstimates.LandingAssembly
import SectionConjecture.LogBound.SeedEstimates.LandingSample

/-!
# The actual ordered evaluation at a displaced lift

Use the original slot equalities, with the same common diagonal
return at every occurrence. The label and the phase belong to the
new landing chart, independently of the reference data.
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

/-- Assemble notes without a second reference evaluation. -/
theorem Assembly.landed_realizes (f : Assembly q a) :
    ∀ᵂ M, ∀ [AutWorld M] [BandRules M] [IndexWorld M] {S : Transport.Scale}
      {A : Type w} (g : q.Slot → SamplesAt S A) (l : A)
      {β : ★ℝ} (h : S.Phase β) (y : ★(q.Samples)),
      (∀ i, (g i).RealizesAt () l h (n := (q.ask i).frame) ☆(y i)) →
      (f.landed g).RealizesAt () l h (n := s.n) ☆(a.play y) := by
  induction f with
  | pair r =>
    eventually M =>
    intro _ _ _ S A g l β h y read
    apply (‡(Emission.rename_frame r.frame_eq) _ (read ())).congr
    transfer +merge
    rfl
  | unit =>
    eventually M =>
    intro _ _ _ S A g l β h y read
    apply (‡LeafData.RealizesAt.unit (L := fun _ : Unit => A) () l h).congr
    transfer +merge
    rfl
  | @dual s q a f ih =>
    eventually M =>
    intro _ _ _ S A g l β h y read
    have r := ‡ih g l h y read
    apply (‡(LeafData.RealizesAt.dual (n := s.n)) r).congr
    transfer +merge
    rfl
  | @tensor s t q r p v f f' ih jh =>
    eventually M =>
    intro _ _ _ S A g l β h y read
    let yl : ★(q.Samples) := ☆(fun i => y (.inl i))
    let yr : ★(r.Samples) := ☆(fun i => y (.inr i))
    have left := ‡ih (fun i => g (.inl i)) l h yl (fun i =>
      (read (.inl i)).congr (‡(Emission.tensor_left (q := q) (r := r)) y i))
    have right := ‡jh (fun i => g (.inr i)) l h yr (fun i =>
      (read (.inr i)).congr (‡(Emission.tensor_right (q := q) (r := r)) y i))
    apply (‡(LeafData.RealizesAt.tensor (n := s.n) (n' := t.n)) left right).congr
    dsimp only [yl, yr]
    transfer +merge
    rfl

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.Requests
