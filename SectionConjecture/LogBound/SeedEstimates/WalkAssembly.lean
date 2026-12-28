import SectionConjecture.LogBound.SeedEstimates.LandingAssembly
import SectionConjecture.LogBound.SeedEstimates.RequestWalk
import SectionConjecture.LogBound.SeedEstimates.WalkAt

/-!
# The displaced flag of an assembled request

The flag uses only the centre and the disc parameter. Every factor
uses the same marked return, including at repeated occurrences.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.Requests

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid Transport OrdinaryTree Period

universe u v w

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {d E : Subtype P}
    [Tangent.Current] {N : Generators d} {B : Tests N}
    {s : Input E.1.A (EmbeddingReturn E.1)} {q : Requests.{u,v} B E s} {a : q.Emission}

omit [Tangent.Current] in
private theorem reindex {I : Type} {m n : FI} (F : I → ℂ → ModuleFlag ℂ m)
    (G : I → ℂ → ModuleFlag ℂ n)
    (eq : ∀ p z, (⟨m, F p z⟩ : Σ k : FI, ModuleFlag ℂ k) = ⟨n, G p z⟩) :
    ∀ᵂ M, ∀ {J : Type} [FrameIx J] {p : ★I} {z : ★ℂ} {H : ModuleFlag (★ℂ) J},
      WalkAt F p z H → WalkAt G p z H := by
  eventually M =>
  rintro J _ p z H ⟨ok, h, good, e, read⟩
  refine ⟨ok, h, good, ?_, read⟩
  transfer +merge [e]
  exact e.trans (eq _ _)

theorem Assembly.walk_landed (f : Assembly q a) :
    ∀ᵂ M, ∀ [IndexWorld M] [AutWorld M] [BandRules M]
      {S : Transport.Scale} {A : Type w} (g : q.Slot → SamplesAt S A)
      (p : ★(EmbeddingReturn E.1)) (z : ★ℂ),
      (∀ i, WalkAt (n := (q.ask i).frame) (q.ask i).walkFlag p z ((g i).flag () z)) →
      WalkAt (n := s.n) f.walk p z ((f.landed g).flag () z) := by
  induction f with
  | pair r =>
    eventually M =>
    intro _ _ _ S A g p z h
    exact ‡(reindex (m := r.frame) (n := r.input.n) r.walkFlag
      (Assembly.pair.{u,v} r).walk (fun p z => (Assembly.walk_pair r p z).symm)) (h ())
  | unit =>
    eventually M =>
    intro _ _ _ S A g p z _
    exact ‡(WalkAt.unit (P := EmbeddingReturn E.1)) p z
  | @dual s _ _ x ih =>
    eventually M =>
    intro _ _ _ S A g p z h
    exact ‡(WalkAt.dual (n := s.n) x.walk) (‡ih g p z h)
  | @tensor s r _ _ _ _ x y ih jh =>
    eventually M =>
    intro _ _ _ S A g p z h
    exact ‡(WalkAt.tensor (m := s.n) (n := r.n) x.walk y.walk)
      (‡ih (fun i => g (.inl i)) p z (fun i => h (.inl i)))
      (‡jh (fun i => g (.inr i)) p z (fun i => h (.inr i)))

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.Requests
