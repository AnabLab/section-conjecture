import SectionConjecture.LogBound.SeedEstimates.InputMirror
import SectionConjecture.LogBound.SeedEstimates.GraphNames
import SectionConjecture.LogBound.SeedEstimates.MapLabel
import SectionConjecture.LogBound.SeedEstimates.FrameSum

/-!
# Reading an ordinary instruction in measured coordinates

Trmark 298–318 and 372–378. The input action, finite relation and
integral output turn are the ones prescribed at this vertex. The
measured presentation works for the entire family of phases.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds
open Nonstandard Grid Wire Wire.Register ValuedLattice MatrixApprox
open DigitWindows (copZ copP)
open scoped Grid

section

variable [M : World] [Arith M] [BandRules M] {a : ★ Arena} {t : Temp}
    {k β : ★ℝ} {v : ℕ} {N : ℕ → ℕ} {b : RegisterModel (sLog k) a t}

/-- A reading in the order of the plan, before passing to the final
display. The action on the input is fixed even for repeated leaves. -/
def PlanStep (d : Measure k β v N b.toValuedLattice) (K : Band)
    {i : FI} {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
    (e : i.α ≃ I) (g : GL i.α ℚ) (p : ★(GL i.α ℤ_[2]))
    {A X : Wire} (f : Hom X X) (r : ★(X.W → (Band.regionWire K i).W → Prop))
    {L : Type} (x : L → A.Register a) (T : L → Case I) (G : L → GL I (★ℚ_[2])) : Prop :=
  A = X ∧ ∃ (s : Hom A A) (u : iGL ℤ_[2] I), SameHom s f ∧
    ☆((⟨⬡(ixOf I), u⟩ : Σ n : FI, GL n.α ℤ_[2]) = ⟨i,p⟩) ∧
    ReadsGraph d K s (asGL ℤ_[2] I u) (inOrder e g)
      (X := X) (Y := ☆(Band.regionWire K i)) ☆(r) x T G

end

namespace PlanStep

set_option maxHeartbeats 400000 in
/-- The two input actions and the two measured turns are joined in
the order of the issued sum, on the same family of samples. -/
theorem sum (i j : FI) :
    ∀ᵂ M, ∀ [IndexWorld M] [BandRules M] {a : ★ Arena} {t : Temp}
      {k β : ★ℝ} {v : ℕ} {N : ℕ → ℕ} {b : RegisterModel (sLog k) a t}
      {d : Measure k β v N b.toValuedLattice} {K : Band}
      {I J L : Type} [Fintype I] [DecidableEq I] [FrameIx I]
      [Fintype J] [DecidableEq J] [FrameIx J]
      {e : i.α ≃ I} {q : j.α ≃ J} {g : GL i.α ℚ} {h : GL j.α ℚ}
      {p : ★(GL i.α ℤ_[2])} {p' : ★(GL j.α ℤ_[2])}
      {A B X Y : Wire} {f : Hom X X} {f' : Hom Y Y}
      {r : ★(X.W → (Band.regionWire K i).W → Prop)}
      {r' : ★(Y.W → (Band.regionWire K j).W → Prop)}
      {x : L → A.Register a} {y : L → B.Register a}
      {T : L → Case I} {U : L → Case J}
      {G : L → GL I (★ℚ_[2])} {H : L → GL J (★ℚ_[2])},
      Coordinates i e → Coordinates j q →
      Valid k K → (∀ l, (T l).Good k) → (∀ l, (U l).Good k) →
      (∀ l, Both Limited (G l)) → (∀ l, Both Limited (H l)) →
      PlanStep d K e g p f r x T G → PlanStep d K q h p' f' r' y U H →
      PlanStep d K (i := FI.of (i.α ⊕ j.α)) (e.sumCongr q) (glSum (g,h))
        ☆(glSum (p,p')) (f.prodMap f')
        ☆(fun (z : X.W × Y.W) v => ∃ a b, r z.1 a ∧ r' z.2 b ∧ joinBands K i j (a,b) = v)
        (fun l => (x l).pack (y l)) (fun l => (T l).sum (U l))
        (fun l => glSum (G l, H l)) := by
  eventually M =>
  intro _ _ a t k β v N b d K I J L _ _ _ _ _ _ e q g h p p' A B X Y f f' r r'
    x y T U G H he hq valid ht hu hg hh left right
  obtain ⟨ax, s, u, hs, hu₀, hl⟩ := left
  obtain ⟨by', s', u', hs', hu₁, hr⟩ := right
  obtain ⟨w, hw, eq⟩ := ‡(Coordinates.sum_turn i j) u u' p p' hu₀ hu₁
  refine ⟨congrArg₂ Wire.prod ax by', s.prodMap s', w, ‡SameHom.join ax by' hs hs', ?_, ?_⟩
  · transfer +merge [hw]
    assumption
  rw [eq, inOrder_sum]
  have := ‡GraphKit.event
  have label := ‡(Coordinates.join i j) e q he hq K
  have out : K.line (I ⊕ J) = ☆(Band.regionWire K (FI.of (i.α ⊕ j.α))) := by
    unfold Band.line Band.wire
    transfer +merge [(‡(Coordinates.sum i j) e q he hq).1]
    exact congrArg (Band.regionWire K) (by assumption)
  have read := ReadsGraph.sum valid ht hu hg hh _ out label hl hr
  refine ‡ReadsGraph.identify read ?_
  transfer +merge
  rfl

/-- Read the same action and relation written on the compiled input wire. -/
theorem compiled (i : FI) :
    ∀ᵂ M, ∀ [BandRules M] {a : ★ Arena} {t : Temp}
      {k β : ★ℝ} {v : ℕ} {N : ℕ → ℕ} {b : RegisterModel (sLog k) a t}
      {d : Measure k β v N b.toValuedLattice} {K : Band}
      {I L : Type} [Fintype I] [DecidableEq I] [FrameIx I]
      {e : i.α ≃ I} {g : GL i.α ℚ} {p : ★(GL i.α ℤ_[2])}
      {A X Y : Wire} {f : Hom X X} {f' : Hom Y Y}
      {r : ★(X.W → (Band.regionWire K i).W → Prop)}
      {r' : ★(Y.W → (Band.regionWire K i).W → Prop)}
      {x : L → A.Register a} {T : L → Case I} {G : L → GL I (★ℚ_[2])},
      PlanStep d K e g p f r x T G → X = Y → SameHom f f' → ☆(HEq r r') →
      PlanStep d K e g p f' r' x T G := by
  eventually M =>
  intro _ a t k β v N b d K I L _ _ _ e g p A X Y f f' r r' x T G read input act eq
  obtain ⟨ax, s, u, same, hu, h⟩ := read
  refine ⟨ax.trans input, s, u, ?_, hu, ‡ReadsGraph.identify h ?_⟩
  · unfold SameHom at *
    transfer +merge [same, act]
    exact same.trans act
  · transfer +merge [input, eq]
    cases input
    cases eq
    rfl

end PlanStep
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
