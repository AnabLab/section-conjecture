import SectionConjecture.LogBound.OperandLetters.Relabel

/-!
# The two operands of one marked instruction

Trmean 37–109 and Proof-TemplateProducts §§2, 4–6. Keep the
placed template program for the two evaluation estimates. Its
relabelled copy supplies both terms and the common clipping
letter on the marked alphabet.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.OperandLetters

noncomputable section

open OAI.NumberTheory.Transcendence Schanuel
open PlacementMean FullRows

/-- The data of the two trees in signal units. The leaves on the
left are gated copies and the leaves on the right are references.
The digit counts and interpolation parameters can vary by leaf. -/
structure Design where
  I : Type
  J : Type
  point : SignalTerms.Tree I
  reference : SignalTerms.Tree J
  g : I ⊕ J → ℕ
  θ : ∀ l, Fin (g l) → unitInterval
  half : ∀ l j, (θ l j : ℝ) ≤ 1 / 2
  q : ℕ
  C : ℝ
  K : ℝ
  ζ : ℝ
  positive : 0 < C
  step : 0 < ζ

namespace Design

variable (D : Design)

/-- The original trees with disjoint names for the two kinds of leaves. -/
def E : Bool → SignalTerms.Tree (D.I ⊕ D.J)
  | false => substitute D.point (fun i => .leaf (.inl i))
  | true => substitute D.reference (fun j => .leaf (.inr j))

/-- The list of permutations of each digit presentation, with its chords. -/
def S (l : D.I ⊕ D.J) : SignalTerms.Tree (List Bool) := chords (D.θ l)

/-- The name in the first component of the unused clipping slot has
no effect on the program issued below. -/
private def first {α : Type} : SignalTerms.Tree α → α
  | .leaf a => a
  | .mix u _ _ => first u

/-- Original placement program as used by both template estimates. -/
def placed : GatedTrees.Pair ((D.I ⊕ D.J) × Option (Slot D.q × List Bool))
    D.positive D.K D.ζ :=
  .ofTemplates D.positive D.K D.step D.E D.S D.q (.inl (first D.point))

theorem placed_tree (e : Bool) :
    D.placed.tree e = graft (D.E e) (fun l => expansion (chords (D.θ l)) D.q) :=
  rfl

/-- Alphabet for the gates of the two terms. -/
abbrev α := Alphabet D.I D.J D.q

/-- Pair to be issued to the price program and compiled on the sheets. -/
def pair : GatedTrees.Pair D.α D.positive D.K D.ζ := relabel D.placed letter

@[simp]
theorem pair_o : D.pair.o = .base := rfl

theorem pair_tree (e : Bool) :
    D.pair.tree e = substitute (graft (D.E e) (fun l => expansion (D.S l) D.q))
      (fun a => .leaf (letter a)) :=
  rfl

theorem pair_radius (R : ℝ) (e : Bool) : D.pair.radius R e = D.placed.radius R e :=
  relabel_radius _ _ _ _

variable {X : Type*} [MetricSpace X] [CAT.Space X]

theorem internal (f : D.I ⊕ D.J → X) :
    (D.E false).value f = D.point.value (f ∘ Sum.inl) :=
  by rw [E, blocks]; rfl

theorem target (f : D.I ⊕ D.J → X) :
    (D.E true).value f = D.reference.value (f ∘ Sum.inr) :=
  by rw [E, blocks]; rfl

/-- Read the issued instruction using either template realization.
Only the point and reference cases have to be verified. -/
theorem evaluate (e : Bool) (v : D.α → X)
    (w : (D.I ⊕ D.J) × Option (Slot D.q × List Bool) → X)
    (hp : ∀ i r, v (.point (i, r)) = w (.inl i, some r))
    (hr : ∀ j r, v (.ref (j, r)) = w (.inr j, some r)) :
    (D.pair.tree e).value v = (D.placed.tree e).value w := by
  apply occupied (D.E e) D.S v w
  rintro (i | j) r
  · exact hp i r
  · exact hr j r

end Design

end
end SectionConjecture.LogBound.OperandLetters
