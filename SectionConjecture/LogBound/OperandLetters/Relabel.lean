import SectionConjecture.LogBound.OperandLetters.Address

/-!
# The same two geodesic trees on the sheet alphabet

Trmean 37–109. The cost and the strip widths do not depend on
the labels of the leaves. Use the original budget of the pair.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.OperandLetters

noncomputable section

open OAI.NumberTheory.Transcendence Schanuel
open PlacementMean FullRows

variable {I J : Type} {n : ℕ}

variable {α β : Type} {C K ζ : ℝ} {hC : 0 < C}

/-- Relabel a pair without choosing another budget. The map need not be injective. -/
def relabel (B : GatedTrees.Pair α hC K ζ) (f : α → β) : GatedTrees.Pair β hC K ζ where
  o := f B.o
  tree e := substitute (B.tree e) (fun a => .leaf (f a))
  N := B.N
  cost e := (cost_substitute_leaf _ f).le.trans (B.cost e)
  b := B.b

variable (B : GatedTrees.Pair α hC K ζ) (f : α → β)

@[simp]
theorem relabel_o : (relabel B f).o = f B.o := rfl

theorem relabel_tree (e : Bool) :
    (relabel B f).tree e = substitute (B.tree e) (fun a => .leaf (f a)) := rfl

@[simp]
theorem relabel_cost (e : Bool) : ((relabel B f).tree e).cost = (B.tree e).cost :=
  cost_substitute_leaf _ _

theorem relabel_value {X : Type*} [MetricSpace X] [CAT.Space X] (v : β → X) (e : Bool) :
    ((relabel B f).tree e).value v = (B.tree e).value (v ∘ f) :=
  blocks _ (fun a => .leaf (f a)) v

theorem width_substitute (T : SignalTerms.Tree α) (H δ : ℝ) :
    (substitute T (fun a => .leaf (f a))).width H δ = T.width H δ := by
  induction T with
  | leaf => rfl
  | mix u v t hu hv => simp only [substitute, SignalTerms.Tree.width, hu, hv]

@[simp]
theorem relabel_radius (R : ℝ) (e : Bool) : (relabel B f).radius R e = B.radius R e :=
  congrArg (R * ·) (width_substitute f (B.tree e) _ _)

@[simp]
theorem relabel_width : (relabel B f).width = B.width := by
  simp only [GatedTrees.Pair.width, relabel_radius]

end
end SectionConjecture.LogBound.OperandLetters
