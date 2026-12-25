import SectionConjecture.LogBound.SignalTerms.Tree
import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Center

/-!
# Evaluating whole trees of block gates

Addendum, Lemma 22.1 (W1)–(W2). Isometries commute with
evaluation, so a common tensor factor passes through every
intermediate chord. Replacing each leaf of one instruction by
a full instruction realizes the product of the two expressions.
-/

namespace SectionConjecture.LogBound.PlacementMean

noncomputable section

open OAI.NumberTheory.Transcendence.Schanuel
open Circuit CAT

variable {R : Type*} [GateSystem R] {X : R → Type*} [Wires X]
    [∀ A, MetricSpace (X A)] [∀ A, Space (X A)] [IsometricGates X]
    {A B : R}

variable {α β : Type}

/-- Replace each block by another geodesic instruction. -/
def substitute (T : SignalTerms.Tree α) (g : α → SignalTerms.Tree β) :
    SignalTerms.Tree β :=
  match T with
  | .leaf a => g a
  | .mix u v t => .mix (substitute u g) (substitute v g) t

section
variable {Y Z : Type*} [MetricSpace Y] [Space Y] [MetricSpace Z] [Space Z]

/-- Evaluation with an isometry applied to all leaves. -/
theorem carry (T : SignalTerms.Tree α) {h : Y → Z} (hh : Isometry h)
    (f : α → Y) (g : α → Z) (he : ∀ a, g a = h (f a)) :
    T.value g = h (T.value f) := by
  induction T with
  | leaf a => exact he _
  | mix u v t hu hv => rw [SignalTerms.Tree.value, SignalTerms.Tree.value, map_chord hh, hu, hv]

/-- Read an expanded tree by evaluating the inserted blocks first. -/
theorem blocks (T : SignalTerms.Tree α) (g : α → SignalTerms.Tree β) (f : β → Y) :
    (substitute T g).value f = T.value (fun a => (g a).value f) := by
  induction T with
  | leaf => rfl
  | mix u v t hu hv => rw [substitute, SignalTerms.Tree.value, hu, hv, SignalTerms.Tree.value]

end

/-- Product of instructions, with each pair of leaf labels retained. -/
def product (T : SignalTerms.Tree α) (U : SignalTerms.Tree β) :
    SignalTerms.Tree (α × β) :=
  substitute T fun a => substitute U fun b => .leaf (a, b)

/-- A full product is again one geodesic expression in block leaves. -/
theorem product_value (T : SignalTerms.Tree α) (U : SignalTerms.Tree β)
    (f : α → X A) (g : β → X B) :
    (product T U).value (fun i => f i.1 ⊠ g i.2) = T.value f ⊠ U.value g := by
  rw [product, blocks]
  apply carry T (isometry_pack_right _) f
  intro a
  rw [blocks]
  exact carry U (isometry_pack_left _) g _ (fun _ => rfl)

/-- Every tree has a positive cost. -/
theorem one_le_cost (T : SignalTerms.Tree α) : 1 ≤ T.cost := by
  cases T <;> simp [SignalTerms.Tree.cost]

/-- Substituting trees of cost at most `k` multiplies the cost by at most `k`. -/
theorem cost_substitute_le (T : SignalTerms.Tree α) {g : α → SignalTerms.Tree β} {k : ℕ}
    (hk : 1 ≤ k) (hg : ∀ a, (g a).cost ≤ k) : (substitute T g).cost ≤ T.cost * k := by
  induction T with
  | leaf a => simpa [substitute, SignalTerms.Tree.cost] using hg a
  | mix u v t hu hv =>
    simp only [substitute, SignalTerms.Tree.cost]
    nlinarith

/-- Relabelling the leaves keeps the cost. -/
theorem cost_substitute_leaf (T : SignalTerms.Tree α) (g : α → β) :
    (substitute T fun a => .leaf (g a)).cost = T.cost := by
  induction T with
  | leaf => rfl
  | mix u v t hu hv => simp only [substitute, SignalTerms.Tree.cost, hu, hv]

/-- The cost of a product is at most the product of the costs. -/
theorem cost_product (T : SignalTerms.Tree α) (U : SignalTerms.Tree β) :
    (product T U).cost ≤ T.cost * U.cost :=
  cost_substitute_le T (one_le_cost U) fun _ => (cost_substitute_leaf U _).le

section
variable {Y : Type*} [MetricSpace Y] [Space Y]

/-- Gated substitution: if the inner tree approximates `x`, then the product
tree, with the gate `h c` applied at the leaves of block `c`, approximates the
outer tree evaluated at the gated copies of `x`. Addendum, Lemma 22.1 (W1). -/
theorem product_perturb {γ β : Type} (T : SignalTerms.Tree γ) (S : SignalTerms.Tree β)
    (h : γ → Y → Y) (hh : ∀ c, Isometry (h c)) (f : β → Y) (x : Y) {ε : ℝ}
    (hS : dist (S.value f) x ≤ ε) :
    dist ((product T S).value (fun ci => h ci.1 (f ci.2))) (T.value fun c => h c x) ≤ ε := by
  rw [product, blocks]
  refine T.perturb fun c => ?_
  rw [blocks, carry S (hh c) f (g := fun b => (SignalTerms.Tree.leaf (c, b)).value _)
    (fun _ => rfl), (hh c).dist_eq]
  exact hS

end

end
end SectionConjecture.LogBound.PlacementMean
