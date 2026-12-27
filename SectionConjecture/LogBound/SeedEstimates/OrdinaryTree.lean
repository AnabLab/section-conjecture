import SectionConjecture.LogBound.SeedEstimates.SourceRecipe

/-!
# The ordinary tree of the moving register

For #2721, doubt 3 of #3672. The generation and spreading in `trperiod.tex` 1145–1155
and the sums in `trmark.tex` 7–18, 49–58 give a finite construction before the choices in
`trmark.tex` 95–111. We take its ordered tree up to specialization, including the extra cold
targets. The final central restrictions and quotients are outside this tree.

This is conditional on having the ordinary construction of [M] (Addendum, Proposition
"The moving system", (M1)–(M3)). A proof of `LReal` at each scale cannot by itself select it.
The tree retains the input systems and the ordinary frame indices. Realizing the arrows,
frames and input pages at a stage is separate.

The codes are positions in the tree, even when input systems repeat. `recipe_map` identifies
the result of putting stage data at those positions with the precise `SourceRecipe.map`
in `SourceRecipe.src_emits`. In particular `T.recipe.page` and `T.recipe.shape` use the same
ordinary code type and order at every stage.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed

noncomputable section

open OAI.NumberTheory.Transcendence.Groups

universe u v w

namespace SourceRecipe

variable {L : Type u}

/-- Fuel occurrences, in source order. The anchor blocks are separate. -/
def leaves : SourceRecipe L → List L
  | .leaf x => [x]
  | .plus r s => r.leaves ++ s.leaves
  | .cold r _ => r.leaves
  | .hot _ r => r.leaves

/-- Relabelling the sources preserves the order and multiplicity of their occurrences. -/
theorem leaves_map {A : Type v} (f : L → A) (R : SourceRecipe L) :
    (R.map f).leaves = R.leaves.map f := by
  induction R <;> simp_all [map, leaves]

/-- The predicates required by the page construction are exactly those on this list. -/
theorem all_iff_mem_leaves (R : SourceRecipe L) (Q : L → Prop) :
    R.All Q ↔ ∀ x ∈ R.leaves, Q x := by
  induction R with
  | leaf => simp [All, leaves]
  | plus r s hr hs =>
    rw [All, leaves, List.forall_mem_append, hr, hs]
  | cold _ _ h | hot _ _ h => exact h

end SourceRecipe

/-- The part of the ordinary diagram before specialization. `map` is a quotient and
`comap` a pullback. `reframe` records an actual change of coordinates, including one
after a sum when the sum frame is not the desired frame. -/
inductive OrdinaryTree (System : Type u) : Type (max u 1)
  | fuel (n : FI) (system : System)
  | plus (r s : OrdinaryTree System)
  | map (r : OrdinaryTree System) (n : FI)
  | comap (n : FI) (r : OrdinaryTree System)
  | reframe (n : FI) (r : OrdinaryTree System)

namespace OrdinaryTree

variable {System : Type u}

/-- Ordinary output frame. A sum carries the ordered sum frame until explicitly reframed. -/
def root : OrdinaryTree System → FI
  | .fuel n _ | .map _ n | .comap n _ | .reframe n _ => n
  | .plus r s => FI.of (r.root ⊕ s.root)

/-- The finite set of positions, with different copies of a subtree kept disjoint. -/
abbrev codeFI : OrdinaryTree System → FI :=
  OrdinaryTree.rec (motive := fun _ => FI) (fun _ _ => FI.of Unit)
    (fun _ _ i j => FI.of (i ⊕ j)) (fun _ _ i => i) (fun _ _ i => i) (fun _ _ i => i)

/-- One code per occurrence. This type and its `Fintype` instance are ordinary. -/
abbrev Code (T : OrdinaryTree System) : Type := T.codeFI.α

/-- The ordinary framing and system at a position. This lookup need not be injective. -/
def input : (T : OrdinaryTree System) → T.Code → FI × System
  | .fuel n s => fun _ => (n, s)
  | .plus r s => Sum.elim r.input s.input
  | .map r _ | .comap _ r | .reframe _ r => r.input

/-- Evaluate the source rules on the tree with data assigned separately to each occurrence. -/
def compile {L : Type v} : (T : OrdinaryTree System) → (T.Code → L) → SourceRecipe L
  | .fuel _ _, node => .leaf (node ())
  | .plus r s, node => .plus (r.compile (node ∘ Sum.inl)) (s.compile (node ∘ Sum.inr))
  | .map r n, node => .cold (r.compile node) n
  | .comap n r, node | .reframe n r, node => .hot n (r.compile node)

/-- The single ordinary recipe for the page and for all its later evaluations. -/
def recipe (T : OrdinaryTree System) : SourceRecipe T.Code := T.compile id

private theorem map_compile {L : Type v} {A : Type w} (T : OrdinaryTree System)
    (f : L → A) (node : T.Code → L) :
    (T.compile node).map f = T.compile (f ∘ node) := by
  induction T with
  | fuel => rfl
  | plus r s hr hs => exact congrArg₂ SourceRecipe.plus (hr _) (hs _)
  | map r n hr => exact congrArg (SourceRecipe.cold · n) (hr _)
  | comap n r hr | reframe n r hr => exact congrArg (SourceRecipe.hot n) (hr _)

/-- Copying the fixed recipe into a stage gives the source expression evaluated on that
very tree, including every framing anchor and without any choice of new indices. -/
theorem recipe_map {L : Type v} (T : OrdinaryTree System) (node : T.Code → L) :
    T.recipe.map node = T.compile node :=
  T.map_compile node id

/-- The ordered enumeration used by the recipe. -/
def codes (T : OrdinaryTree System) : List T.Code := T.recipe.leaves

/-- Left subtree entries precede all right subtree entries. -/
theorem codes_plus (r s : OrdinaryTree System) :
    (r.plus s).codes = r.codes.map Sum.inl ++ s.codes.map Sum.inr := by
  change (r.compile Sum.inl).leaves ++ (s.compile Sum.inr).leaves = _
  rw [← recipe_map, ← recipe_map, SourceRecipe.leaves_map, SourceRecipe.leaves_map]
  rfl

/-- Every code is used. -/
theorem mem_codes (T : OrdinaryTree System) (c : T.Code) : c ∈ T.codes := by
  induction T with
  | fuel => exact List.mem_singleton.mpr (Subsingleton.elim ..)
  | plus r s hr hs =>
    rw [codes_plus]
    cases c with
    | inl x => exact List.mem_append_left _ (List.mem_map_of_mem (hr x))
    | inr x => exact List.mem_append_right _ (List.mem_map_of_mem (hs x))
  | map _ _ h | comap _ _ h | reframe _ _ h => exact h c

/-- No code is reused, including at a sum of two identical subtrees. -/
theorem codes_nodup (T : OrdinaryTree System) : T.codes.Nodup := by
  induction T with
  | fuel => exact List.nodup_singleton _
  | plus r s hr hs =>
    rw [codes_plus]
    refine (hr.map Sum.inl_injective).append (hs.map Sum.inr_injective) ?_
    intro x hx hy
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, _, h⟩ := List.mem_map.mp hy
    cases h
  | map _ _ h | comap _ _ h | reframe _ _ h => exact h

/-- The number of leaves is fixed before any stage data, even for noninjective evaluations. -/
theorem length_compile {L : Type v} (T : OrdinaryTree System) (node : T.Code → L) :
    (T.compile node).leaves.length = Fintype.card T.Code := by
  have h : T.codes.toFinset = Finset.univ := by
    ext c
    simp [T.mem_codes c]
  rw [← T.recipe_map, SourceRecipe.leaves_map, List.length_map]
  change T.codes.length = _
  rw [← List.toFinset_card_of_nodup T.codes_nodup, h, Finset.card_univ]

/-- To bound the leaf pages of this recipe it suffices to bound all its ordinary codes. -/
theorem recipe_all_iff (T : OrdinaryTree System) (Q : T.Code → Prop) :
    T.recipe.All Q ↔ ∀ c, Q c := by
  rw [SourceRecipe.all_iff_mem_leaves]
  exact ⟨fun h c => h c (T.mem_codes c), fun h c _ => h c⟩

/-- The stage assumptions on used nodes are exactly the simultaneous assumptions at the
ordinary occurrences. -/
theorem compile_all_iff {L : Type v} (T : OrdinaryTree System) (node : T.Code → L)
    (Q : L → Prop) : (T.compile node).All Q ↔ ∀ c, Q (node c) := by
  rw [← T.recipe_map, SourceRecipe.all_map, T.recipe_all_iff]

end OrdinaryTree

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed
