import SectionConjecture.LogBound.PassiveWindows.TemplateProducts

/-!
# The pair of programs of the template products

Lemma 22.1 (`lem:compile5`, trmean.tex 37–109), P3 of the plan on #2100: one pair of programs
serves every marking at both places. Its trees are the operand trees `E e` with every leaf `ℓ`
replaced by the expanded tree of that leaf (`blueprint/Proof-TemplateProducts.md` §§4–5: "On each
placement use the expanded tree of §4"). Its clipping letter is `(γ₀, none)` for a reserved leaf
`γ₀` (§5, "Uniform choices": "A separate clipping letter acts as the literal identity"), which
the trees never read. Its budget is chosen once by `SignalTerms.prepare` for the larger of the two
costs (§5: "Count the tree of block gates just once, even when there are many samples"; trmean.tex
63–65 and 101–106: "The finitely many errors can be made to sum to at most `ζ`").

* `GatedTrees.Pair.ofTemplates`: the pair, for a positive total `ζ` of the steps; with
  `S ℓ := chords (θ ℓ)` it is the pair of `ValuedProducts.templates_pair` and
  `ArchProducts.templates_pair`.
* `GatedTrees.Pair.ofTemplates_tree`: its trees are the grafted trees, which is the hypothesis `hB`
  of `ArchProducts.expansion_pair` and of the two `templates_pair`;
  `GatedTrees.Pair.ofTemplates_o`: its clipping letter is `(γ₀, none)`.
* `GatedTrees.Pair.ofTemplates_value`: the trees are read at the letters `(ℓ, some i)` only, so the
  gate of the clipping letter does not enter their value.
-/

namespace SectionConjecture.LogBound.GatedTrees.Pair

noncomputable section

open OAI.NumberTheory.Transcendence PlacementMean

variable {γ β : Type} {C ζ : ℝ}

/-- **The pair of programs of the template products** (P3 of the plan for `lem:compile5`;
Proof-TemplateProducts §§4–5). Its trees are the operand trees `E e` with each leaf `ℓ` replaced
by `expansion (S ℓ) n`, its clipping letter is `(γ₀, none)` for a reserved leaf `γ₀`, its bound
`N` is the larger of the two costs, and its budget is any one given by `SignalTerms.prepare`. The
total `ζ` of the steps must be positive, since a budget has a positive step and every tree has
positive cost. -/
def ofTemplates (hC : 0 < C) (K : ℝ) (hζ : 0 < ζ) (E : Bool → SignalTerms.Tree γ)
    (S : γ → SignalTerms.Tree β) (n : ℕ) (γ₀ : γ) : Pair (γ × Option (Slot n × β)) hC K ζ where
  o := (γ₀, none)
  tree e := graft (E e) fun ℓ => expansion (S ℓ) n
  N := max (graft (E false) fun ℓ => expansion (S ℓ) n).cost
    (graft (E true) fun ℓ => expansion (S ℓ) n).cost
  cost e := by
    cases e
    exacts [le_max_left _ _, le_max_right _ _]
  b := Classical.choice (SignalTerms.prepare _ _ hζ)

variable (hC : 0 < C) (K : ℝ) (hζ : 0 < ζ) (E : Bool → SignalTerms.Tree γ)
  (S : γ → SignalTerms.Tree β) (n : ℕ) (γ₀ : γ)

/-- The trees of `ofTemplates` are the grafted trees: this is the hypothesis `hB` of
`ArchProducts.expansion_pair`, and for `S ℓ := chords (θ ℓ)` that of
`ValuedProducts.templates_pair` and `ArchProducts.templates_pair`. -/
@[simp]
theorem ofTemplates_tree :
    ∀ e, (ofTemplates hC K hζ E S n γ₀).tree e = graft (E e) fun ℓ => expansion (S ℓ) n :=
  fun _ => rfl

/-- The clipping letter of `ofTemplates` is `(γ₀, none)`, so its gate can be the literal
identity (`ho`). -/
@[simp]
theorem ofTemplates_o : (ofTemplates hC K hζ E S n γ₀).o = (γ₀, none) :=
  rfl

/-- The trees of `ofTemplates` never read the clipping letter: at each leaf `ℓ` of `E e` they read
the expanded tree of `S ℓ` at the letters `(ℓ, some i)` only. -/
theorem ofTemplates_value {X : Type*} [MetricSpace X] [Schanuel.CAT.Space X]
    (f : γ × Option (Slot n × β) → X) (e : Bool) :
    ((ofTemplates hC K hζ E S n γ₀).tree e).value f =
      (E e).value fun ℓ => (product (PlacementMean.tree n) (S ℓ)).value fun i => f (ℓ, some i) := by
  simp only [ofTemplates_tree, graft, expansion, blocks]
  rfl

end
end SectionConjecture.LogBound.GatedTrees.Pair
