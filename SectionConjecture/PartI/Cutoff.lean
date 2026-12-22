import Mathlib.Topology.NoetherianSpace

/-!
# Draft Theorem 7.5 (`thm:cutoff`): the topological skeleton

The proof of Theorem 7.5 (`thm:cutoff`) has two paragraphs.

* The first is a Noetherian induction on irreducible closed loci `V ⊆ 𝒳`.
  Excepted loci (a constant projection, or an isomorphism graph between two
  coordinates) are recorded directly. On every other `V`, Proposition 7.4
  (`prop:omit`), pulled back to `𝒴_b` and pushed down again, gives a level `b`
  and a proper closed subset of `V` containing every base tuple that is bad at
  some level `n ≥ b`. Induction runs on the irreducible components of that
  subset, taking the maximum of the levels and the union of the finite lists.
* The second ("The twists") makes the bound uniform in the section. Each
  splitting has a bound and finite lists valid on an open neighbourhood, and
  the space of splittings is compact, so a finite subcover gives common bounds.

This file checks the purely topological part of both paragraphs, abstracting
the geometry into hypotheses.

* `Bad n` is the set of points of `𝒳` that are images of tuples at level `n`
  satisfying (7.mv), over all odd split primes `ℓ` and all embeddings.
* `Exc` is the family of excepted loci.
* A finite family `F ⊆ Exc` with `Bad n ⊆ ⋃₀ F` encodes the conclusion
  "lies on an isomorphism graph or has a coordinate in `S_i`": the `S_i` are
  the values of the constant projections of the members of `F`.

## Main statements

* `noetherian_cutoff_of_forall_ge`: the Noetherian induction, with the step
  phrased exactly as in the draft ("for a tuple at level `n ≥ b` ...").
* `noetherian_cutoff`: the same with an antitone `Bad` and the step at level `b`.
* `compact_cutoff`: the finite-subcover step of "The twists".
-/

namespace SectionConjecture.PartI

open TopologicalSpace

variable {X : Type*}

/-- The assertion of Theorem 7.5 (`thm:cutoff`) for base tuples in `A`, with a
bound and finite lists allowed to depend on `A`: there are a level `N` and
finitely many excepted loci covering every point of `A` that is bad at some
level `n ≥ N`. -/
def CutoffOn (Bad : ℕ → Set X) (Exc : Set (Set X)) (A : Set X) : Prop :=
  ∃ N : ℕ, ∃ F : Finset (Set X), (↑F ⊆ Exc) ∧ ∀ n ≥ N, Bad n ∩ A ⊆ ⋃₀ ↑F

namespace CutoffOn

variable {Bad : ℕ → Set X} {Exc : Set (Set X)} {A B : Set X}

theorem empty : CutoffOn Bad Exc ∅ :=
  ⟨0, ∅, by simp, fun _ _ => by simp⟩

/-- Theorem 7.5 (`thm:cutoff`), first paragraph: "If any projection is constant,
record its value. If the locus lies on one of the indicated graphs, we are also
done." An excepted locus is handled by the one-element list `{V}`. -/
theorem of_mem (hV : A ∈ Exc) : CutoffOn Bad Exc A :=
  ⟨0, {A}, by simpa using hV, fun _ _ x hx => ⟨A, by simp, hx.2⟩⟩

/-- Theorem 7.5 (`thm:cutoff`), first paragraph: "taking the maximum of the
resulting bounds ... and the union of the finite lists". -/
theorem union (hA : CutoffOn Bad Exc A) (hB : CutoffOn Bad Exc B) :
    CutoffOn Bad Exc (A ∪ B) := by
  classical
  obtain ⟨N₁, F₁, hF₁, hN₁⟩ := hA
  obtain ⟨N₂, F₂, hF₂, hN₂⟩ := hB
  refine ⟨max N₁ N₂, F₁ ∪ F₂, by simpa [Finset.coe_union] using And.intro hF₁ hF₂, ?_⟩
  intro n hn x ⟨hxn, hx⟩
  have h₁ : (⋃₀ (↑F₁ : Set (Set X))) ⊆ ⋃₀ ↑(F₁ ∪ F₂) :=
    Set.sUnion_mono (by simp [Finset.coe_union])
  have h₂ : (⋃₀ (↑F₂ : Set (Set X))) ⊆ ⋃₀ ↑(F₁ ∪ F₂) :=
    Set.sUnion_mono (by simp [Finset.coe_union])
  rcases hx with hx | hx
  · exact h₁ (hN₁ n (le_of_max_le_left hn) ⟨hxn, hx⟩)
  · exact h₂ (hN₂ n (le_of_max_le_right hn) ⟨hxn, hx⟩)

/-- Finite unions: the combination over the finitely many irreducible components
in Theorem 7.5 (`thm:cutoff`). -/
theorem sUnion {S : Set (Set X)} (hS : S.Finite) (h : ∀ A ∈ S, CutoffOn Bad Exc A) :
    CutoffOn Bad Exc (⋃₀ S) := by
  induction S, hS using Set.Finite.induction_on with
  | empty => simpa using empty
  | @insert a S _ _ ih =>
    rw [Set.sUnion_insert]
    exact union (h a (Set.mem_insert _ _)) (ih fun A hA => h A (Set.mem_insert_of_mem _ hA))

end CutoffOn

/-- The Noetherian induction of Theorem 7.5 (`thm:cutoff`), first paragraph,
with the step phrased as in the draft.

The hypothesis `step` is the paragraph "In all other cases apply ...": for an
irreducible closed `V` that is not excepted, there are a level `b` and a proper
closed `Z ⊊ V` (the union of the images of the `V' ∩ f⁻¹ Z`) such that, "for a
tuple at level `n ≥ b`", a bad base tuple in `V` lies in `Z`. The conclusion
is the sentence "Applied to `𝒳` this proves the assertion for the fixed tower":
one level `N` and finitely many excepted loci cover all bad tuples of level
`n ≥ N`.

The proof is well-founded induction on closed subsets of `X`: decompose a closed
`W` into finitely many irreducible closed `V`, handle excepted `V` directly, and
otherwise apply the induction hypothesis to `Z ⊊ V ⊆ W`. -/
theorem noetherian_cutoff_of_forall_ge [TopologicalSpace X] [NoetherianSpace X]
    (Bad : ℕ → Set X) (Exc : Set (Set X))
    (step : ∀ V : Set X, IsClosed V → IsIrreducible V → V ∉ Exc →
      ∃ b : ℕ, ∃ Z : Set X, IsClosed Z ∧ Z ⊆ V ∧ Z ≠ V ∧ ∀ n ≥ b, Bad n ∩ V ⊆ Z) :
    ∃ N : ℕ, ∃ F : Finset (Set X), (↑F ⊆ Exc) ∧ ∀ n ≥ N, Bad n ⊆ ⋃₀ ↑F := by
  have key : ∀ W : Closeds X, CutoffOn Bad Exc W := by
    intro W
    induction W using WellFoundedLT.induction with
    | _ W ih =>
    obtain ⟨S, hSf, hSc, hSi, hWS⟩ :=
      NoetherianSpace.exists_finite_set_isClosed_irreducible W.isClosed
    rw [hWS]
    refine CutoffOn.sUnion hSf fun V hV => ?_
    by_cases hE : V ∈ Exc
    · exact CutoffOn.of_mem hE
    obtain ⟨b, Z, hZc, hZV, hZne, hbad⟩ := step V (hSc V hV) (hSi V hV) hE
    have hVW : V ⊆ W := hWS ▸ Set.subset_sUnion_of_mem hV
    have hlt : (⟨Z, hZc⟩ : Closeds X) < W := by
      rw [← SetLike.coe_ssubset_coe, Closeds.coe_mk]
      exact Set.ssubset_iff_subset_ne.2
        ⟨hZV.trans hVW, fun h => hZne (hZV.antisymm (hVW.trans h.ge))⟩
    obtain ⟨N, F, hF, hN⟩ := ih _ hlt
    exact ⟨max b N, F, hF, fun n hn x hx =>
      hN n (le_of_max_le_right hn) ⟨hx.1, hbad n (le_of_max_le_left hn) hx⟩⟩
  obtain ⟨N, F, hF, hN⟩ := key ⊤
  exact ⟨N, F, hF, fun n hn x hx => hN n hn ⟨hx, by simp⟩⟩

/-- Theorem 7.5 (`thm:cutoff`), first paragraph, in the form with a single level
in the step. `Antitone Bad` is the sentence "the logarithm condition passes down
to level `b` by norm": a tuple bad at level `n` gives one bad at every level
`m ≤ n`. Then the step only needs to confine the bad tuples of level `b`. -/
theorem noetherian_cutoff [TopologicalSpace X] [NoetherianSpace X]
    (Bad : ℕ → Set X) (hBad : Antitone Bad) (Exc : Set (Set X))
    (step : ∀ V : Set X, IsClosed V → IsIrreducible V → V ∉ Exc →
      ∃ b : ℕ, ∃ Z : Set X, IsClosed Z ∧ Z ⊆ V ∧ Z ≠ V ∧ Bad b ∩ V ⊆ Z) :
    ∃ N : ℕ, ∃ F : Finset (Set X), (↑F ⊆ Exc) ∧ ∀ n ≥ N, Bad n ⊆ ⋃₀ ↑F := by
  refine noetherian_cutoff_of_forall_ge Bad Exc fun V hVc hVi hE => ?_
  obtain ⟨b, Z, hZc, hZV, hZne, hbad⟩ := step V hVc hVi hE
  exact ⟨b, Z, hZc, hZV, hZne, fun n hn =>
    (Set.inter_subset_inter_left _ (hBad hn)).trans hbad⟩

/-- Theorem 7.5 (`thm:cutoff`), paragraph "The twists", last two sentences:
"Its bound and finite lists therefore apply on the open set with the same
reduction at the largest level used. ... A finite subcover gives the desired
common bounds."

Here `S` is the compact space of admissible splittings and `Bad s n` is the bad
set at level `n` for the tower of the splitting `s`. If every `s` has an open
neighbourhood `U` with a single level and finite list of excepted loci valid for
all `t ∈ U`, then one level and one finite list work for all splittings. -/
theorem compact_cutoff {S : Type*} [TopologicalSpace S] [CompactSpace S]
    (Bad : S → ℕ → Set X) (Exc : Set (Set X))
    (hloc : ∀ s : S, ∃ U : Set S, IsOpen U ∧ s ∈ U ∧
      ∃ N : ℕ, ∃ F : Finset (Set X), (↑F ⊆ Exc) ∧ ∀ t ∈ U, ∀ n ≥ N, Bad t n ⊆ ⋃₀ ↑F) :
    ∃ N : ℕ, ∃ F : Finset (Set X), (↑F ⊆ Exc) ∧ ∀ s : S, ∀ n ≥ N, Bad s n ⊆ ⋃₀ ↑F := by
  classical
  let p : Set S → Prop := fun K =>
    ∃ N : ℕ, ∃ F : Finset (Set X), (↑F ⊆ Exc) ∧ ∀ t ∈ K, ∀ n ≥ N, Bad t n ⊆ ⋃₀ ↑F
  have hp : p Set.univ := by
    refine isCompact_univ.induction_on (p := p) ⟨0, ∅, by simp, by simp⟩ ?_ ?_ ?_
    · rintro K L hKL ⟨N, F, hF, hN⟩
      exact ⟨N, F, hF, fun t ht => hN t (hKL ht)⟩
    · rintro K L ⟨N₁, F₁, hF₁, hN₁⟩ ⟨N₂, F₂, hF₂, hN₂⟩
      refine ⟨max N₁ N₂, F₁ ∪ F₂, by simpa [Finset.coe_union] using And.intro hF₁ hF₂, ?_⟩
      have h₁ : (⋃₀ (↑F₁ : Set (Set X))) ⊆ ⋃₀ ↑(F₁ ∪ F₂) :=
        Set.sUnion_mono (by simp [Finset.coe_union])
      have h₂ : (⋃₀ (↑F₂ : Set (Set X))) ⊆ ⋃₀ ↑(F₁ ∪ F₂) :=
        Set.sUnion_mono (by simp [Finset.coe_union])
      rintro t (ht | ht) n hn
      · exact (hN₁ t ht n (le_of_max_le_left hn)).trans h₁
      · exact (hN₂ t ht n (le_of_max_le_right hn)).trans h₂
    · intro s _
      obtain ⟨U, hUo, hsU, hU⟩ := hloc s
      exact ⟨U, mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds hsU), hU⟩
  obtain ⟨N, F, hF, hN⟩ := hp
  exact ⟨N, F, hF, fun s => hN s (Set.mem_univ s)⟩

end SectionConjecture.PartI
