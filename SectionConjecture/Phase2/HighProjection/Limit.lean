import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.NoetherianSpace

/-!
# Limits of subvarieties along a subsequence

§3 of *The Abelian Zilber–Pink Conjecture* (24 September 2026), proof of `lemma:projection`,
replaces a sequence of violating subvarieties by a subsequence that is generic in the closure
of its union. In a Noetherian space this is a minimality argument: take a minimal closed set
that contains infinitely many members of the sequence.
-/

open Filter

namespace SectionConjecture.Phase2.HighProjection

variable {X : Type*} [TopologicalSpace X] [TopologicalSpace.NoetherianSpace X]

/-- A closed irreducible limit of a sequence of nonempty sets: after passing to a subsequence
all members lie in `D`, and every closed set that does not contain `D` contains only finitely
many of them. -/
theorem exists_limit (Z : ℕ → Set X) (hZ : ∀ i, IsIrreducible (Z i)) :
    ∃ (u : ℕ → ℕ) (D : Set X), StrictMono u ∧ IsClosed D ∧ IsIrreducible D ∧
      (∀ i, Z (u i) ⊆ D) ∧
      ∀ T : Set X, IsClosed T → ¬ D ⊆ T → ∀ᶠ i in atTop, ¬ Z (u i) ⊆ T := by
  let S : Set (TopologicalSpace.Closeds X) := {D | ∃ᶠ i in atTop, Z i ⊆ D}
  have hS : S.Nonempty := ⟨⊤, Frequently.of_forall fun i => Set.subset_univ _⟩
  have hwf : WellFounded ((· < ·) : TopologicalSpace.Closeds X → _ → Prop) :=
    (inferInstance : WellFoundedLT (TopologicalSpace.Closeds X))
  let D := hwf.min S hS
  have hD : ∃ᶠ i in atTop, Z i ⊆ D := hwf.min_mem S hS
  have hmin (T : Set X) (hT : IsClosed T) (hDT : ¬ (D : Set X) ⊆ T) :
      ¬ ∃ᶠ i in atTop, Z i ⊆ (D : Set X) ∩ T := fun h => by
    refine hwf.not_lt_min S (x := ⟨D ∩ T, D.isClosed.inter hT⟩) h ?_
    exact lt_of_le_of_ne (fun x hx => hx.1) fun e => hDT fun x hx => by
      have : x ∈ (⟨D ∩ T, D.isClosed.inter hT⟩ : TopologicalSpace.Closeds X) := by
        rw [e]; exact hx
      exact this.2
  obtain ⟨u, hu, huD⟩ := extraction_of_frequently_atTop hD
  refine ⟨u, D, hu, D.isClosed, ⟨?_, ?_⟩, huD, fun T hT hDT => ?_⟩
  · obtain ⟨i, hi⟩ := hD.exists
    exact (hZ i).nonempty.mono hi
  · refine isPreirreducible_iff_isClosed_union_isClosed.mpr fun A B hA hB hAB => ?_
    by_contra hne
    rw [not_or] at hne
    refine (hD.and_eventually ((not_frequently.mp (hmin A hA hne.1)).and
      (not_frequently.mp (hmin B hB hne.2)))).exists.elim ?_
    rintro i ⟨hi, hiA, hiB⟩
    rcases isPreirreducible_iff_isClosed_union_isClosed.mp (hZ i).2 A B hA hB (hi.trans hAB)
      with h | h
    · exact hiA (Set.subset_inter hi h)
    · exact hiB (Set.subset_inter hi h)
  · filter_upwards [hu.tendsto_atTop.eventually (not_frequently.mp (hmin T hT hDT))] with i hi h
    exact hi (Set.subset_inter (huD i) h)

/-- `exists_limit` for finitely many sequences at once. -/
theorem exists_limits {ι : Type*} [Finite ι] (Z : ℕ → ι → Set X)
    (hZ : ∀ i l, IsIrreducible (Z i l)) :
    ∃ (u : ℕ → ℕ) (D : ι → Set X), StrictMono u ∧ ∀ l, IsClosed (D l) ∧ IsIrreducible (D l) ∧
      (∀ i, Z (u i) l ⊆ D l) ∧
      ∀ T : Set X, IsClosed T → ¬ D l ⊆ T → ∀ᶠ i in atTop, ¬ Z (u i) l ⊆ T := by
  classical
  have := Fintype.ofFinite ι
  suffices h : ∀ s : Finset ι, ∃ (u : ℕ → ℕ) (D : ι → Set X), StrictMono u ∧ ∀ l ∈ s,
      IsClosed (D l) ∧ IsIrreducible (D l) ∧ (∀ i, Z (u i) l ⊆ D l) ∧
      ∀ T : Set X, IsClosed T → ¬ D l ⊆ T → ∀ᶠ i in atTop, ¬ Z (u i) l ⊆ T by
    obtain ⟨u, D, hu, h⟩ := h Finset.univ
    exact ⟨u, D, hu, fun l => h l (Finset.mem_univ l)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨id, fun _ => ∅, strictMono_id, fun l hl => absurd hl (Finset.notMem_empty l)⟩
  | insert a s ha ih =>
    obtain ⟨u, D, hu, h⟩ := ih
    obtain ⟨v, D', hv, hD', hDi, hvD, hT⟩ := exists_limit (fun i => Z (u i) a) fun i => hZ _ _
    refine ⟨u ∘ v, Function.update D a D', hu.comp hv, fun l hl => ?_⟩
    rcases Finset.mem_insert.mp hl with rfl | hl
    · rw [Function.update_self]
      exact ⟨hD', hDi, hvD, hT⟩
    · rw [Function.update_of_ne (ne_of_mem_of_not_mem hl ha)]
      obtain ⟨h1, h2, h3, h4⟩ := h l hl
      exact ⟨h1, h2, fun i => h3 (v i),
        fun T hT hD => hv.tendsto_atTop.eventually (h4 T hT hD)⟩

end SectionConjecture.Phase2.HighProjection
