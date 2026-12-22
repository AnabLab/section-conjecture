import SectionConjecture.AbelianVarieties.ChartMap

/-!
# A field of definition for finitely many regular functions

In Proposition 11.1 the chosen chart is over the algebraic closure
of the rationals and the arithmetic graph is over a number field.
Enlarging that field once suffices to evaluate a finite list of chart
functions at any point with the specified coordinates in the graph.
-/

open IntermediateField

namespace SectionConjecture.AV

noncomputable section

variable (F : Type) [Field F] (K : Type) [Field K] [Algebra F K]
  {k : Type} [Field k] [Algebra k K] {R : Type} [CommRing R] [Algebra k R]
  {s : Finset R}

theorem coefficients (hs : Algebra.adjoin k (s : Set R) = ⊤) (x : R) :
    ∃ T : Finset k, ∀ (q : R →ₐ[k] K) (L : IntermediateField F K),
      (∀ a ∈ T, algebraMap k K a ∈ L) → (∀ i : s, q i ∈ L) → q x ∈ L := by
  classical
  have hx : x ∈ Algebra.adjoin k (s : Set R) := by simp [hs]
  induction hx using Algebra.adjoin_induction with
  | mem y hy => exact ⟨∅, fun _ _ _ h => h ⟨y, hy⟩⟩
  | algebraMap r =>
    refine ⟨{r}, fun q _ ht _ => ?_⟩
    rw [AlgHom.commutes]
    exact ht _ (Finset.mem_singleton_self r)
  | add _ _ _ _ ha hb =>
    obtain ⟨T, ht⟩ := ha
    obtain ⟨U, hu⟩ := hb
    refine ⟨T ∪ U, fun q L h he => ?_⟩
    rw [map_add]
    exact L.add_mem (ht q L (fun _ hx => h _ (Finset.mem_union_left _ hx)) he)
      (hu q L (fun _ hx => h _ (Finset.mem_union_right _ hx)) he)
  | mul _ _ _ _ ha hb =>
    obtain ⟨T, ht⟩ := ha
    obtain ⟨U, hu⟩ := hb
    refine ⟨T ∪ U, fun q L h he => ?_⟩
    rw [map_mul]
    exact L.mul_mem (ht q L (fun _ hx => h _ (Finset.mem_union_left _ hx)) he)
      (hu q L (fun _ hx => h _ (Finset.mem_union_right _ hx)) he)

variable [CharZero F] [CharZero K] [CharZero k] [Algebra.IsAlgebraic ℚ k]

theorem field_of_definition (hs : Algebra.adjoin k (s : Set R) = ⊤)
    {ι : Type} [Finite ι] (b : ι → R) :
    ∃ B : IntermediateField F K, FiniteDimensional F B ∧
      ∀ (q : R →ₐ[k] K) (L : IntermediateField F K), B ≤ L →
        (∀ i : s, q i ∈ L) → ∀ i, q (b i) ∈ L := by
  classical
  choose T ht using fun i => coefficients F K hs (b i)
  let S : Set K := algebraMap k K '' (⋃ i, (T i : Set k))
  have hf : S.Finite := (Set.finite_iUnion fun i => (T i).finite_toSet).image _
  let := hf.fintype
  refine ⟨adjoin F S, finiteDimensional_adjoin (fun z hz => ?_), fun q L h he i =>
    ht i q L (fun a ha => h (subset_adjoin F S ⟨a, Set.mem_iUnion.mpr ⟨i, ha⟩, rfl⟩)) he⟩
  obtain ⟨a, _, rfl⟩ := hz
  have ha : IsAlgebraic ℚ (algebraMap k K a) :=
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a).algebraMap
  exact (ha.tower_top F).isIntegral

end
end SectionConjecture.AV
