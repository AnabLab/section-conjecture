import SectionConjecture.Inputs.OpenAI
import SectionConjecture.AbelianVarieties.Cyclic

/-!
# Draft Lemma 7.3 (`lem:zpopen`): a uniform open set for the cyclic dimension

"Let `G/ℚ̄` be abelian and `V ⊆ G` closed irreducible of dimension `e`, contained in no proper
torsion coset. There is a nonempty open `V° ⊆ V` over `ℚ̄` such that `dim G_b ≥ dim G - e` for
`b ∈ V°(ℚ̄)`." Here `G_b` is the connected component of the Zariski closure of `ℤ b`
(`AV.cyclicSubvariety`, of dimension `AV.cyclicDim b`, the quantity in (L)).

We use the non-density theorem of the abelian Zilber–Pink preprint (`Inputs.AbelianZP`, an
`OpenAIInputs` field). Then `V°` is `V` minus the closure of the points of `V` lying in torsion
cosets of codimension `> e`. This is simpler than the draft's route through maximal atypical
subvarieties.
-/

open SAV

namespace SectionConjecture

open AV

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]

/-- **Lemma 7.3.** For `V` closed irreducible in no proper torsion coset, the open set
`U = (closure Z)ᶜ` meets `V`, and every algebraic point `b` of `U ∩ V` has
`dim G ≤ dim G_b + dim V`. -/
theorem lem_zpopen (hZP : Inputs.AbelianZP) (G : AbVar k) (V : Set G.sch.left)
    (hcl : IsClosed V) (hirr : IsIrreducible V) (hno : NoProperTorsionCoset G V) :
    ∃ U : Set G.sch.left, IsOpen U ∧ (U ∩ V).Nonempty ∧
      ∀ b : G.Point k, image b ∈ U ∩ V →
        G.dim ≤ cyclicDim b + topologicalKrullDim V := by
  set Z := Inputs.highCodimension G V
  refine ⟨(closure Z)ᶜ, isClosed_closure.isOpen_compl, ?_, ?_⟩
  · have h := hZP k G V hcl hirr hno
    rw [Set.not_subset] at h
    obtain ⟨z, hzV, hzZ⟩ := h
    exact ⟨z, hzZ, hzV⟩
  · rintro b ⟨hbU, hbV⟩
    by_contra hlt
    rw [not_le] at hlt
    apply hbU
    refine subset_closure ⟨b, rfl, hbV, cyclicSubvariety b, ?_, cyclic_inDivisionHull b⟩
    rwa [cyclicSubvariety_dim]

/-- **Lemma 7.3 inside an abelian subvariety `A`**, as used in Proposition 7.4 with
`A = H × B`. For `V ⊆ A` closed irreducible in no proper torsion coset of `A`, the
open set `U = (closure Z)ᶜ` meets `V`, and every algebraic point `b` of `U ∩ V` has
`dim A ≤ dim G_b + dim V`. The cyclic component `G_b` is computed in the ambient
`G`; it lies in `A` by `cyclicSubvariety_subset`. -/
theorem lem_zpopen_in (hZP : Inputs.RelativeAbelianZP) {G : AbVar k} (A : Subvariety G)
    (V : Set G.sch.left) (hVA : V ⊆ A.carrier) (hcl : IsClosed V) (hirr : IsIrreducible V)
    (hno : NoProperTorsionCosetIn A V) :
    ∃ U : Set G.sch.left, IsOpen U ∧ (U ∩ V).Nonempty ∧
      ∀ b : G.Point k, image b ∈ U ∩ V →
        A.dim ≤ cyclicDim b + topologicalKrullDim V := by
  set Z := Inputs.highCodimensionIn A V
  refine ⟨(closure Z)ᶜ, isClosed_closure.isOpen_compl, ?_, ?_⟩
  · have h := hZP k G A V hVA hcl hirr hno
    rw [Set.not_subset] at h
    obtain ⟨z, hzV, hzZ⟩ := h
    exact ⟨z, hzZ, hzV⟩
  · rintro b ⟨hbU, hbV⟩
    by_contra hlt
    rw [not_le] at hlt
    apply hbU
    refine subset_closure ⟨b, rfl, hbV, cyclicSubvariety b, cyclicSubvariety_subset (hVA hbV),
      ?_, cyclic_inDivisionHull b⟩
    rwa [cyclicSubvariety_dim]

/-- Lemma 7.3 from the `OpenAIInputs` bundle. -/
theorem lem_zpopen_of_inputs (oai : OpenAIInputs) (G : AbVar k) (V : Set G.sch.left)
    (hcl : IsClosed V) (hirr : IsIrreducible V) (hno : NoProperTorsionCoset G V) :
    ∃ U : Set G.sch.left, IsOpen U ∧ (U ∩ V).Nonempty ∧
      ∀ b : G.Point k, image b ∈ U ∩ V →
        G.dim ≤ cyclicDim b + topologicalKrullDim V :=
  lem_zpopen oai.abelianZP G V hcl hirr hno

end SectionConjecture

