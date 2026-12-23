import SectionConjecture.Inputs.AbelianZP
import SectionConjecture.AbelianVarieties.Subvariety.Relative

/-!
# Phase 2: abelian Zilber–Pink non-density

Proves the input `OpenAIInputs.relativeAbelianZP`. See `blueprint/Phase2.md`.

The relative statement for `A ⊆ G` is the absolute one for the abelian variety
`A.variety`, transported along the closed immersion `A.variety → G`
(`AbelianVarieties/Subvariety/Relative.lean`).
-/

open SAV

namespace SectionConjecture.Phase2

open AV

/-- **Large, needs further decomposition.** Phase 2. Abelian Zilber–Pink non-density:
openai/math, *The Abelian Zilber–Pink Conjecture* (24 September 2026), Theorem
`thm:nondensity` (`build/sections/01-introduction.tex`, lines 59–71). For an abelian
variety over `ℚ̄` and an irreducible subvariety `X` in no proper torsion coset,
`X ∩ A^{[dim X + 1]}` is not Zariski dense in `X`. The preprint is in the openai/math
package: `.lake/packages/OAI/preprints/The-Abelian-Zilber-Pink-Conjecture-September-24-2026/`.

The proof (§1.3) takes a Zariski-generic sequence of high-codimension points and excludes
it by the auxiliary sequence theorem `thm:sequence` (§2, `prop:sequence-implies-nondensity`),
using tangent positivity (§3), Dill's height inequality when all height scales diverge
(§4), and, for a bounded scale, arithmetic positivity, a local index and the product cut
(§§5–8). openai/math has no Lean statement of the theorem at the pinned commit
(`Inputs/OpenAI.lean`). -/
theorem abelianZP : Inputs.AbelianZP := by
  sorry

/-- The absolute statement for every abelian variety gives the relative one: apply it to
`A.variety`, and move subvarieties, torsion cosets and closures along the closed
immersion `A.variety → G`. -/
theorem relativeAbelianZP_of_abelianZP (h : Inputs.AbelianZP) : Inputs.RelativeAbelianZP := by
  intro k _ _ _ _ G A X hXA hc hi hn hs
  refine h k A.variety (A.incl ⁻¹' X) (hc.preimage A.isClosedEmbedding_incl.continuous)
    (A.isIrreducible_preimage hXA hi) ?_ ?_
  · intro C hC
    obtain ⟨x, hx, hxC⟩ := hn (A.pushCoset C) (A.push_subset C.B)
      (A.inclusion_mem (image C.τ))
      (by show (A.push C.B).dim < A.dim; rwa [A.push_dim, ← A.variety_dim])
    obtain ⟨y, rfl⟩ := (A.range_embed x).mpr (hXA hx)
    exact ⟨y, hx, fun hy => hxC ((A.embed_mem_pushCoset_points C y).mpr hy)⟩
  · have hsub : Inputs.highCodimensionIn A X ⊆
        A.incl '' Inputs.highCodimension A.variety (A.incl ⁻¹' X) := by
      rintro _ ⟨x, rfl, hx, B, hBA, hdim, n, hn0, hnB⟩
      obtain ⟨y, rfl⟩ := (A.range_embed x).mpr (hXA hx)
      refine ⟨image y, ⟨y, rfl, hx, A.restrict B hBA, ?_, n, hn0, ?_⟩, rfl⟩
      · rwa [A.restrict_dim, A.topologicalKrullDim_preimage hXA, A.variety_dim]
      · rwa [A.mem_restrict_points, map_nsmul]
    intro z hz
    have hcl := closure_mono hsub (hs hz)
    rw [A.isClosedEmbedding_incl.closure_image_eq] at hcl
    exact A.isClosedEmbedding_incl.injective.mem_set_image.mp hcl

/-- Relative abelian Zilber–Pink non-density, from the absolute theorem `abelianZP` by
`relativeAbelianZP_of_abelianZP`. -/
theorem relativeAbelianZP : Inputs.RelativeAbelianZP :=
  relativeAbelianZP_of_abelianZP abelianZP

end SectionConjecture.Phase2
