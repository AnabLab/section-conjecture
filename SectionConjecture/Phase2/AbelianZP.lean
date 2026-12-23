import SectionConjecture.Inputs.AbelianZP
import SectionConjecture.AbelianVarieties.Subvariety.Relative
import SectionConjecture.Phase2.GenericSequence
import SectionConjecture.Phase2.HeightQuotient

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
open Filter (Tendsto atTop)

/-- **Large, needs further decomposition.** The all-high case of §2,
`prop:sequence-implies-nondensity`, in *The Abelian Zilber–Pink Conjecture*
(24 September 2026, `02-sequences.tex`, lines 186–336). In `lemma:height-decomposition`,
a low factor would give a positive-dimensional quotient of bounded height on a
subsequence, by comparison of projective and canonical heights. Thus all scales diverge.
The scaled Lie projectors and the copies of slower coordinates give the forbidden data
of `thm:sequence`. Section 4, `thm:all-high` (`04-high.tex`, lines 193–433), excludes
these data by tangent positivity and Dill's height inequality. -/
theorem no_exceptionalSequence_allHigh {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Algebra.IsAlgebraic ℚ k] (G : AbVar k) (X : Set G.sch.left) (hc : IsClosed X)
    (hi : IsIrreducible X) (hn : NoProperTorsionCoset G X)
    (x : ℕ → G.Point k) (C : ℕ → TorsionCoset G) (d : ℕ) (h : ExceptionalSequence X x C d)
    (hhigh : ∀ Q : HeightQuotient G, Tendsto (fun i => Q.height (x i)) atTop atTop) : False := by
  sorry

/-- **Large, needs further decomposition.** The low-factor case of §2,
`prop:sequence-implies-nondensity`, in *The Abelian Zilber–Pink Conjecture*
(24 September 2026, `02-sequences.tex`, lines 186–336). Compose an isogeny back from
the product in `lemma:height-decomposition` with the map to `Q.A`. By height comparison
and `eq:sequence-nondegenerate`, the fastest high factor on which this composite is
nonzero would contradict boundedness on `Q`. Thus the low factor surjects onto `Q.A`,
and maximality gives equality of dimensions. The projector and enlarged products now
give the forbidden data of `thm:sequence` with a low factor. Its proof concludes in §8
(`08-cut.tex`, lines 332–346) by `lemma:fixed-low-point` or `prop:product-cut`. -/
theorem no_exceptionalSequence_low {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Algebra.IsAlgebraic ℚ k] (G : AbVar k) (X : Set G.sch.left) (hc : IsClosed X)
    (hi : IsIrreducible X) (hn : NoProperTorsionCoset G X)
    (x : ℕ → G.Point k) (C : ℕ → TorsionCoset G) (d : ℕ) (h : ExceptionalSequence X x C d)
    (Q : HeightQuotient G) (M : ℝ) (hbound : ∀ i, Q.height (x i) ≤ M)
    (hmax : ∀ R : HeightQuotient G, Q.A.dim < R.A.dim →
      Tendsto (fun i => R.height (x i)) atTop atTop) : False := by
  sorry

/-- Phase 2. Abelian Zilber–Pink non-density.
openai/math, *The Abelian Zilber–Pink Conjecture* (24 September 2026), Theorem
`thm:nondensity` (`build/sections/01-introduction.tex`, lines 59–71). For an abelian
variety over `ℚ̄` and an irreducible subvariety `X` in no proper torsion coset,
`X ∩ A^{[dim X + 1]}` is not Zariski dense in `X`. The preprint is in the openai/math
package: `.lake/packages/OAI/preprints/The-Abelian-Zilber-Pink-Conjecture-September-24-2026/`.

Following §2, `prop:sequence-implies-nondensity`, density gives a Zariski-generic
sequence in torsion cosets of fixed codimension greater than `dim X`. The reduction
leaves two cases of the auxiliary sequence argument open. Either all positive-dimensional
quotient heights diverge, or on a subsequence one quotient has bounded height and
heights on all larger-dimensional quotients still diverge. -/
theorem abelianZP : Inputs.AbelianZP := by
  intro k _ _ _ _ G X hc hi hn hd
  obtain ⟨x, C, d, h⟩ := exists_exceptionalSequence G X hc hi hn hd
  rcases heightQuotient_dichotomy x with hhigh | ⟨Q, M, φ, hφ, hbound, hmax⟩
  · exact no_exceptionalSequence_allHigh G X hc hi hn x C d h hhigh
  · exact no_exceptionalSequence_low G X hc hi hn (x ∘ φ) (C ∘ φ) d (h.comp hφ) Q M hbound
      fun R hlt => (hmax R hlt).comp hφ.tendsto_atTop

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
