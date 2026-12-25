import SectionConjecture.Inputs.AbelianZP
import SectionConjecture.AbelianVarieties.Subvariety.Relative
import SectionConjecture.Phase2.PrefixSequence
import SectionConjecture.Phase2.PrefixSequenceLow
import SectionConjecture.Phase2.GenericSequence
import SectionConjecture.Phase2.HeightDecomposition
import SectionConjecture.Phase2.RationalProjections
import SectionConjecture.Phase2.HeightSplitting
import SectionConjecture.Phase2.LowScales
import SectionConjecture.Phase2.LowAvoid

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

open scoped Topology

section AllHigh

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]

/-- **Height decomposition**, §2, `lemma:height-decomposition`, of *The Abelian
Zilber–Pink Conjecture* (24 September 2026). Use a symmetric ample height on the
original variety. Compose the isogeny to the product with an isogeny back,
clearing one common denominator. The identity on each factor is then scaled
by the same positive integer. No restriction is imposed on the sequence,
and a bounded factor is allowed. This needs further decomposition. -/
theorem exists_heightDecomposition (G : AbVar k) (hG : 0 < G.dim) (x : ℕ → G.Point k) :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V)
      (h : G.Point k →+ V) (_ : IsHeightNorm h) (u : ℕ → ℕ), StrictMono u ∧
        Nonempty (HeightDecomposition (x ∘ u) h) :=
  heightDecomposition_exists G hG x

/-- **Rational projections**, §2, `lemma:real-calculus` and the proof of
`prop:sequence-implies-nondensity` in the abelian Zilber–Pink preprint.
Fix a polarization and a basis of rational endomorphisms chosen integral.
Use the faithful action on the underlying real Lie algebra with its
polarization metric. The orthogonal projector onto a subvariety is rational
by the formula using the adjoint of the inclusion and the inverse of the
restricted polarization. This needs further decomposition. -/
theorem exists_rational_projections (G : AbVar k) :
    ∃ (m : ℕ) (E : Fin m → (G.Point k →+ G.Point k)), (∀ a, Represented (E a)) ∧
      ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℝ W)
        (_ : FiniteDimensional ℝ W) (L : (Fin m → ℝ) →ₗ[ℝ] (W →L[ℝ] W)),
        Function.Injective L ∧ ∀ B : Subvariety G, ∃ z, ProjectsOnto E z B ∧
          IsStarProjection (L z) := by
  obtain ⟨m, E, hE, hind, hspan⟩ := exists_endomorphism_basis G
  obtain ⟨W, w, w', w'', L, hL, hmul, hone, hadj⟩ :=
    exists_polarized_realization G E hE hind hspan
  exact ⟨m, E, hE, W, w, w', w'', L, hL,
    exists_projectsOnto_starProjection E hE hspan L hL hmul hone hadj⟩

/-- **Exclusion of a fixed limit projector**, §2, `eq:initial-limit-projector`
through `eq:forbidden-sequence`, and §4, `thm:all-high`, in the abelian
Zilber–Pink preprint. The images of the scaled idempotents give the high
factors up to isogeny. Compare the norm with canonical heights by applying
the two bounds to large multiples and then passing to real linear combinations.
The limit of the rational projectors is idempotent and has complex Lie rank
at most `d` by continuity of minors. For the enlarged products of prefixes use
genericity for the fiber bounds and the indicated prefix estimates after
normalization. The orthogonal projection away from the limit image kills
the same image even if the isogeny changed the metric. Apply the all-high
sequence theorem. Its high-factor nondegeneracy already excludes a proper
torsion coset containing the sequence. Indeed, take a nonzero endomorphism
killing the underlying subgroup and apply the prefix lower bound at the
last summand on which it is nonzero. Its value on the sequence is torsion,
so the resulting height is zero. This needs further decomposition. -/
theorem no_fixed_projector_allHigh (G : AbVar k) (X : Set G.sch.left) (hc : IsClosed X)
    (hi : IsIrreducible X) (x : ℕ → G.Point k) (hx : ∀ i, image (x i) ∈ X)
    (hgen : ZariskiGeneric X x) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : G.Point k →+ V) (hh : IsHeightNorm h) (S : HighScales x h)
    (hprefix : ∀ (l : Fin S.s) (g : Fin S.s → G.Point k →+ G.Point k),
      (∀ j, j ≤ l → Represented (g j)) → (g l).comp (S.e l) ≠ 0 →
        ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in Filter.atTop,
          c ≤ ‖∑ j ∈ Finset.Iic l, (S.R i l : ℝ)⁻¹ • h (g j (S.e j (x i)))‖)
    (hslow : ∀ g : Fin S.s → Fin S.s → G.Point k →+ G.Point k,
      (∀ l j, j < l → Represented (g l j)) →
        Tendsto (fun i => ∑ l, ∑ j ∈ Finset.Iio l, (S.R i l : ℝ)⁻¹ • h (g l j (S.e j (x i))))
          atTop (𝓝 0))
    (d : ℕ) (hd : (d : WithBot ℕ∞) + topologicalKrullDim X < G.dim)
    {m : ℕ} (E : Fin m → (G.Point k →+ G.Point k)) (hE : ∀ a, Represented (E a))
    (z : Fin m → ℝ) (hz : z ∈ closure (projectorCoefficients E d))
    (hl : Tendsto (fun n => S.normalized n (AddMonoidHom.id _) -
      ∑ a, z a • S.normalized n (E a)) atTop (𝓝 0)) : False := by
  obtain ⟨W, hW⟩ := exists_image_subvarieties S.e S.represented
  obtain ⟨Y, μ, hYc, hYi, hxY, hμ, hfib⟩ := exists_prefix_fiber_bounds_of_generic X hc hi x hx
    hgen S.e S.represented S.pos S.sum S.square S.disjoint W hW
  refine no_forbidden_prefix_sequence_allHigh G x h hh S hprefix hslow W hW Y hYc hYi hxY μ
    hfib d ?_ E hE z hz hl
  calc ((d + ∑ l, μ l : ℕ) : WithBot ℕ∞) = d + ((∑ l, μ l : ℕ) : WithBot ℕ∞) := by
        push_cast; rfl
    _ ≤ d + topologicalKrullDim X := by gcongr
    _ < G.dim := hd

end AllHigh

/-- The strict codimension bound of §2, `prop:sequence-implies-nondensity`,
forces positive ambient dimension. -/
theorem ExceptionalSequence.dim_pos {k : Type} [Field k] {G : AbVar k}
    {X : Set G.sch.left} {x : ℕ → G.Point k} {C : ℕ → TorsionCoset G} {d : ℕ}
    (h : ExceptionalSequence X x C d) (hi : IsIrreducible X) : 0 < G.dim := by
  have hX : 0 ≤ topologicalKrullDim X := by
    have : IrreducibleSpace X := isIrreducible_iff_irreducibleSpace.mp hi
    exact Order.krullDim_nonneg_iff.mpr
      ⟨⟨Set.univ, IrreducibleSpace.isIrreducible_univ X, isClosed_univ⟩⟩
  exact lt_of_le_of_lt (add_nonneg (Nat.cast_nonneg d) hX) h.codim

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
  obtain ⟨V, v, v', H, hH, hex⟩ := exists_heightDecomposition G (h.dim_pos hi) x
  obtain ⟨a, ha, ⟨S⟩⟩ := exists_highScales_of_decomposition x H hH hhigh hex
  obtain ⟨m, E, hE, W, w, w', w'', L, hL, hproj⟩ := exists_rational_projections G
  obtain ⟨A, hA⟩ := exists_bounded_projector_coefficients E L hL hproj
  have h' := h.comp ha
  obtain ⟨z, hz, u, hu, hl⟩ := S.exists_limit_projector (d := d) E hE A
    (fun B _ => hA B) (C ∘ a) h'.mem_coset (fun i => (h'.dim_eq i).le)
  let T := S.comp u hu
  have h'' := h'.comp hu
  exact no_fixed_projector_allHigh G X hc hi _ h''.mem h''.generic H hH T
    T.lower_prefix T.tendsto_sum_sum_slower d h.codim E hE z hz hl

/-- **Exclusion of a fixed limit projector with one bounded factor**, §2,
`eq:initial-limit-projector` through `eq:forbidden-sequence`, and the end
of §8 (`08-cut.tex`, lines 332–346) in *The Abelian Zilber–Pink Conjecture*
(24 September 2026). Use the given image as the first factor. It already has
scale one and eventually avoids every fixed proper torsion coset. The other
factors have divergent scales. Use genericity for the fiber bounds of the
prefix projections, and separation of the scales to discard the slower
coordinates after normalization. As in the all-high case, the limit has
Lie rank at most `d` by continuity of minors. Apply the sequence theorem
with a low factor, using `lemma:fixed-low-point` or `prop:product-cut`.
This needs further decomposition. -/
theorem no_fixed_projector_low {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Algebra.IsAlgebraic ℚ k] (G : AbVar k) (X : Set G.sch.left)
    (hc : IsClosed X) (hi : IsIrreducible X) (x : ℕ → G.Point k)
    (hx : ∀ i, image (x i) ∈ X) (hgen : ZariskiGeneric X x)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : G.Point k →+ V) (hh : IsHeightNorm h) (D : HeightDecomposition x h)
    (l : Fin D.s) (hl : D.low = some l) (B : Subvariety G)
    (hB : ∀ y : G.Point k, y ∈ B.points ↔ ∃ t, D.e l t = y)
    (hb : ∃ c : ℝ, ∀ i, ‖h (D.e l (x i))‖ ≤ c)
    (ha : ∀ C : TorsionCoset G, C.B.dim < B.dim →
      ∀ᶠ i in Filter.atTop, D.e l (x i) ∉ C.points)
    (d : ℕ) (hd : (d : WithBot ℕ∞) + topologicalKrullDim X < G.dim)
    {m : ℕ} (E : Fin m → (G.Point k →+ G.Point k)) (hE : ∀ a, Represented (E a))
    (z : Fin m → ℝ) (hz : z ∈ closure (projectorCoefficients E d))
    (hlm : Tendsto (fun n => D.normalized n (AddMonoidHom.id _) -
      ∑ a, z a • D.normalized n (E a)) atTop (𝓝 0)) : False := by
  obtain ⟨W, hW⟩ := exists_image_subvarieties D.e D.represented
  obtain ⟨Y, μ, hYc, hYi, hxY, hμ, hfib⟩ := exists_prefix_fiber_bounds_of_generic X hc hi x hx
    hgen D.e D.represented D.pos D.sum D.square D.disjoint W hW
  have hBW : B.carrier = (W l).carrier := by
    apply Set.Subset.antisymm <;> apply closed_subset_of_points (Subvariety.closed _)
      (Subvariety.closed _) <;> intro y hy
    · exact (hW l y).mpr ((hB y).mp hy)
    · exact (hB y).mpr ((hW l y).mp hy)
  have hdim : B.dim = (W l).dim := by
    unfold Subvariety.dim
    rw [hBW]
  refine no_forbidden_prefix_sequence_low G x h hh D l hl W hW (fun C hC => ha C (hdim ▸ hC))
    Y hYc hYi hxY μ hfib d ?_ E hE z hz hlm
  calc ((d + ∑ j, μ j : ℕ) : WithBot ℕ∞) = d + ((∑ j, μ j : ℕ) : WithBot ℕ∞) := by
        push_cast; rfl
    _ ≤ d + topologicalKrullDim X := by gcongr
    _ < G.dim := hd

/-- **The low-factor case of §2**, `prop:sequence-implies-nondensity`, in
*The Abelian Zilber–Pink Conjecture* (24 September 2026). Apply the general
height decomposition directly. If all scales diverge we already have the
all-high contradiction. Otherwise the first projected sequence is bounded
and avoids proper torsion cosets by pullback. This is exactly the low
coordinate needed in `def:sequence-data`, so no identification of the
low factor with the chosen maximal bounded quotient is necessary. -/
theorem no_exceptionalSequence_low {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Algebra.IsAlgebraic ℚ k] (G : AbVar k) (X : Set G.sch.left) (hc : IsClosed X)
    (hi : IsIrreducible X) (hn : NoProperTorsionCoset G X)
    (x : ℕ → G.Point k) (C : ℕ → TorsionCoset G) (d : ℕ) (h : ExceptionalSequence X x C d)
    (Q : HeightQuotient G) (M : ℝ) (hbound : ∀ i, Q.height (x i) ≤ M)
    (hmax : ∀ R : HeightQuotient G, Q.A.dim < R.A.dim →
      Tendsto (fun i => R.height (x i)) atTop atTop) : False := by
  obtain ⟨V, v, v', H, hH, a, ha, ⟨D⟩⟩ := exists_heightDecomposition G (h.dim_pos hi) x
  obtain ⟨m, E, hE, W, w, w', w'', L, hL, hproj⟩ := exists_rational_projections G
  obtain ⟨A, hA⟩ := exists_bounded_projector_coefficients E L hL hproj
  have h' := h.comp ha
  obtain ⟨z, hz, u, hu, hl⟩ := D.exists_limit_projector (d := d) E hE A
    (fun B _ => hA B) (C ∘ a) h'.mem_coset (fun i => (h'.dim_eq i).le)
  let T := D.comp u hu
  have h'' := h'.comp hu
  cases hlow : T.low with
  | none =>
    let S := T.toHighScalesOfNone hlow
    exact no_fixed_projector_allHigh G X hc hi _ h''.mem h''.generic H hH S
      S.lower_prefix S.tendsto_sum_sum_slower d h.codim E hE z hz hl
  | some l =>
    obtain ⟨B, hB, hb, havoid⟩ := T.exists_low_image l hlow
      (h''.generic.eventually_avoid_image hn _ (T.represented l))
    exact no_fixed_projector_low G X hc hi _ h''.mem h''.generic H hH T l hlow B hB hb
      havoid d h.codim E hE z hz hl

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
