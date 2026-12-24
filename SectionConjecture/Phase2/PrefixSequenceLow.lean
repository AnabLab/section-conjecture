import SectionConjecture.Phase2.PrefixSequence
import SectionConjecture.Phase2.LowScales

/-!
# The sequence theorem with a low factor for prefix data

The low-factor case of `prop:sequence-implies-nondensity` in §2 of *The Abelian Zilber–Pink
Conjecture* (24 September 2026). The prefix data and their fiber bounds are those of
`SectionConjecture.Phase2.PrefixSequence`. The first factor of the height decomposition is
bounded. It becomes the low factor of `def:sequence-data`, with scale one and eventual
avoidance of the proper torsion cosets of its image.
-/

open SAV
open Filter (Tendsto atTop)
open scoped Topology

namespace SectionConjecture.Phase2

open AV

section Low

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]

/-- **The sequence theorem with a low factor for prefix data**, §2 of *The Abelian
Zilber–Pink Conjecture* (24 September 2026, `02-sequences.tex`): `def:sequence-data` and
`thm:sequence` (lines 120–178) and the enlargement in the proof of
`prop:sequence-implies-nondensity` (lines 301–335), with the low-factor case of
`thm:sequence` proved in §5–§8: `lemma:fixed-low-point` (`05-minimal.tex`, lines 235–311),
`prop:product-cut` (`08-cut.tex`, lines 286–330) and the completion of the proof
(`08-cut.tex`, lines 332–346).

The low index `l` comes first. Its ambient variety and its distinguished subgroup are both
`W l`, the image of `D.e l`, which contains the points `D.e l (x i)`. Its scale is one, and
its points eventually avoid the proper torsion cosets of `W l`. At these points the fiber
bound for `l` bounds the local dimension of `Y l ∩ W l`. After extraction, an irreducible
component of `Y l ∩ W l` through the points serves as the low parent. Every other index `j`
has the ambient variety `G`, the distinguished subgroup `W j`, the parent `Y j`, the prefix
point `∑ t ∈ Finset.Iic j, D.e t (x i)` and the scale `⌈D.r i j⌉₊ ^ 2`.
Nondegeneracy and the decay of the slower coordinates, the low one included, follow from
the bounds of `D`. As in `no_forbidden_prefix_sequence_allHigh`, the limit of the rational
projectors has complex Lie rank at most `d` by continuity of minors. Inserting its image
into the distinguished factors gives a subspace of codimension greater than `∑ j, μ j`,
and the complementary projector of the enlarged normalized points tends to zero. This is
`eq:forbidden-sequence` for data with a low factor, which `thm:sequence` excludes. This
needs further decomposition. -/
theorem no_forbidden_prefix_sequence_low (G : AbVar k) (x : ℕ → G.Point k)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : G.Point k →+ V) (hh : IsHeightNorm h) (D : HeightDecomposition x h)
    (l : Fin D.s) (hl : D.low = some l)
    (W : Fin D.s → Subvariety G) (hW : ∀ j y, y ∈ (W j).points ↔ ∃ t, D.e j t = y)
    (ha : ∀ C : TorsionCoset G, C.B.dim < (W l).dim →
      ∀ᶠ i in atTop, D.e l (x i) ∉ C.points)
    (Y : Fin D.s → Set G.sch.left) (hYc : ∀ j, IsClosed (Y j)) (hYi : ∀ j, IsIrreducible (Y j))
    (hxY : ∀ i j, image (∑ t ∈ Finset.Iic j, D.e t (x i)) ∈ Y j) (μ : Fin D.s → ℕ)
    (hfib : ∀ᶠ i in atTop, ∀ j,
      LocalDimLE (Y j ∩ (shift (∑ t ∈ Finset.Iic j, D.e t (x i))).left ⁻¹' (W j).carrier)
        (image (∑ t ∈ Finset.Iic j, D.e t (x i))) (μ j))
    (d : ℕ) (hd : ((d + ∑ j, μ j : ℕ) : WithBot ℕ∞) < G.dim)
    {m : ℕ} (E : Fin m → (G.Point k →+ G.Point k)) (hE : ∀ a, Represented (E a))
    (z : Fin m → ℝ) (hz : z ∈ closure (projectorCoefficients E d))
    (hlm : Tendsto (fun n => D.normalized n (AddMonoidHom.id _) -
      ∑ a, z a • D.normalized n (E a)) atTop (𝓝 0)) : False := by
  sorry

end Low

end SectionConjecture.Phase2
