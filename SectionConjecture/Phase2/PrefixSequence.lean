import SectionConjecture.Phase2.GenericSequence
import SectionConjecture.Phase2.ScaledProjectors
import SectionConjecture.AbelianVarieties.Subvariety.Image

/-!
# Prefix data for the auxiliary sequence theorem

In the proof of `prop:sequence-implies-nondensity` in §2 of *The Abelian Zilber–Pink
Conjecture* (24 September 2026), the sequence theorem is applied to enlarged products
which retain copies of all slower coordinates. On one abelian variety with projections
`e l` up to a common factor, the `l`-th enlarged point is, up to isogeny, the prefix sum
`∑ j ∈ Finset.Iic l, e j (x i)`. Its parent is the image of `X` under the prefix sum.
Genericity gives the local fiber bounds `eq:sequence-fibers` after discarding finitely
many terms. Only the decomposition enters the fiber bounds, so they apply with or without
a bounded factor.
-/

open SAV
open Filter (Tendsto atTop)
open scoped Topology

namespace SectionConjecture.Phase2

open AV

/-- Every irreducible closed subset of `Z` through `z` has dimension at most `n`. This bounds
the local dimension of `Z` at `z` in the convention of §2 of the abelian Zilber–Pink preprint
(`02-sequences.tex`, lines 92–94): the maximum of the dimensions of the irreducible
components through the point. -/
def LocalDimLE {T : Type*} [TopologicalSpace T] (Z : Set T) (z : T) (n : ℕ) : Prop :=
  ∀ C ⊆ Z, IsClosed C → IsIrreducible C → z ∈ C → topologicalKrullDim C ≤ n

section Fibers

variable {k : Type} [Field k] [IsAlgClosed k] {G : AbVar k}

/-- The images of a family of algebraic endomorphisms, as abelian subvarieties. For the
projections of a height decomposition these are the distinguished subgroups `W_ℓ` of
`def:sequence-data` in §2 of the abelian Zilber–Pink preprint. -/
theorem exists_image_subvarieties {ι : Type*} (e : ι → G.Point k →+ G.Point k)
    (he : ∀ l, Represented (e l)) :
    ∃ W : ι → Subvariety G, ∀ l y, y ∈ (W l).points ↔ ∃ t, e l t = y := by
  have hW (l : ι) : ∃ B : Subvariety G, ∀ y, y ∈ B.points ↔ ∃ t, e l t = y := by
    obtain ⟨f, hf⟩ := he l
    obtain ⟨B, hB⟩ := image_subgroup f hf
    exact ⟨B, fun y => by rw [Subvariety.mem_points, hB, image_membership hf]⟩
  choose W hW using hW
  exact ⟨W, hW⟩

/-- **Fiber bounds for the prefix projections**, §2, proof of
`prop:sequence-implies-nondensity` (`02-sequences.tex`, lines 284–298), in *The Abelian
Zilber–Pink Conjecture* (24 September 2026). Let `Y l` be the image of `X` under the prefix
sum `∑ j ∈ Finset.Iic l, e j`, closed by properness. The prefix sum before `l` kills the image
of `e l` and maps `Y l` onto `m` times the preceding parent. Take `μ l` to be the difference
of the dimensions of these two parents. By the fiber dimension theorem (Hartshorne,
*Algebraic Geometry*, II, Exercise 3.22), the local dimension of the fiber is `μ l` on a
nonempty open subset of `Y l`. Its complement pulls back to a proper closed subset of `X`.
The integers telescope to `dim X`, since the full sum is the isogeny `m`. This needs further
decomposition. -/
theorem exists_prefix_fiber_bounds (X : Set G.sch.left) (hc : IsClosed X)
    (hi : IsIrreducible X) {s : ℕ} (e : Fin s → G.Point k →+ G.Point k)
    (he : ∀ l, Represented (e l)) {m : ℕ} (hm : 0 < m)
    (hsum : ∑ l, e l = m • AddMonoidHom.id _) (hsquare : ∀ l, (e l).comp (e l) = m • e l)
    (hdisj : ∀ j l, j ≠ l → (e j).comp (e l) = 0)
    (W : Fin s → Subvariety G) (hW : ∀ l y, y ∈ (W l).points ↔ ∃ t, e l t = y) :
    ∃ (Y : Fin s → Set G.sch.left) (μ : Fin s → ℕ), (∀ l, IsClosed (Y l)) ∧
      (∀ l, IsIrreducible (Y l)) ∧
      (∀ y : G.Point k, image y ∈ X → ∀ l, image (∑ j ∈ Finset.Iic l, e j y) ∈ Y l) ∧
      ((∑ l, μ l : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim X ∧
      ∃ T : Set G.sch.left, IsClosed T ∧ ¬ X ⊆ T ∧
        ∀ y : G.Point k, image y ∈ X → image y ∉ T → ∀ l,
          LocalDimLE (Y l ∩ (shift (∑ j ∈ Finset.Iic l, e j y)).left ⁻¹' (W l).carrier)
            (image (∑ j ∈ Finset.Iic l, e j y)) (μ l) := by
  sorry

/-- **Fiber bounds along a generic sequence**, §2, proof of
`prop:sequence-implies-nondensity` (`02-sequences.tex`, lines 284–299). A generic sequence
eventually avoids the proper closed subset of `exists_prefix_fiber_bounds`. Thus
`eq:sequence-fibers` holds for the prefix points after discarding finitely many terms. -/
theorem exists_prefix_fiber_bounds_of_generic (X : Set G.sch.left)
    (hc : IsClosed X) (hi : IsIrreducible X) (x : ℕ → G.Point k) (hx : ∀ i, image (x i) ∈ X)
    (hgen : ZariskiGeneric X x) {s : ℕ} (e : Fin s → G.Point k →+ G.Point k)
    (he : ∀ l, Represented (e l)) {m : ℕ} (hm : 0 < m)
    (hsum : ∑ l, e l = m • AddMonoidHom.id _) (hsquare : ∀ l, (e l).comp (e l) = m • e l)
    (hdisj : ∀ j l, j ≠ l → (e j).comp (e l) = 0)
    (W : Fin s → Subvariety G) (hW : ∀ l y, y ∈ (W l).points ↔ ∃ t, e l t = y) :
    ∃ (Y : Fin s → Set G.sch.left) (μ : Fin s → ℕ), (∀ l, IsClosed (Y l)) ∧
      (∀ l, IsIrreducible (Y l)) ∧ (∀ i l, image (∑ j ∈ Finset.Iic l, e j (x i)) ∈ Y l) ∧
      ((∑ l, μ l : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim X ∧
      ∀ᶠ i in atTop, ∀ l,
        LocalDimLE (Y l ∩ (shift (∑ j ∈ Finset.Iic l, e j (x i))).left ⁻¹' (W l).carrier)
          (image (∑ j ∈ Finset.Iic l, e j (x i))) (μ l) := by
  obtain ⟨Y, μ, hYc, hYi, hXY, hμ, T, hT, hXT, hfib⟩ :=
    exists_prefix_fiber_bounds X hc hi e he hm hsum hsquare hdisj W hW
  refine ⟨Y, μ, hYc, hYi, fun i => hXY (x i) (hx i), hμ, ?_⟩
  filter_upwards [hgen T hT hXT] with i hiT
  exact hfib (x i) (hx i) hiT

end Fibers

section AllHigh

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]

/-- **The all-high sequence theorem for prefix data**, §2 of *The Abelian Zilber–Pink
Conjecture* (24 September 2026, `02-sequences.tex`): `def:sequence-data` (lines 120–155),
`thm:sequence` (lines 162–178) and the enlargement in the proof of
`prop:sequence-implies-nondensity` (lines 300–335), with §4, `thm:all-high`
(`04-high.tex`, lines 193–433). Take every ambient `A_ℓ` to be `G`, the distinguished
subgroup `W l`, the parent `Y l`, the prefix point `∑ j ∈ Finset.Iic l, S.e j (x i)` and the
scale `S.R i l ^ 2`. The hypotheses give `eq:sequence-fibers` and, for endomorphisms,
`eq:sequence-nondegenerate`; other targets reduce to these by composing with a homomorphism
back, by Poincaré reducibility. The limit of the rational projectors is an idempotent real
endomorphism of complex Lie rank at most `d`, by continuity of minors. Inserting its image
into the distinguished factors gives a subspace of codimension greater than `∑ l, μ l`.
The complementary projector of the enlarged normalized points tends to zero, since the
copied slower coordinates vanish in the limit. This is `eq:forbidden-sequence`, which
`thm:all-high` excludes. This needs further decomposition. -/
theorem no_forbidden_prefix_sequence_allHigh (G : AbVar k) (x : ℕ → G.Point k)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : G.Point k →+ V) (hh : IsHeightNorm h) (S : HighScales x h)
    (hprefix : ∀ (l : Fin S.s) (g : Fin S.s → G.Point k →+ G.Point k),
      (∀ j, j ≤ l → Represented (g j)) → (g l).comp (S.e l) ≠ 0 →
        ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop,
          c ≤ ‖∑ j ∈ Finset.Iic l, (S.R i l : ℝ)⁻¹ • h (g j (S.e j (x i)))‖)
    (hslow : ∀ g : Fin S.s → Fin S.s → G.Point k →+ G.Point k,
      (∀ l j, j < l → Represented (g l j)) →
        Tendsto (fun i => ∑ l, ∑ j ∈ Finset.Iio l, (S.R i l : ℝ)⁻¹ • h (g l j (S.e j (x i))))
          atTop (𝓝 0))
    (W : Fin S.s → Subvariety G) (hW : ∀ l y, y ∈ (W l).points ↔ ∃ t, S.e l t = y)
    (Y : Fin S.s → Set G.sch.left) (hYc : ∀ l, IsClosed (Y l)) (hYi : ∀ l, IsIrreducible (Y l))
    (hxY : ∀ i l, image (∑ j ∈ Finset.Iic l, S.e j (x i)) ∈ Y l) (μ : Fin S.s → ℕ)
    (hfib : ∀ᶠ i in atTop, ∀ l,
      LocalDimLE (Y l ∩ (shift (∑ j ∈ Finset.Iic l, S.e j (x i))).left ⁻¹' (W l).carrier)
        (image (∑ j ∈ Finset.Iic l, S.e j (x i))) (μ l))
    (d : ℕ) (hd : ((d + ∑ l, μ l : ℕ) : WithBot ℕ∞) < G.dim)
    {m : ℕ} (E : Fin m → (G.Point k →+ G.Point k)) (hE : ∀ a, Represented (E a))
    (z : Fin m → ℝ) (hz : z ∈ closure (projectorCoefficients E d))
    (hl : Tendsto (fun n => S.normalized n (AddMonoidHom.id _) -
      ∑ a, z a • S.normalized n (E a)) atTop (𝓝 0)) : False := by
  sorry

end AllHigh

end SectionConjecture.Phase2
