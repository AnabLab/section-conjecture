import SectionConjecture.Standard.FlatIdealInf
import SectionConjecture.Standard.MilnorPatching
import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Lines

/-!
# Milnor squares of families of line bundles

Let `X` be a reduced scheme of finite type over a field `κ`, covered by two closed subschemes
`i' : X' → X` and `i'' : X'' → X` that meet in a `κ`-rational point `p`, and let `T` be a scheme
over `κ`. This file shows that `X' × T → X × T ← X'' × T` satisfies the hypotheses of Milnor
patching (`Standard/MilnorPatching.lean`), with `T = p × T` as the fibre product:

* `MilnorPatching.isPullback_restrictObj`, `MilnorPatching.isClosedImmersion_restrictObj`:
  `X' × T → X × T` is the base change of `X' → X`, a closed immersion;
* `MilnorPatching.isPullback_sliceLeft`: `T` is the fibre product of `X' × T` and `X'' × T`
  over `X × T`, by `t ↦ (p, t)`;
* `MilnorPatching.ker_inf_ker_eq_bot`: as `X` is reduced, the ideal sheaves of `X'` and `X''`
  meet in zero;
* `MilnorPatching.ker_restrictObj_inf_ker_eq_bot`: so do those of `X' × T` and `X'' × T`, as
  `X × T` is flat over `X` (`comap_inf_of_flat`).
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore

namespace SectionConjecture.Standard.MilnorPatching

universe u

/-- **Reduced unions.** If a reduced scheme `X` is the union of the images of two closed
immersions, their ideal sheaves meet in zero: `X` is their scheme-theoretic union. -/
theorem ker_inf_ker_eq_bot {X X' X'' : Scheme.{u}} [IsReduced X] (i' : X' ⟶ X) (i'' : X'' ⟶ X)
    [IsClosedImmersion i'] [IsClosedImmersion i'']
    (hs : Set.range i'.base ∪ Set.range i''.base = Set.univ) : i'.ker ⊓ i''.ker = ⊥ := by
  rw [← Scheme.IdealSheafData.support_eq_top_iff, eq_top_iff]
  intro x _
  have hx : x ∈ Set.range i'.base ∪ Set.range i''.base := hs ▸ Set.mem_univ x
  rcases hx with hx | hx
  · apply Scheme.IdealSheafData.support_antitone inf_le_left
    rw [← SetLike.mem_coe, Scheme.Hom.support_ker, i'.isClosedEmbedding.isClosed_range.closure_eq]
    exact hx
  · apply Scheme.IdealSheafData.support_antitone inf_le_right
    rw [← SetLike.mem_coe, Scheme.Hom.support_ker,
      i''.isClosedEmbedding.isClosed_range.closure_eq]
    exact hx

variable {κ : Type} [Field κ] {X X' X'' : SchFT κ}

/-- `X' × T → X × T` is the base change of `i : X' → X` along the projection `X × T → X`. -/
theorem isPullback_restrictObj (i : X' ⟶ X) (T : Over (Sp κ)) :
    IsPullback (restrictObj i T) (pullback.fst X'.π T.hom) (pullback.fst X.π T.hom) i.hom := by
  refine IsPullback.of_right ?_ (restrictObj_fst i T) (IsPullback.of_hasPullback X.π T.hom).flip
  simpa using (IsPullback.of_hasPullback X'.π T.hom).flip

/-- The base change `X' × T → X × T` of a closed immersion `X' → X` is a closed immersion. -/
theorem isClosedImmersion_restrictObj (i : X' ⟶ X) [IsClosedImmersion i.hom] (T : Over (Sp κ)) :
    IsClosedImmersion (restrictObj i T) :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion) (isPullback_restrictObj i T).flip
    inferInstance

/-- If the `κ`-rational point `p` is the fibre product of `X'` and `X''` over `X`, then `T` is
the fibre product of `X' × T` and `X'' × T` over `X × T`, by `t ↦ (p, t)`. -/
theorem isPullback_sliceLeft {i' : X' ⟶ X} {i'' : X'' ⟶ X} {p' : star κ ⟶ X'}
    {p'' : star κ ⟶ X''} (sq : IsPullback p'.hom p''.hom i'.hom i''.hom) (T : Over (Sp κ)) :
    IsPullback (sliceLeft X' p' T) (sliceLeft X'' p'' T) (restrictObj i' T)
      (restrictObj i'' T) := by
  have hL : IsPullback T.hom (sliceLeft X'' p'' T) p''.hom (pullback.fst X''.π T.hom) := by
    refine IsPullback.of_bot ?_ (sliceLeft_fst p'' T).symm
      (IsPullback.of_hasPullback X''.π T.hom)
    simpa using IsPullback.id_vert T.hom
  have hO := hL.paste_horiz sq
  refine IsPullback.of_right ?_ ?_ (isPullback_restrictObj i' T).flip
  · rw [sliceLeft_fst, restrictObj_fst]
    exact hO
  · apply pullback.hom_ext <;> simp [sq.w]

/-- If the ideal sheaves of `X'` and `X''` meet in zero, so do those of `X' × T` and `X'' × T`:
`X × T` is flat over `X`. -/
theorem ker_restrictObj_inf_ker_eq_bot {i' : X' ⟶ X} {i'' : X'' ⟶ X} [IsClosedImmersion i'.hom]
    [IsClosedImmersion i''.hom] (h : i'.hom.ker ⊓ i''.hom.ker = ⊥) (T : Over (Sp κ)) :
    (restrictObj i' T).ker ⊓ (restrictObj i'' T).ker = ⊥ := by
  rw [ker_fst_of_isPullback (isPullback_restrictObj i' T),
    ker_fst_of_isPullback (isPullback_restrictObj i'' T), ← comap_inf_of_flat, h,
    Scheme.IdealSheafData.comap_bot]

end SectionConjecture.Standard.MilnorPatching
