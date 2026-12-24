import SectionConjecture.AbelianVarieties.GoodReduction

/-!
# Points of a good model over the fixed field of a residue field endomorphism

Draft §2, `intnorms.tex` l.441: the points of the special fibre fixed by a power of Frobenius
"form a finite group". For a good model `𝒜` over `O`, a valuation subring `W` over `O`, and an
endomorphism `σ` of the residue field `κ` of `W` over `O` with finitely many fixed points, the
points of `𝒜` over `κ` fixed by `σ` are finite.

Searched Mathlib, TauCeti and openai/math: openai/math's finiteness of field-valued points is for
quasi-finite morphisms (`finite_fieldPoints_of_isFinite`), not for points over a finite field of a
scheme of finite type.
-/

namespace SectionConjecture.Standard

variable {k : Type} [Field k] {A : SAV.AbVar k} {O : ValuationSubring k} (𝒜 : A.GoodModel O)
  {Ω : Type} [Field Ω] [Algebra k Ω] {W : ValuationSubring Ω}

/-- **Standard result.** (Points over a finite field.) Let `σ` be an endomorphism of the residue
field `κ` of `W` that fixes the image of `O`, with finitely many fixed points. Then finitely many
`κ`-points of the good model `𝒜` are fixed by `σ`.

A morphism `Spec κ → 𝒜` is a point `P ∈ 𝒜` with an embedding `ι : κ(P) → κ` (The Stacks Project,
Lemma 26.13.1, Tag 01J6), and it is fixed by `σ` exactly when `ι(κ(P))` lies in the finite fixed
field `F` of `σ`. Such `P` lie over the closed point of `Spec O`, and the special fibre is of
finite type over the residue field of `O` because `𝒜` is proper. A scheme of finite type over a
field has finitely many points with values in the finite field `F`: on each of finitely many
affine opens `Spec κ(O)[x₁, …, xₙ]/I` they are points of `Fⁿ`. -/
theorem finite_fixed_pointMap (hW : W.comap (algebraMap k Ω) = O)
    (σ : IsLocalRing.ResidueField W →+* IsLocalRing.ResidueField W)
    (hσ : σ.comp (residueMap hW) = residueMap hW) (hfin : Finite {y // σ y = y}) :
    Finite {x : 𝒜.PointOf (residueMap hW) // 𝒜.pointMap σ hσ x = x} := by
  sorry

end SectionConjecture.Standard
