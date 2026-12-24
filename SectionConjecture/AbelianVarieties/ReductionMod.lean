import SectionConjecture.AbelianVarieties.GoodReduction

/-!
# Reduction of points modulo an ideal (#715)

Draft §2, Lemma 2.5 (`lem:bounded`, `intnorms.tex` l.356–451) compares points of the good model
`𝒜` modulo powers of `p`: (eq:unrclose) says `U_r(ϖ) ≡ U_r(0) (mod p)` over `O_L`, and the
limits of the lemma are `p`-adic limits of points of `𝒜`.

For a good model `𝒜` of `A` over `O` and a valuation ring `W` of a field `Ω` over `O`, every
point of `A(Ω)` extends uniquely to `𝒜(W)` (`GoodModel.integralPointEquiv`, the valuative
criterion). `GoodModel.reductionMod hW I` reduces that extension modulo an ideal `I` of `W`.
`GoodModel.reduction` is the case of the maximal ideal. Congruence modulo `p^m` over `O_L` is
equality of `reductionMod hW (p^m)` for `W = O_{ℂ_p}`, because `O_L/p^m → O_{ℂ_p}/p^m` is
injective. A sequence of points converges `p`-adically when its reductions modulo every `p^m`
are eventually constant.
-/

noncomputable section

namespace SectionConjecture

variable {k : Type} [Field k] {A : SAV.AbVar k} {O : ValuationSubring k} (𝒜 : A.GoodModel O)
  {Ω : Type} [Field Ω] [Algebra k Ω] {W : ValuationSubring Ω}

/-- **Reduction of points modulo an ideal** `I` of `W`: `A(Ω) ≅ 𝒜(W) → 𝒜(W/I)`. -/
def _root_.SAV.AbVar.GoodModel.reductionMod (hW : W.comap (algebraMap k Ω) = O) (I : Ideal W) :
    A.Point Ω →+ 𝒜.PointOf ((Ideal.Quotient.mk I).comp (integralMap hW)) :=
  (𝒜.pointMap (Ideal.Quotient.mk I) rfl).comp
    ((𝒜.integralPointEquiv hW).symm.toAddMonoidHom.comp 𝒜.genericPoint)

end SectionConjecture
