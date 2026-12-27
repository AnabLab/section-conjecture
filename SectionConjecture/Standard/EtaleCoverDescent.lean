import SectionConjecture.Standard.EtaleCurveCover
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs

/-!
# Descent of finite étale covers of a proper curve along algebraically closed fields
-/

namespace SectionConjecture.Standard

open scoped TensorProduct

/-- **Standard result.** Invariance of finite étale covers of a proper curve under extension of
algebraically closed fields: A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1),
LNM 224 (1971), Exp. X, Cor. 1.8 (if `Y` is proper and connected over an algebraically closed
field `K` and `C ⊇ K` is algebraically closed, then `π₁(Y_C) → π₁(Y)` is an isomorphism).

Let `Y` be the smooth proper connected curve over `K` with function field `M`, and let `M'` be
the function field of `Y_C`: it is a curve function field over `C`, generated over `C` by `M`.
Then each finite étale cover `N'` of `Y_C` is the base change of a finite étale cover `N` of `Y`.
*The p-adic section conjecture* (6 October 2026) quotes this in §4, proof of `prop:first-stage`
(`build/sections/04-tame-roots.tex`, line 306).

Searched Mathlib, openai/math, TauCeti, pi1, belyi, iut and this project. The theorem
`exists_descent_punctured_line` (`Standard/PuncturedLineBaseChange.lean`) descends covers of a
punctured line, but gives only an abstract isomorphism of Galois groups and does not identify the
base change. `Belyi.Converse.exists_finiteEtale_model_of_rigidity` needs a base field that is
algebraic over `ℚ`. This needs further decomposition. -/
theorem exists_descent_etaleCurveCover (K C M M' N' : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field C] [IsAlgClosed C] [Algebra K C] [Field M] [Algebra K M] [Field M']
    [Algebra C M'] [Algebra K M'] [Algebra M M'] [IsScalarTower K C M'] [IsScalarTower K M M']
    (hM : IsCurveFunctionField K M) (hM' : IsCurveFunctionField C M')
    (hgen : IntermediateField.adjoin C (Set.range (algebraMap M M')) = ⊤)
    [CommRing N'] [Algebra M' N'] (hN' : IsEtaleCurveCover C M' N') :
    ∃ (N : Type) (_ : CommRing N) (_ : Algebra M N), IsEtaleCurveCover K M N ∧
      Nonempty (M' ⊗[M] N ≃ₐ[M'] N') := by
  sorry

end SectionConjecture.Standard
