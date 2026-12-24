import SectionConjecture.AbelianVarieties.GoodReduction
import SectionConjecture.Foundations.AbVarBridge
import TauCeti.AlgebraicGeometry.AbelianVariety.Trivial

/-!
# The good model of the trivial abelian variety

Over any valuation subring `O ⊆ k`, the trivial abelian variety `Spec k` extends to the abelian
scheme `Spec O` over `Spec O`, and the special fibre of this model has `p`-rank zero.
-/

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open CartesianMonoidalCategory TauCeti
open scoped CategoryTheory.Obj
open TauCeti.AlgebraicGeometry.AbelianVariety (trivial isTerminalTrivialToOver)

variable {k : Type} [Field k]

private lemma geometricallyConnected_id (X : Scheme) : GeometricallyConnected (𝟙 X) := by
  refine ⟨fun K _ y Z fst snd h ↦ ?_⟩
  have : IsIso snd := h.flip.isIso_fst_of_isIso
  exact (Scheme.Hom.homeomorph snd).symm.surjective.connectedSpace
    (Scheme.Hom.homeomorph snd).symm.continuous

/-- The good model `Spec O` of the trivial abelian variety over `O`. -/
noncomputable def trivialGoodModel (O : ValuationSubring k) :
    (ofTC (trivial k)).GoodModel O where
  sch := 𝟙_ (Over (Spec (.of O)))
  proper := by rw [Over.tensorUnit_hom]; exact inferInstanceAs (IsProper (𝟙 _))
  smooth := by rw [Over.tensorUnit_hom]; exact inferInstanceAs (Smooth (𝟙 _))
  geometricallyConnected := by rw [Over.tensorUnit_hom]; exact geometricallyConnected_id _
  generic := IsTerminal.uniqueUpToIso
    (IsTerminal.isTerminalObj (genericFibre O) _ isTerminalTensorUnit)
    (isTerminalTrivialToOver k)
  isMonHom_generic :=
    { one_hom := (isTerminalTrivialToOver k).hom_ext _ _
      mul_hom := (isTerminalTrivialToOver k).hom_ext _ _ }

theorem trivialGoodModel_pRank (O : ValuationSubring k) (p : ℕ) [Fact p.Prime] :
    (trivialGoodModel O).pRank p = 0 := by
  have : Subsingleton ((trivialGoodModel O).PointOf (specialGeometric O)) :=
    ⟨fun a b ↦ congrArg Additive.ofMul
      (isTerminalTensorUnit.hom_ext (Additive.toMul a) (Additive.toMul b))⟩
  have : Subsingleton (TateModule p ((trivialGoodModel O).PointOf (specialGeometric O))) :=
    ⟨fun a b ↦ TateModule.ext fun n ↦ Subtype.ext (Subsingleton.elim _ _)⟩
  exact Module.finrank_zero_of_subsingleton

end SectionConjecture
