import SectionConjecture.PartI.MetroLocal

/-!
# Transport of local points in the tower

Draft §5, `splitglobal.tex` l.14–20, Theorem 5.1. The local point and its lifts in
`metrotower` are defined over the completion `E = K_w`. Transport them along the chosen
embedding into `k` and view them as rational points of the curves after base change to `k`.
-/

noncomputable section

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {K E k : Type} [Field K] [Field E] [Field k] [Algebra K E] [Algebra K k]
  {Y Y' : Over (Spec (.of K))}

/-- Transport an `E`-point along `φ` to a rational point of the base change to `k`.
The second base change is the one in `SmoothProjCurve.Point` over `k`. -/
def pointOverBaseChange (φ : E →ₐ[K] k) (y : SAV.spec K E ⟶ Y) :
    𝟙_ (Over (Spec (.of k))) ⟶ (baseChangeOver k k).obj ((baseChangeOver K k).obj Y) :=
  specPoint (toUnit (SAV.spec k k) ≫ specPoint (SAV.specMap φ ≫ y))

/-- Transport commutes with the maps of the tower (draft §5, `splitglobal.tex` l.14–20). -/
@[reassoc]
theorem pointOverBaseChange_comp (φ : E →ₐ[K] k) (y : SAV.spec K E ⟶ Y) (g : Y ⟶ Y') :
    pointOverBaseChange φ y ≫ (baseChangeOver k k).map ((baseChangeOver K k).map g) =
      pointOverBaseChange φ (y ≫ g) := by
  simp only [pointOverBaseChange, specPoint_comp, Category.assoc]

end SectionConjecture
