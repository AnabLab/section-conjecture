import SectionConjecture.Curves.Hurwitz
import SectionConjecture.Curves.ModelPlaces
import SectionConjecture.Standard.EtaleUnramified.Stalks

/-!
# A finite étale morphism of curves is unramified (glue for #2208)

`Standard.ramIndex_eq_one_of_etale`: the extension of function fields given by a finite étale
morphism of smooth projective curves has ramification index `1` at every place. With the
Riemann–Hurwitz formula `WeilCurves.FunctionField.riemannHurwitz_charZero` it gives
`SmoothProjCurve.genus_sub_one_eq_of_etale` (`PartI/SplitResidueSteps.lean`), hence the formulas
`hRHY` and `hRHD` of D4 (`exists_residueCurves_pullback`) for the étale maps `Y_n → X` and
`D_{χ,n} → D_χ` (`SplitPieces.exists_residueValuations_of_isPullback`).

Searched Mathlib, TauCeti, openai/math and this repository. Mathlib has
`Ideal.ramificationIdx_eq_one_of_isUnramifiedAt` for unramified primes, and
`SmoothProjCurve.exists_model_places` (`Curves/ModelPlaces.lean`) identifies the places of the
function field with the codimension-one points of the curve. Nothing passes from an étale
morphism of curves to the ramification indices `WeilCurves.FunctionField.ramIndex` of places.
-/

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory

/-- **Standard result.** (Glue for #2208: Riemann–Hurwitz for the étale maps `Y_n → X` and
`D_{χ,n} → D_χ`, `splitlocal.tex` l.115–146.) Let `g : Y → Y'` be a finite étale morphism of
smooth projective curves over a perfect field `L`, and let `N` and `N'` be their function fields
over `L` (through the flat monomorphisms `η` and `η'`), with `N'/N` the extension given by `g`:
`η ≫ g = Spec(N' → N) ≫ η'`. Then every place `Q` of `N/L` has ramification index
`e(Q | Q ∩ N') = 1`.

Proof in the literature. Since `Y` is proper, the place `Q` is centred at a closed point `y` of
`Y`, and its valuation ring is the local ring of `Y` at `y` (`SmoothProjCurve.exists_model_places`);
likewise `Q ∩ N'` is the local ring of `Y'` at `g(y)`. Since `g` is étale at `y`,
`𝔪_{g(y)} 𝒪_{Y,y} = 𝔪_y` over any base field (R. Hartshorne, *Algebraic Geometry*, Exercise
III.10.3: étale means flat and unramified), so a uniformiser at `g(y)` is one at `y`, that is,
`e = 1` (Hartshorne, §IV.2, the definition of `e_P`, there over an algebraically closed field).

Proof: from `EtaleUnramified.map_maximalIdeal_restrict_of_formallyUnramified` and
`EtaleUnramified.ramIndex_eq_one_of_map_maximalIdeal`. -/
theorem ramIndex_eq_one_of_etale {L : Type} [Field L] [PerfectField L]
    {Y Y' : SmoothProjCurve L} (g : Y.toOver ⟶ Y'.toOver) [IsFinite g.left] [Etale g.left]
    {N N' : Type} [Field N] [Field N'] [Algebra L N] [Algebra L N'] [Algebra N' N]
    [IsScalarTower L N' N] [FiniteDimensional N' N] (hN : IsCurveFunctionField L N)
    (hN' : IsCurveFunctionField L N') (η : SAV.spec L N ⟶ Y.toOver)
    (hη : Flat η.left ∧ Mono η.left) (η' : SAV.spec L N' ⟶ Y'.toOver)
    (hη' : Flat η'.left ∧ Mono η'.left)
    (hg : η ≫ g = SAV.specMap (IsScalarTower.toAlgHom L N' N) ≫ η') :
    haveI := hN.isFunctionField
    haveI := hN'.isFunctionField
    ∀ Q : WeilCurves.FunctionField.Place L N, WeilCurves.FunctionField.ramIndex N' Q = 1 := by
  have := hN.isFunctionField
  have := hN'.isFunctionField
  exact fun Q ↦ EtaleUnramified.ramIndex_eq_one_of_map_maximalIdeal Q
    (EtaleUnramified.map_maximalIdeal_restrict_of_formallyUnramified g hN hN' η hη η' hη' hg Q)

end SectionConjecture.Standard
