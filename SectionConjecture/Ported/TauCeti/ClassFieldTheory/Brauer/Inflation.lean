/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Formation
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Formation.Layer.Inflation

/-!
# Inflation of cocycles into the Brauer group

Ported from the TauCetiProject/TauCeti repository at
`e4721ea70b3301070d39323ed3a4791b423c9e3b`, file
`TauCeti/NumberTheory/ClassFieldTheory/Brauer/Formation.lean`.
Only the cocycle formula and its helper are included. The latter uses the underlying
coefficient in the ambient module directly and the pinned quotient map. This uses the
earlier inflation port without the module system.
-/

noncomputable section

namespace TauCeti.ClassFieldTheory

open _root_.groupCohomology ContCohomology CategoryTheory

variable {K : Type} [Field K] (V : OpenNormalSubgroup (AbsoluteGaloisGroup K))

/-- Inflation of the explicit class of a layer cocycle pulled back along a compatible pair that
inverts `galOfOpenNormalEquiv` on Galois groups and is the coefficient dictionary on values. -/
private theorem explicitInfl2_explicitH2IsoGroupCohomology_symm_H2π
    (f : AbsoluteGaloisGroup K ⧸ V.toSubgroup →* (NormalLayer.ofOpenNormal V).Gal)
    (φ : Rep.res f ((NormalLayer.ofOpenNormal V).rep (unitsFormation K)) ⟶
      Rep.ofDistribMulAction ℤ (AbsoluteGaloisGroup K ⧸ V.toSubgroup)
        (FixedPoints.addSubgroup V.toSubgroup (UnitsCoeff K)))
    (hf : ∀ q, f q = (NormalLayer.galOfOpenNormalEquiv V).symm q)
    (hφ : ∀ x, Subtype.val (φ.hom x : FixedPoints.addSubgroup V.toSubgroup (UnitsCoeff K)) =
      (unitsCoeffEquivUnitsFormation K).symm
        (Subtype.val (x : (unitsFormation K).level (NormalLayer.ofOpenNormal V).top)))
    (c : cocycles₂ ((NormalLayer.ofOpenNormal V).rep (unitsFormation K)))
    (z : Z2 (AbsoluteGaloisGroup K) (UnitsCoeff K))
    (hz : ∀ g h : AbsoluteGaloisGroup K,
      (z : AbsoluteGaloisGroup K × AbsoluteGaloisGroup K → UnitsCoeff K) (g, h) =
        (unitsCoeffEquivUnitsFormation K).symm
          (c ((NormalLayer.galOfOpenNormalEquiv V).symm (g : AbsoluteGaloisGroup K ⧸ V.toSubgroup),
            (NormalLayer.galOfOpenNormalEquiv V).symm (h : AbsoluteGaloisGroup K ⧸ V.toSubgroup)) :
            (unitsFormation K).level (NormalLayer.ofOpenNormal V).top)) :
    explicitInfl2 _ (UnitsCoeff K) V.toSubgroup ((explicitH2IsoGroupCohomology _ _).symm
      (H2π _ (mapCocycles₂ f φ c))) = (z : H2 _ _) := by
  rw [explicitH2IsoGroupCohomology_symm_H2π, explicitInfl2_mk]
  refine congrArg _ (Subtype.ext (funext fun p =>
    (cocyclesMap2_apply _ _ _ _ _ _ _ _ _ p.1 p.2).trans ?_))
  rw [Z2AddEquivCocycles₂_symm_coe, TauCeti.groupCohomology.mapCocycles₂_apply]
  refine (hφ _).trans ?_
  rw [hf, hf, ContinuousMonoidHom.quotientMk_apply,
    ContinuousMonoidHom.quotientMk_apply, hz]

/-- **Inflation into the Brauer group on cocycle classes.** `brInfl V` sends the class of a
`2`-cocycle `c` of the layer `V ◁ G_K` to the Brauer class of every continuous `2`-cocycle `z` on
`G_K` whose value at `(g, h)` is the value of `c` at the classes of `g` and `h` in
`G_K ⧸ V`, read in `(Kˢ)ˣ`. -/
theorem brInfl_H2π (c : cocycles₂ ((NormalLayer.ofOpenNormal V).rep (unitsFormation K)))
    (z : Z2 (AbsoluteGaloisGroup K) (UnitsCoeff K))
    (hz : ∀ g h : AbsoluteGaloisGroup K,
      (z : AbsoluteGaloisGroup K × AbsoluteGaloisGroup K → UnitsCoeff K) (g, h) =
        (unitsCoeffEquivUnitsFormation K).symm
          (c ((NormalLayer.galOfOpenNormalEquiv V).symm (g : AbsoluteGaloisGroup K ⧸ V.toSubgroup),
            (NormalLayer.galOfOpenNormalEquiv V).symm (h : AbsoluteGaloisGroup K ⧸ V.toSubgroup)) :
            (unitsFormation K).level (NormalLayer.ofOpenNormal V).top)) :
    brInfl V (H2π _ c) = unitsRepH2Equiv K (z : H2 _ _) := by
  rw [brInfl_apply, brLevelInfl_apply]
  refine congrArg (unitsRepH2Equiv K) (Eq.trans (congrArg (fun y => explicitInfl2 _ (UnitsCoeff K)
    V.toSubgroup ((explicitH2IsoGroupCohomology _ _).symm y)) (groupCohomology.H2π_comp_map_apply
      (NormalLayer.galOfOpenNormalEquiv V).symm.toMonoidHom _ c))
    -- The pair is the one defining `layerBrLevelEquiv`, so both hypotheses hold by definition.
    (explicitInfl2_explicitH2IsoGroupCohomology_symm_H2π V _ _ (fun _ => rfl) (fun _ => rfl) c z
      hz))

end TauCeti.ClassFieldTheory
